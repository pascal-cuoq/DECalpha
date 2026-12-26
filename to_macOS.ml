(* to_macOS.ml: x86-64.S, written for ELF, made into the same asm
   for Mach-O, the object format of macOS:

     ocaml to_macOS.ml x86-64.S > x86-64-macOS.S

   which make macOS-asm runs.

   The instructions stay as they are, the System V ABI being the same.
   What changes is the syntax:
   - local labels: .Lname becomes Lname, the temporary label of
     Mach-O, comments included, so that they name the label as it is;
   - C symbols get a leading underscore in Mach-O, _name, but code
     doesn't use them: the assembler splits a section into atoms at
     each label that isn't temporary and leaves every reference from
     one atom to another to the linker, making each jump across a
     function's entry 32-bit and a difference of labels a pair of
     relocations. Code uses L_name instead, a temporary label defined
     where name was, and _name is its alias by .set, which starts no
     atom: the object is the same as in ELF, byte for byte, but for
     the fields that ELF leaves to the linker and Mach-O doesn't.
     A function without .globl, local to the file, is named by its
     .type and gets the same pair. Comments keep name, the C name;
   - .type and .size, which Mach-O lacks, are removed, and .hidden
     becomes .private_extern;
   - .rodata becomes __TEXT,__const;
   - the blocks under #ifdef __ELF__ (the .note.GNU-stack section)
     and #ifdef __CET__ (cet.h, whose property note is ELF's) are
     removed, and defined(__ELF__) in a condition, the guard of the
     whole file, becomes defined(__APPLE__), on any of its lines.
   Whatever else is ELF's and not known here, another section, @ in
   code or __ELF__ elsewhere, stops it with an error, rather than
   produce a file that fails later, and so does a C symbol whose
   label is not alone on its line, which would get no _name. *)

let file = if Array.length Sys.argv = 2 then Sys.argv.(1)
  else (prerr_endline "usage: ocaml to_macOS.ml x86-64.S"; exit 2)

let fail n fmt =
  Printf.ksprintf
    (fun s -> Printf.eprintf "%s:%d: %s\n" file n s; exit 1) fmt

let lines =
  let ic = open_in file in
  let rec read acc =
    match input_line ic with
    | l -> read (l :: acc)
    | exception End_of_file -> close_in ic; Array.of_list (List.rev acc)
  in
  read []

(* Each line as code and comment pieces, /* */ spanning lines. *)
type piece = Code of string | Comment of string

let pieces =
  let in_block = ref false in
  let split l =
    let n = String.length l in
    let acc = ref [] and start = ref 0 in
    let cut k mk =
      if k > !start then acc := mk (String.sub l !start (k - !start))
                               :: !acc;
      start := k
    in
    let rec code i =
      if i >= n then cut n (fun s -> Code s)
      else match l.[i] with
        | '"' -> string (i + 1)
        | '/' when i + 1 < n && l.[i + 1] = '/' ->
          cut i (fun s -> Code s); cut n (fun s -> Comment s)
        | '/' when i + 1 < n && l.[i + 1] = '*' ->
          cut i (fun s -> Code s); in_block := true; block (i + 2)
        | _ -> code (i + 1)
    and string i =
      if i >= n then cut n (fun s -> Code s)
      else if l.[i] = '"' then code (i + 1) else string (i + 1)
    and block i =
      if i >= n then cut n (fun s -> Comment s)
      else if l.[i] = '*' && i + 1 < n && l.[i + 1] = '/' then begin
        cut (i + 2) (fun s -> Comment s); in_block := false;
        code (i + 2)
      end else block (i + 1)
    in
    if !in_block then block 0 else code 0;
    List.rev !acc
  in
  Array.map split lines

let code_of ps =
  String.concat "" (List.filter_map
                      (function Code s -> Some s | Comment _ -> None) ps)

let words s =
  String.split_on_char ' '
    (String.map (fun c -> if c = '\t' || c = ',' then ' ' else c) s)
  |> List.filter (( <> ) "")

let contains s sub =
  let n = String.length s and m = String.length sub in
  let rec at i = i + m <= n && (String.sub s i m = sub || at (i + 1)) in
  at 0

(* The C symbols, each with the line that declares it: the globals,
   and the functions that .type names without .globl, as static ones
   in C, whose _name is then local. *)
let globals = Hashtbl.create 64

let () =
  Array.iteri
    (fun i ps ->
       let add g =
         if Array.exists (fun l -> contains l (".L_" ^ g)) lines
         then fail (i + 1) "a label .L_%s would clash" g;
         Hashtbl.replace globals g (i + 1)
       in
       match words (code_of ps) with
       | (".globl" | ".global") :: names -> List.iter add names
       | [ ".type"; g; _ ] -> add g
       | _ -> ())
    pieces

let is_id = function
  | 'A' .. 'Z' | 'a' .. 'z' | '0' .. '9' | '_' | '.' -> true
  | _ -> false

(* The words of s renamed: .Lname to Lname, and a global g to
   global g. *)
let rename global s =
  let n = String.length s and b = Buffer.create 80 in
  let rec go i =
    if i < n then
      if is_id s.[i] then begin
        let j = ref i in
        while !j < n && is_id s.[!j] do incr j done;
        let w = String.sub s i (!j - i) in
        Buffer.add_string b
          (if String.length w > 2 && w.[0] = '.' && w.[1] = 'L'
           then String.sub w 1 (String.length w - 1)
           else if Hashtbl.mem globals w then global w
           else w);
        go !j
      end else (Buffer.add_char b s.[i]; go (i + 1))
  in
  go 0;
  Buffer.contents b

let rec replace s sub by =
  let n = String.length s and m = String.length sub in
  let rec at i =
    if i + m > n then s
    else if String.sub s i m = sub then
      String.sub s 0 i ^ by ^ replace (String.sub s (i + m) (n - i - m))
                                 sub by
    else at (i + 1)
  in
  at 0

let map_code f = List.map (function Code s -> Code (f s) | c -> c)

(* The output, line by line, skip being the depth of the conditionals
   in a removed block, 0 outside one, and cond telling a line that
   continues the condition of an #if. *)
let () =
  let out = ref [] and skip = ref 0 and cond = ref false in
  let labelled = Hashtbl.create 64 in
  let emit ?(global = ( ^ ) "L_") n ps =
    let ps = List.map (function
        | Code s -> Code (rename global s)
        | Comment s -> Comment (rename Fun.id s)) ps in
    let code = code_of ps in
    if String.contains code '@' then fail n "@ left in: %s" code;
    if contains code "__ELF__" then fail n "__ELF__ left in: %s" code;
    out := String.concat ""
        (List.map (function Code s | Comment s -> s) ps) :: !out
  in
  let condition n ps code =
    emit n (map_code (fun s -> replace s "defined(__ELF__)"
                         "defined(__APPLE__)") ps);
    cond := code <> "" && code.[String.length code - 1] = '\\'
  in
  Array.iteri
    (fun i ps ->
       let n = i + 1 in
       let code = String.trim (code_of ps) in
       let cpp =
         if code <> "" && code.[0] = '#' then
           Some (words (String.sub code 1 (String.length code - 1)))
         else None
       in
       if !skip > 0 then
         match cpp with
         | Some (("if" | "ifdef" | "ifndef") :: _) -> incr skip
         | Some ("endif" :: _) -> decr skip
         | Some (("else" | "elif") :: _) when !skip = 1 ->
           fail n "#else in a removed block"
         | _ -> ()
       else
         match cpp, words code with
         | Some [ "ifdef"; ("__ELF__" | "__CET__") ], _ -> skip := 1
         | Some (("if" | "elif") :: _), _ -> condition n ps code
         | None, _ when !cond -> condition n ps code
         | None, (".type" | ".size") :: _ -> ()
         | None, [ ".section"; ".rodata" ] ->
           emit n (map_code (fun s -> replace s ".rodata"
                              "__TEXT,__const") ps)
         | None, [ ".section"; ".text" ] -> emit n ps
         | None, ".section" :: _ -> fail n "unknown section: %s" code
         | None, (".globl" | ".global") :: _ ->
           emit ~global:(( ^ ) "_") n ps
         | None, ".hidden" :: _ ->
           emit ~global:(( ^ ) "_") n
             (map_code (fun s -> replace s ".hidden"
                          ".private_extern") ps)
         | None, [ l ]
           when l.[String.length l - 1] = ':'
             && Hashtbl.mem globals
               (String.sub l 0 (String.length l - 1)) ->
           let g = String.sub l 0 (String.length l - 1) in
           Hashtbl.replace labelled g ();
           emit n ps;
           out := Printf.sprintf "        .set    _%s, L_%s" g g :: !out
         | _ -> emit n ps)
    pieces;
  if !skip > 0 then fail (Array.length lines) "unterminated #ifdef";
  Hashtbl.iter
    (fun g n ->
       if not (Hashtbl.mem labelled g) then
         fail n "no label %s alone on its line" g)
    globals;
  let rec trim = function "" :: l -> trim l | l -> l in
  print_endline
    "/* Generated from x86-64.S by to_macOS.ml: edit x86-64.S, then\n\
    \   run make macOS-asm. */";
  List.iter print_endline (List.rev (trim !out))
