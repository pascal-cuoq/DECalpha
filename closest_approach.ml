(* closest_approach.ml: the closest approach of a da to a multiple of
   90 degrees, for the reduction of the radian trig functions
   (decimal_Payne_Hanek.txt, section 3):

     ocamlfind ocamlopt -package zarith -linkpkg closest_approach.ml \
       -o closest_approach
     ./closest_approach          the report
     ./closest_approach test     the checks

   It needs ocamlfind and Zarith, which the build doesn't.

   x = m 10^e is a normal da of 0.07 or more: e from -17 to 112, m in
   [DECADE_LO, 10 DECADE_LO), from 7 10^15 for e = -17. Its distance
   to the nearest multiple of 90 degrees is 90 ||m α_e|| degrees,
   ||.|| being the distance to the nearest integer and α_e the
   fractional part of 10^e 2/π, held as a = α_e M rounded, M = 2^256
   (m a is within 2^-200 of m α_e M).

   The minimum is exact over the integers. The number of m in
   [lo, lo + n) with ||m a / M|| M < t is the number of i below n with
   (a i + c) mod M < 2t - 1, c = (a lo + t - 1) mod M, which is

     F(c) - F(c - 2t + 1 + M) + n,

   F(c) being the sum over i below n of floor((a i + c) / M), in
   O(log M) steps by the Euclid-like reduction of floor_sum. A binary
   search on t gives the minimum of a row, a binary search on [lo, hi)
   its m.

   The report gives the minimum r_e of each row and its m, the
   overall minimum r_min and its x, and the 20 closest x of the whole
   range. The checks compare π by Machin's formula with π by
   Størmer's, and the search with brute force on 300 short ranges. *)

let p = 256                       (* fraction bits of α_e *)
let b = 920                       (* bits of π and 2/π *)
let decade_lo = 4003199668773775
let hi = 10 * decade_lo
let mm = Z.shift_left Z.one p     (* M *)

(* atan(1/n) 2^b *)
let atan_inv n =
  let n = Z.of_int n in
  let n2 = Z.mul n n in
  let rec go s t k pos =
    if Z.equal t Z.zero then s
    else
      let q = Z.div t (Z.of_int k) in
      go (if pos then Z.add s q else Z.sub s q) (Z.div t n2) (k + 2)
        (not pos)
  in
  go Z.zero (Z.div (Z.shift_left Z.one b) n) 1 true

let pi = Z.(of_int 16 * atan_inv 5 - of_int 4 * atan_inv 239)
let two_over_pi = Z.div (Z.shift_left (Z.of_int 2) (2 * b)) pi

(* α_e M, rounded to nearest *)
let alpha e =
  let k = b - p in
  let half = Z.shift_left Z.one (k - 1) in
  let v =
    if e >= 0 then
      Z.(shift_right (two_over_pi * pow (of_int 10) e + half) k)
    else
      let d = Z.shift_left (Z.pow (Z.of_int 10) (-e)) k in
      Z.(div (two_over_pi + shift_right d 1) d)
  in
  Z.erem v mm

(* sum over i below n of floor((a i + c) / m), a and c >= 0 *)
let floor_sum n m a c =
  let rec go acc n m a c =
    let acc, a =
      if Z.geq a m then
        Z.(acc + div (n * pred n) (of_int 2) * div a m), Z.rem a m
      else acc, a in
    let acc, c =
      if Z.geq c m then Z.(acc + n * div c m), Z.rem c m
      else acc, c in
    let y = Z.(a * n + c) in
    if Z.lt y m then acc
    else
      let n, c = Z.div_rem y m in
      go acc n a m c
  in
  go Z.zero n m a c

(* the number of m in [lo, lo + n) at a distance under t *)
let count a lo n t =
  if n <= 0 || Z.leq t Z.zero then Z.zero
  else
    let n = Z.of_int n in
    let c = Z.(erem (a * of_int lo + t - one) mm) in
    Z.(floor_sum n mm a c
       - floor_sum n mm a (c - of_int 2 * t + one + mm) + n)

let some a lo n t = Z.sign (count a lo n t) > 0

(* the smallest t with some m at a distance under t in [lo, hi) *)
let threshold below =
  let rec go t0 t1 =
    if Z.equal (Z.succ t0) t1 then t1
    else
      let t = Z.shift_right (Z.add t0 t1) 1 in
      if below t then go t0 t else go t t1
  in
  go Z.zero (Z.shift_right mm 1)

(* the minimum distance in [lo, hi), and its m *)
let row_min a lo hi =
  let t = threshold (fun t -> some a lo (hi - lo) t) in
  let rec find a0 a1 =
    if a1 - a0 = 1 then a0
    else
      let mid = (a0 + a1) / 2 in
      if some a a0 (mid - a0) t then find a0 mid else find mid a1
  in
  Z.pred t, find lo hi

(* the m of [lo, hi) at a distance under t, in increasing order *)
let rec enum a lo hi t acc =
  if not (some a lo (hi - lo) t) then acc
  else if hi - lo = 1 then lo :: acc
  else
    let mid = (lo + hi) / 2 in
    enum a lo mid t (enum a mid hi t acc)

let dist a m =
  let v = Z.(erem (a * of_int m) mm) in
  Z.min v (Z.sub mm v)

let rows =
  List.init 130 (fun i ->
    let e = i - 17 in
    e, alpha e, (if e = -17 then 7_000_000_000_000_000 else decade_lo))

let degrees d = Z.to_float d *. 90. /. Z.to_float mm

let check () =
  let stormer =
    Z.(of_int 48 * atan_inv 49 + of_int 128 * atan_inv 57
       - of_int 20 * atan_inv 239 + of_int 48 * atan_inv 110443) in
  if Z.gt (Z.abs (Z.sub pi stormer)) (Z.of_int 1024) then
    failwith "Machin and Størmer disagree";
  Random.init 1;
  let rows = Array.of_list rows in
  for _ = 1 to 300 do
    let e, a, lo = rows.(Random.int (Array.length rows)) in
    let lo = lo + Random.full_int (hi - 3000 - lo) in
    let hi = lo + 1 + Random.int 2999 in
    let d, m = row_min a lo hi in
    let best = ref (dist a lo) in
    for m = lo + 1 to hi - 1 do best := Z.min !best (dist a m) done;
    if not (Z.equal d !best && Z.equal (dist a m) d) then
      failwith (Printf.sprintf "e %d [%d, %d)" e lo hi)
  done;
  print_endline "π agrees; brute force agrees on 300 ranges"

let report () =
  let res =
    List.map (fun (e, a, lo) ->
      let d, m = row_min a lo hi in
      Printf.printf "e %4d  r_e %.4e deg  m %d\n" e (degrees d) m;
      d, e, m)
      rows in
  let d, e, m = List.hd (List.sort compare res) in
  Printf.printf "r_min %.6e deg = %.6e rad at x = %dE%d\n"
    (degrees d) (degrees d *. Float.pi /. 180.) m e;
  let total t =
    List.fold_left (fun s (_, a, lo) -> Z.add s (count a lo (hi - lo) t))
      Z.zero rows in
  let t = threshold (fun t -> Z.geq (total t) (Z.of_int 20)) in
  let pts =
    List.concat_map (fun (e, a, lo) ->
      List.map (fun m -> dist a m, e, m) (enum a lo hi t []))
      rows in
  print_endline "20 closest:";
  List.iteri (fun i (d, e, m) ->
    if i < 20 then Printf.printf "  %dE%d  %.4e deg\n" m e (degrees d))
    (List.sort compare pts)

let () =
  match Sys.argv with
  | [| _; "test" |] -> check ()
  | [| _ |] -> report ()
  | _ -> prerr_endline "usage: closest_approach [test]"
