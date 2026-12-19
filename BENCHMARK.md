The calculator of `TUTORIAL.md`, `calc.c`, compiles either with DEC
α or, with `-DDECIMAL64`, with GCC's `_Decimal64`: `calc-decimal64.h`
gives it the same functions, from GCC's operators for the arithmetic
and from Intel's Decimal Floating-Point Math Library 2.0 Update 2 for
`fma`, `sqrt`, `sin`, `cos`, `exp`, `ln` and the conversions. Figures
below are from GCC 11.4 on a Xeon Gold 6312U (Ice Lake).

## Results

    calc 1 dup cos + dup cos + dup cos + 2 x   3.1415926535897932
                                  _Decimal64   3.141592653589794
    calc 1 exp                                 2.7182818284590452
                                  _Decimal64   2.718281828459045

Size of the whole program in bytes, text and data as `size` gives
them, a program that calls only `puts` taking 1,958:

| Build (bytes)                 | `calc`    | no sin, cos, exp, ln |
|-------------------------------|-----------|----------------------|
| DEC α, `libdec-alpha.a`       | 30,949    | 10,658               |
| DEC α, function sections      | 21,797    | 10,618               |
| `_Decimal64`, Debian package  | 2,325,937 | 175,654              |
| `_Decimal64`, Intel at best   | 1,181,610 | 71,935               |

Time per step of a computation repeating the step 5,000 times, in
ticks of the 1.8 GHz TSC, the interpreter included:

| Step         | DEC α | `_Decimal64` |
|--------------|-------|--------------|
| `cos`        | 75    | 515          |
| `0.9 x 1 +`  | 60    | 86           |
| `0.9 1 fma`  | 54    | 83           |
| `sqrt 1 +`   | 90    | 91           |
| `ln exp`     | 187   | 1,334        |

Intel's square root uses the processor's binary one. This is what
makes it fast compared to the library's other functions, neck and
neck with DEC α, but its result depends on the binary rounding mode:
rounding upward, 2.7% of results are off by one in the last digit.
It also raises the binary inexact flag.

## Fairness

- Intel's is the best library for `_Decimal64`: libdfp is larger
  (2.65 MB) and its `sin` about 1,000 times slower. Its variant 011
  shares libgcc's conventions, so `+` and the others stay operators.
- At its best, Intel's library is rebuilt from source, with `-Os`
  for size and `-O2 -march=native`, as DEC α, for speed, each
  function and table in its own section, and linked with
  `--gc-sections`, in place of libgcc's arithmetic, which has none.
- DEC α gets the same function sections in the second row.
- What remains is 1.06 MB of tables for converting to and from
  binary128, in which Intel computes `sin`, `cos`, `exp` and `ln`.

## Reproducing

    make calc
    ./calc ticks 0.5 $(yes cos | head -5000) ticks rot - .

Intel's library, from
https://www.netlib.org/misc/intel/IntelRDFPMathLib20U2.tar.gz, built
in its `LIBRARY` directory, which makes `libbid.a`:

    make CC=gcc CALL_BY_REF=0 GLOBAL_RND=1 GLOBAL_FLAGS=1 \
      UNCHANGED_BINARY_FLAGS=0 \
      CFLAGS_OPT='-Os -ffunction-sections -fdata-sections'

and `calc` linked with it, `L` being that directory:

    gcc -O2 -ffunction-sections -fdata-sections -DDECIMAL64 -I$L/src \
      calc.c $(for f in add sub mul div from_int64 from_uint64 \
        quiet_greater quiet_less quiet_not_equal; \
        do echo -Wl,-u,__bid64_$f; done) \
      $L/libbid.a -lm -Wl,--gc-sections -o calc-decimal64
