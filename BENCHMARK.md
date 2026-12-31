The calculator of `TUTORIAL.md`, `calc.c`, compiles either with DEC α
or, with `-DDECIMAL64`, with GCC's `_Decimal64`. The header
`calc-decimal64.h` gives it the same functions, from GCC's operators
for the arithmetic and from Intel's Decimal Floating-Point Math
Library 2.0 Update 2 for `fma`, `sqrt`, `sin`, `cos`, `exp`, `ln` and
the conversions. The `muldiv` operation is provided by neither GCC nor
the library and is composed of two of the latter's mixed-format
operations. Figures below are from GCC 11.4 on a Xeon Gold 6312U (Ice
Lake).

## Results

    calc 1 dup cos + dup cos + dup cos + 2 x   3.1415926535897932
                                  _Decimal64   3.141592653589794
    calc 1 exp                                 2.7182818284590452
                                  _Decimal64   2.718281828459045

Size of the whole program in bytes, text and data as `size` gives
them, a program that calls only `puts` taking 1,958:

| Build (bytes)                 | `calc`    | no sin, cos, exp, ln |
|-------------------------------|-----------|----------------------|
| DEC α, `libdec-alpha.a`       | 31,526    | 11,137               |
| DEC α, function sections      | 22,358    | 11,097               |
| `_Decimal64`, Debian package  | 2,376,113 | 225,846              |
| `_Decimal64`, Intel at best   | 1,244,187 | 134,560              |

The 128-bit operations that `muldiv` needs from Intel's library take
62 KB of both figures of the last row.

Time per step of a computation repeating the step 5,000 times, from
0.5 for `cos`, 3 for `ln exp` and 1 for the others, in ticks of the
1.8 GHz TSC, the interpreter included:

| Step         | DEC α | `_Decimal64` |
|--------------|-------|--------------|
| `cos`        | 75    | 515          |
| `0.9 x 1 +`  | 60    | 86           |
| `0.9 1 fma`  | 54    | 83           |
| `sqrt 1 +`   | 90    | 91           |
| `ln exp`     | 187   | 1,346        |
| `deg rad`    | 21    | 257          |

Intel's square root uses the processor's binary one. This is what
makes it fast compared to the library's other functions, neck and neck
with DEC α, but its result depends on the binary rounding mode: if
that mode happens not to be to nearest, a few per cent of results are
wrong, whatever the decimal rounding mode. It also raises the binary
inexact flag. On a processor that emulates binary floating-point, it
also loses its speed, whereas DEC α's square root uses only integers.

## `muldiv` against `x` and `/`

DEC α offers an operation, `muldiv`, which rounds x × y / z once (see
`TUTORIAL.md`), and is also faster than `x` followed by `/`. A step
that multiplies by 7/6, then by 6/7, which leaves 1 unchanged either
way, repeated 5,000 times, in ticks per step, the interpreter
included:

| Step                    | DEC α |
|-------------------------|-------|
| `7 6 muldiv 6 7 muldiv` | 53    |
| `7 x 6 / 6 x 7 /`       | 105   |

With operands that use all their digits, 1.2345678901234567 and
9.876543210987654, the figures are the same.

## Fairness

- Intel's is the best library to compare against: libdfp is larger
  (2.65 MB) and its `sin` about 1,000 times slower. Intel's variant 011
  shares libgcc's conventions, so `+` and the others stay operators.
- At its best, Intel's library is rebuilt from source, with `-Os`
  for size and `-O2 -march=native`, as DEC α, for speed, each
  function and table in its own section, and linked with
  `--gc-sections`, in place of libgcc's arithmetic, which is not
  built with function sections.
- DEC α gets the same function sections in the second row.
- What remains is 1.06 MB of tables for converting to and from
  binary128, in which Intel computes `sin`, `cos`, `exp` and `ln`.
- `deg` and `rad` multiply by 180/π and π/180, constants that need
  more than 16 digits for the result to be the nearest. Intel's
  library has a product of a decimal64 and a decimal128 rounded once
  to decimal64, `bid64dq_mul`, but `deg rad` takes 390 ticks with it.
  The 257 above are with the constant as the sum of two decimal64 and
  `fma`. Giving up on accuracy and multiplying by the constants rounded
  to 16 digits, `57.29577951308232 x 0.0174532925199433 x`, takes 110,
  still 5 times as long as DEC α's `deg rad`, and converts 180° to
  3.141592653589794 instead of 3.141592653589793.

## Reproducing

    make calc
    ./calc ticks 0.5 $(yes cos | head -5000) ticks rot - .
    ./calc ticks 1 $(yes 7 6 muldiv 6 7 muldiv | head -5000) \
      ticks rot - .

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

The last column of the sizes is that of `calc.c` with square roots
in place of the four functions, compiled in the same ways:

    sed -E 's/da_(sin|cos|exp|log)\(/da_sqrt(/g' calc.c
