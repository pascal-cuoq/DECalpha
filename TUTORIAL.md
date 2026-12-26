`calc.c` is a calculator in reverse Polish notation that uses the C
interface of DEC α. Each argument is a number, which is pushed on a
stack, or an operation on the numbers at the top of the stack. `.`
prints the number at the top and removes it, and the number left at
the end, if any, is printed in the same way. `make calc` builds it.

    $ ./calc 0.1 0.2 + 0.3 =
    1

With `double`, 0.1 + 0.2 is not 0.3, and `=` would give 0. The
operations are `+`, `-`, `x` (the shell would expand `*`), `/`, `=`,
`fma`, `muldiv`, `sqrt`, `fix`, `sin` and `cos` in radians, `exp`,
`ln`, `dup`, `drop`, `swap`, `rot`, `.` and `ticks`, each described
next to its name at the top of `calc.c`. More than one number left at
the end is an error, which `calc` reports before computing anything.

## The library in calc.c

A program includes `dec-alpha.h` and links `libdec-alpha.a`, built by
`make libdec-alpha.a`, or the library's objects. A number has the type
`da`, a 64-bit structure passed and returned by value, and each
operation is a function: `da_add(x, y)`, `da_sqrt(x)`, `da_fma(x, y,
z)`. None of them fails: as in IEEE 754, `1 0 /` gives `inf`, `-1
sqrt` gives `NaN` and `0 -1 x` gives `-0`, so `calc` checks nothing
while it computes.

The function `strtoda` reads a number in the same way `strtod` reads a
`double`. The function `da_to_string` writes a number as `%g` would
with 17 digits, without the trailing zeroes, into a buffer of
`DA_STRING_SIZE` characters. `da_of_int64` and `da_of_uint64` convert
integers, exactly up to 16 digits, and `da_compare` returns 0 when two
numbers are equal.

## Sixteen or seventeen digits

A DEC α number has 17 significant digits when its first digits are
below 4.0032, and 16 from there to 9.99:

    $ ./calc 1 3 / . 2 3 /
    0.33333333333333333
    0.6666666666666667

Three times the first quotient is 0.99999999999999999, which needs 17
digits beginning with 9, and rounds to 1: `1 3 / 3 x 1 =` gives 1.
This is lucky, but the rational 1/3 cannot be represented exactly in
any decimal system and rounding errors should be expected for
fractions whose divisor has a prime factor other than 2 and 5. An
example that DEC α gets wrong is `2 3 / 3 x`, which gives
2.0000000000000001.

## Multiplying by a ratio

`muldiv` computes x × y / z with no intermediate rounding, as `fma`
computes x × y + z. It is cheaper than separate multiplication
and division, and gives an accurate result where no ordering
of the operations does, while relieving the user of having to
ponder the question of which order would be least inaccurate.

In the following example, dividing first rounds the quotient,
as in `2 3 / 3 x`, leading to the same "off by a bit" kind of
result. On the other hand, the product does not fit the DEC α
range, so multiplying first does not provide the desired result
either:

    $ ./calc 2e100 3e100 / 6e100 x
    4.0000000000000002E+100
    $ ./calc 2e100 6e100 x 3e100 /
    inf
    $ ./calc 2e100 6e100 3e100 muldiv
    4E+100

The absence of intermediate rounding is visible at the bottom of the
range too:

    $ ./calc 2e-100 3e-100 / 6e-100 x
    4.0000000000000002E-100
    $ ./calc 2e-100 6e-100 x 3e-100 /
    0
    $ ./calc 2e-100 6e-100 3e-100 muldiv
    4E-100

Finally, for a more realistic example, the number of ways to choose 3
objects among n = 500003 is the integer n(n − 1)(n − 2)/6 =
20833583334250001, of 17 digits beginning with 2, which DEC α can
hold. It is computed by C(n, k) = C(n, k − 1) × (n − k + 1) / k, each
step of which gives an integer. With `muldiv` at each step, every
result is an integer that fits, which a single rounding leaves exact:

    $ ./calc 500003 500002 2 muldiv 500001 3 muldiv
    20833583334250001

With `x` and `/`, the product of the last step, 62500750002750003,
has 17 digits beginning with 6 and loses its last digit:

    $ ./calc 500003 500002 x 2 / 500001 x 3 /
    20833583334250000

An order of `x` and `/` that keeps every intermediate exact exists:
500001 is a multiple of 3, so `500002 500001 x 6 / 500003 x` gives
20833583334250001. Finding it means examining the factors for each
n, which `muldiv` spares.

## Fixed points by repetition

There are no loops in `calc`: an iteration is written out by repeating
its operations, which is how a fixed point of a function is found.
Cosine has one, which iterating from 0.5 approaches slowly, each step
dividing the distance by about 1.5:

    $ ./calc 0.5 cos cos cos cos cos cos cos cos cos cos
    0.7350063090148431

After about 90 steps, the result alternates between
0.7390851332151606 and 0.7390851332151607, the two numbers around the
fixed point 0.73908513321516064166.

`dup cos +` makes x into x + cos x, which converges to π/2 from 1, the
number of correct digits tripling at each step. Doubling the result,
which happens to be exact in DEC α for this number, gives π with 17
digits:

    $ ./calc 1 dup cos + dup cos + dup cos + 2 x
    3.1415926535897932

With `_Decimal64`, whose numbers have 16 digits, π/2 is
1.570796326794897 and twice that is 3.141592653589794, whose last
digit is wrong (see `BENCHMARK.md`). `3 dup sin + dup sin + dup sin +`
reaches π directly.

## Timing

`ticks` pushes the time elapsed since the start of the computation, in
ticks of the processor's TSC on x86, or in nanoseconds elsewhere, so
that `ticks rot - .` at the end of a computation prints its duration,
and leaves its result to be printed:

    $ ./calc ticks 0.5 cos cos cos ticks rot - .
    434
    0.8026851006823349

The arguments are translated to one byte of code each before anything
runs, and when one of them is `ticks`, `calc` first runs the decimal
operations until the processor has reached its full speed, which also
brings them into its caches, so that what is measured is the
computation.
