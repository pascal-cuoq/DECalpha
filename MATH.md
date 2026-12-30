# The maths

## The muldiv operation

`da_muldiv(x, y, z)` computes x × y / z with a single rounding.

The explanation below is simplified: subnormal handling makes things
slightly more complicated than this section makes them appear. But
the idea is worth explaining simply.

Multiplication in DEC α is implemented with a 64 × 64 → 128 integer
multiplication, followed by a 128/64 → 64 division by a power of
ten.

Division is implemented by a 64 × 64 → 128 integer multiplication by
a power of ten, followed by a 128/64 → 64 division.

The division in the multiplication could have been replaced by a
multiplication by a precomputed reciprocal of the power of
ten[^divide10]. This turned out to require a table of 128-bit
constants, which took up space despite the limited number of entries
needed, and generic division was judged best in the end.

[^divide10]: This was the original intention; the sister project
[divide10](https://github.com/pascal-cuoq/divide10) was started for
exactly this purpose, but it turned out that 128-bit division was
needed, whereas divide10 provides 64-bit division by a power of ten.

Because DEC α multiplication already involves a generic division,
`muldiv` gets two operations for the price of one: a 64 × 64 → 128
multiplication is applied to the significands of x and y, followed by
a 128/64 → 64 division by the significand of z. Not only is half the
work avoided compared to separate multiplication and division, but
the work avoided is the step that rounded the intermediate result:
with `muldiv`, there is none to round.

## Multiplication by a constant

If you have read TUTORIAL.md, you have realized that 2 / 3 is not
representable exactly as a DEC α number, and that the closest DEC α
approximation, when multiplied by 3.0, does not give 2.0.

And if you have read the section about `da_muldiv` above, you have
realized that a workaround for multiplying an arbitrary DEC α number
`x` by 2/3 is `da_muldiv(x, (da){DA_R(2, 0)}, (da){DA_R(3, 0)})`. This
gives the closest DEC α number to the mathematical product
of `x` by 2/3, for instance 2.0 for 3.0.

There exist faster ways to multiply arbitrary DEC α numbers by
compile-time constants. Two functions are for the fractions with small
terms:

  - `da_down_360ths(x, w)` is `x` × `w` / 360 for `w` from 36 to 360,
    that is `x` times 1/10 to 1: 2/3 is `da_down_360ths(x, 240)`, and
    5/6 is `da_down_360ths(x, 300)`.
  - `da_up_40ths(x, w)` is `x` × `w` / 40 for `w` from 40 to 400, that
    is `x` times 1 to 10: 5/4 is `da_up_40ths(x, 50)`.

They give the same results as `da_muldiv`, sooner. The significand of
`x` times `w`, and times 10 for the `x` that need it, fits in 64 bits,
where `da_mul` and `da_muldiv` need 128. The quotient by 360, or by 400
for `da_up_40ths`, is then a multiplication by a reciprocal known at
compile time. The numerator would fit for a divisor up to 460, but 360
and 400 have more divisors than 460 itself, and so make more fractions
possible. The exponent changes by one at most, always in the same
direction: one function can underflow but not overflow, and the other
overflow but not underflow.

The third function, `da_mul_prepared`, accepts nearly any positive
constant, irrational ones included. It is faster still, and nearly
correctly rounded. As much of the computation as possible is done in
advance, based on the multiplicand known at compile time, which makes
the function unwieldy but fast.

There is no need to remember which function suits which constant. The
program `suggest_mul.c`, which needs GMP, prints the best call, or the
best two, with the arguments that describe the constant. It accepts
quotients, so that 2/3 does not have to be rounded first:

    $ make suggest_mul
    $ ./suggest_mul 2/3
    /* K = 2/3
       Correctly rounded, and the inexact flag is right. */
    da_down_360ths(x, 240)
    /* Faster. All normal results are correctly rounded.
       The inexact flag is always raised.
       The constant applied is 2.1e-22 below K in relative terms. */
    da_mul_prepared(x, 0 * 256 + 91, 0xf00f00f00f00f00f,
                    0x0e38e38e38e38c07)

Both calls are C expressions that multiply `x` by 2/3, and both are 2
when `x` is 3. There are two because `da_mul_prepared` is the fastest
but not the best in all respects, as explained at the end of this
section.

`da_mul_prepared` rounds only once, the product of `x` by the constant
applied. That constant not being exactly 2/3 moves the product by at
most 2.1e-22 × `DECADE_HI`, or 0.0000085 unit in the last place, before
it is rounded. This can only change the result when the product by 2/3
is that close to the midpoint between two DEC α numbers, and it never
is: in units of the last place of the result, it is a multiple of 1/3,
at least 1/6 away from the midpoints inside a decade, and 1/15 away
from the one between two decades. All the products by 2/3 are therefore
correctly rounded, and within 1/3 unit in the last place of the
mathematical result.

With GMP as oracle, on 10^9 finite nonzero DEC α numbers chosen
uniformly among the representations:

| 2/3 of `x` computed as               | largest error | misrounded |
|--------------------------------------|---------------|------------|
| `da_mul_prepared(x, …)`              | 0.3333 ULP    | none       |
| `da_down_360ths(x, 240)`             | 0.3333 ULP    | none       |
| `da_muldiv(x, 2, 3)`                 | 0.3333 ULP    | none       |
| `da_mul(x, y)`, y = 2/3 rounded      | 2.3333 ULP    | 74%        |

Not all constants are this favourable. The products by an irrational
constant come arbitrarily close to midpoints, and the proportion of
them that are misrounded is about the average error before rounding, in
ULP. An irrational constant is given to `suggest_mul` with 25 digits
or more, here for π/180, which leaves only one function to suggest:

    $ ./suggest_mul 3.14159265358979323846264338327950288/180
    /* K = 3.14159265358979323846264338327950288/180
       A few results may be misrounded.
       The inexact flag is always raised.
       The constant applied is 7.5e-22 below K in relative terms. */
    da_mul_prepared(x, -1 * 256 + 17, 0xa8356b9d63e5dd09,
                    0x8687bc51dc7cfa06)

The same measurement, on 10^9 `x` with a normal result, finds errors up
to 0.50003 ULP and 0.0011% of results not correctly rounded, or one in
88000.

`da_mul_prepared` is twice as fast as `da_mul` and `da_muldiv`, and
`da_down_360ths` is not far behind.
In core cycles per call on a Xeon Gold 6312U (Ice Lake), with the
functions of `x86-64.S`, the call and the loop around it included, for
`x` with random significands:

| Computation                      | independent calls | dependent calls |
|----------------------------------|-------------------|-----------------|
| 2/3, `da_mul_prepared`           | 10                | 18              |
| 2/3, `da_down_360ths(x, 240)`    | 12                | 24              |
| 2/3, `da_mul` by 2/3 rounded     | 22                | 40              |
| 2/3, `da_muldiv(x, 2, 3)`        | 26                | 40              |
| π/180, `da_mul_prepared`         | 10                | 18              |
| π/180, `da_mul` by π/180 rounded | 32                | 46              |
| π/180, `da_muldiv(x, p, q)`      | 37                | 46              |

Dependent calls each wait for the result of the previous one. The
prepared product and `da_down_360ths` have no division, and take the
same time whatever the decade of the result. The other two do divide,
and have a branch on that decade, which is harder to predict for π/180
than for 2/3.

About half of what `da_down_360ths` costs more than the prepared
product is for rounding ties to even, which it does for all fractions,
including those that, like 2/3, have no ties. It also takes the same
time when `x` is zero, whereas `da_mul_prepared` has a branch for
zeros, which is slow when they are frequent and unpredictable.

In the last line of the table, p / q is the fraction closest to π/180
whose two terms are DEC α numbers, 7.8e-34 below it in relative terms:

    da_muldiv(x, (da){DA_R(15487754523466091, 0)},
              (da){DA_R(8873829683292565, 2)})

This is the most accurate of the three for π/180: no significand of `x`
gives an incorrectly rounded normal result, whereas `da_mul` misrounds
20% of them, with errors up to 1.03 ULP, and `da_mul_prepared` 0.0011%,
with errors up to 0.50003 ULP.

`da_mul_prepared` was designed for irrational constants, and two of its
choices reflect this. It raises the inexact flag for every finite
nonzero `x`, since the product by an irrational constant is never
exact. And it makes no effort to round ties to even, since such a
product is never a tie either.

A rational constant can have products that are ties. The error of the
constant applied then decides which way they go: with 5/6, 16% of the
products are ties, and half of these are misrounded. What matters is
the denominator of the constant once multiplied by the power of ten
that takes it between 1/10 and 1, and reduced. When it is even, there
are ties, unless it is too large for any significand to reach one. The
denominator of 5/3 is odd, but 5/3 is 10 × 1/6: the products that move
up a decade are significands multiplied by 1/6, 7.4% of all products
are ties, and 3.7% are misrounded.

When that denominator is odd, as for 2/3, 5/9 or 10/7, no product is a
tie inside a decade. The only one possible is the midpoint between two
decades, 40031996687737746, for one significand and few constants,
such as 61/65.

All the other functions that multiply round ties to even, and raise the
inexact flag for inexact products only. This is why `suggest_mul` never
needs more than two calls: the fastest of these functions among those
that can express the constant, if any can, and `da_mul_prepared`,
unless it is not faster. The first of the two is, in this order:

  - `da_scaleup` or `da_scaledown` for a power of ten, `da_twice` for 2
    and `da_half` for 1/2, which are printed alone, `da_mul_prepared`
    having nothing to offer there;
  - `da_up_40ths` or `da_down_360ths` for the fractions they cover;
  - `da_mul` for another DEC α number, such as 0.12345;
  - `da_div` for the inverse of one, such as 1/2.54;
  - `da_muldiv` for the quotient of two, such as 3/7;
  - `da_mul_uint64` for an integer below 2^64 times a power of ten.

The comment printed with `da_mul_prepared` tells what there is to lose
by choosing it. For 2/3, it is only the accuracy of the inexact flag,
which is nothing in a program that does not read it. For 5/6, some ties
do not go to even either. For 1/1234567, whose denominator is large,
the error of the constant applied might change the rounding of a
product that is not a tie. For an irrational constant, there is no
other call to choose.

The program cannot tell an irrational constant given with too few
digits from a decimal one: 3.14159 is a DEC α number, for which it
suggests `da_mul`, and it is not close enough to π for either function
to give nearly correctly rounded products by π. A comment is a reminder
of this for numbers that look rounded.

## Code generation for maths functions

The constants and tables of `direct_deg.c`, `direct_rad.c`,
`inv_trig.c`, `trig.c` and `log.c` are generated by two C
programs, `gen_trig.c` and `gen_log.c`. They are not part of the
library. They need MPFR and GMP, which the library doesn't need
to compile. The program `gen_log.c` needs Sollya as well.

The commands `make gen_trig` and `make gen_log` build them. Each
prints on stdout the block to paste over the generated block of its
file, from the line `Generated by` to the end of the last table. A
third program, `gen_root.c`, built by `make gen_root`, prints the two
tables of the seed of `da_root`, as the arrays of `dec-alpha.c` and as
the lines of `x86-64.S`.

`suggest_mul.c`, built by `make suggest_mul`, needs GMP only. When it
suggests `da_mul_prepared`, it computes the arguments from the
constant to multiply by, as for `da_degrees_of_radians` in
`direct_deg.c` and e^0.7 / 2 in `hyperbolic.c`. Of the 255 multipliers w
that it can combine with a word of 64 bits, it takes the one whose
product comes closest to the constant.

The kernels truncate their products, so the error of a result before
its rounding is not centred on zero; a constant moved by a
fraction of its unit centres it where it counts most, in the lowest
decade of a result. `bias`, in `gen_approx.c`, adds that fraction
before the rounding. The fractions are measured: a copy of the
library records what `nearest` receives, MPFR gives its error, and
every representation of the range where this error peaks is then
tried, those whose result is next to a midpoint being checked.

  - The sines of the table of `direct_deg.c` are 0.44 unit of Q64
    above their values. The step of the table is 2^52 femtodegrees,
    4.5036 degrees, so that the index is a shift, and its points
    are the multiples of the step less an offset, which is chosen for
    the sines: of the 100000 least offsets that keep 4.0032 degrees in
    the first slice, it is the one for which the five sines below 0.4,
    so raised, are the closest to Q64 integers, within 0.05 unit.

  - `R15`, 180/π 10^15 in Q8, by which the arctangent of a small t is
    multiplied when it keeps its relative precision, is half a unit
    above its value, which the generator then rounds to the integer
    above, 0.54 unit above the value. The truncation of t and the
    rounding of the polynomial of the arctangent, which is taken off
    `R15`, then leave the result between 1.07e-19 of its value below
    and 9e-20 above, instead of 1.75e-19 below and 2.1e-20 above with
    the integer below, and the largest error before rounding found at
    the top of a decade, on 300000 arguments, is 0.0037 unit in the
    last place, against 0.0064 with the integer below. In the table,
    the sines and cosines turn the point by 0.04 to 0.59 unit of 2^-64
    radians more than the angle of their entry, and the code adds half
    a unit, `R14 >> 12` in its units of 10^-14 degrees, to that angle:
    the largest error before rounding found is 0.0021, against 0.0036
    without it. The integer root of `da_asind` and `da_acosd` is
    rounded, not truncated, so that their errors, which it moves in
    opposite directions, are the same.

The tangent has no constant of its own. Its largest error found,
0.5181, is that of the inverse of a small tangent, where the
truncations of the divisor all go the same way.

Nor are the constants of ten to the x and of the logarithms moved: the
first is within 0.0006 unit of the correct rounding, and the others
within 0.00001. In ten to the x, whose argument is n + i/16 + d, d
from -1/32 to 1/32, and whose polynomial is E(d) = (10^d - 1) /
(10 d), as the top of `log.c` tells, |d| E is the sum of two truncated
products, by the constant term of E and by the rest, and the code
adds a unit of its Q71 to it, which centres it. The polynomial of the
logarithms, whose coefficients Sollya's `fpminimax` chooses, is
instead fitted to its value plus half of what its truncations take
from it.

The arguments of the largest errors found are in the section on
worst cases.

## The reduction of radians

`da_sin`, `da_cos` and `da_tan` give the kernel of `trig.h` an
angle r, at most 45 degrees in magnitude, which x is equal to modulo
π/2, with the multiple of π/2 that tells which of the sine and the
cosine to take, and their signs. Below 0.07 radian, x is not
reduced, and is taken to Q67 for the polynomials alone: the sine is
x times sin θ/θ, which they give. From 0.07 on, x = m 10^e, e being
from -17 to 112, and x 2/π, in quarter turns, is m' R_e' modulo 4,
R_e' = 2/π 10^e' modulo 4 for e' = e or e - 1, whichever is odd, and
m' = m 10^(e - e'), so that a row of `R` serves two exponents. It
holds R_e' in three words, rounded to 2^-190, within 2^-191 of its
value, which puts m' R_e' within 1.139e-38 degree. The products by
8 m' of the three words are exact, each in 128 bits, and their sum
at its units, the carries included and its low word left out, is x
2/π in units of 2^-129 quarter turn, truncated. The multiples of π/2
being powers of two in these units, nothing is divided: the two bits
above the fraction give the multiple, and the fraction, folded to
the nearest multiple, the reduced angle, within 1.437e-37 degree in
all, the unit of the truncation included.

How many words a row needs follows from the closest approach of an x
to a multiple of 90 degrees, where the reduced angle keeps only the
digits that the multiple has not cancelled. `closest_approach.ml`, an
OCaml program that the build does not need, uses Zarith to find it
exactly: the distance of x to the nearest multiple is 90 ||m α_e||
degrees, α_e being the fractional part of 10^e 2/π, held in 256 bits,
and ||.|| the distance to the nearest integer. The number of m of an
interval whose distance is below a threshold is a difference of two
sums of floors, which a reduction like Euclid's computes in a number
of steps logarithmic in the denominator; a binary search on the
threshold gives the least distance of each row, and another the m that
reaches it. Over the normal x of 0.07 or more, the least is r_min =
1.8253e-17 degree, 3.1858e-19 radian, at x = 34313236956574075E80. The
20 closest, m, e and the distance in degrees:

| m                 |   e | distance   |
|-------------------|-----|------------|
| 34313236956574075 |  80 | 1.8253e-17 |
|  6862647391314815 |  81 | 3.6506e-17 |
| 13725294782629630 |  81 | 7.3013e-17 |
| 36485106647049996 |   9 | 1.0508e-16 |
| 20587942173944445 |  81 | 1.0952e-16 |
| 29829666307839354 |  38 | 1.3986e-16 |
| 27450589565259260 |  81 | 1.4603e-16 |
| 37743321609863981 |   6 | 1.5058e-16 |
|  7467999876468729 |  95 | 1.7055e-16 |
| 31768144230532775 |  88 | 1.8056e-16 |
| 34313236956574075 |  81 | 1.8253e-16 |
| 27440869351310767 | -11 | 1.9987e-16 |
| 18926990017863219 |  21 | 2.1355e-16 |
|  4117588434788889 |  82 | 2.1904e-16 |
| 32986722862692829 | -15 | 2.2103e-16 |
| 33425447116770550 |  15 | 2.2516e-16 |
| 14271970803927375 |  59 | 2.3252e-16 |
| 30364522590948633 |  -5 | 2.3533e-16 |
| 35078707807392946 |  11 | 2.3638e-16 |
| 35346127895796455 | 104 | 2.4989e-16 |

There, the 128 bits of the reduced angle keep 67 of their own, and
three words are enough: the error of the reduction, 1.437e-37
degree, is 7.9e-21 of the reduced angle at most, 0.00031 unit in the
last place of a result.
From 4.0032 degrees on, the angle goes to the table of the kernel in
units of 2^-8 femtodegree, rounded to nearest, which moves it by
3.4e-20 radian at most: 0.0034 unit in the last place of the sine.
Below 4.0032 degrees, it keeps its relative precision: scaled by a
power of ten, its high 64 bits, from 2^60.68 to 2^64, carry it,
centred by half a unit, and the radians θ of the polynomials are
those of the high word of its 129 bits alone, 2π times that word in
Q67.

## Worst cases

The functions of `direct_deg.c`, `direct_rad.c`,
`inv_trig.c` and `log.c` are not correctly rounded: each
documents a bound on its error, in units in the last place of the
exact result, as `test-math-random.c` defines and measures it. This
section records the largest errors known. They are the largest
found, not proven maxima.
Those of `da_sind`, `da_cosd` and `da_tand` are close to what the
error can be at all, computed below: within 0.00002 for the sine,
0.00004 for the cosine and 0.0004 for the tangent, and those of
`da_sin`, `da_cos` and `da_tan` within 0.0001 for the sine, 0.0002 for
the cosine and 0.0004 for the tangent. The bounds of the others are
not computed that way, as the end of the next section tells, and their
searches were shorter.

The functions of `hyperbolic.c`, composed from those of the library,
round several times and are several units off. They have no bound:
`hyperbolic.h` gives with each the largest error known, rounded up.
These errors, found by a search of the places where the roundings
count most, are recorded here too.

### The largest error known of each function

| function   | bound | error   | argument              |
|------------|-------|---------|-----------------------|
| `da_sind`  | 0.504 | 0.50396 |  8.506801566365325    |
| `da_cosd`  | 0.504 | 0.50394 | 81.49319846235657     |
| `da_tand`  | 0.519 | 0.51807 | 88.56894477291725     |
| `da_sin`   | 0.508 | 0.50722 | 15.856435074849448    |
| `da_cos`   | 0.508 | 0.50714 | 73.9759012868492      |
| `da_tan`   | 0.516 | 0.51471 | 124.33770093273113    |
| `da_asind` | 0.507 | 0.50474 | -0.06920440490005753  |
| `da_acosd` | 0.507 | 0.50498 |  0.9975625374023649   |
| `da_asin`  | 0.507 | 0.50468 |  0.0039833178361544862|
| `da_acos`  | 0.507 | 0.50572 |  0.9999923351944822   |
| `da_log10` | 0.501 | 0.50000 |  0.9273520347768296   |
| `da_log`   | 0.501 | 0.50015 |  0.018258957445759745 |

| function      | bound | error   | x                       | n     |
|---------------|-------|---------|-------------------------|-------|
| `da_exp10`    | 0.501 | 0.50049 |  115.59558453641468     |       |
| `da_exp`      | 0.501 | 0.50048 | -281.84645001198941     |       |
| `da_exp10m1`  | 0.503 | 0.50211 | -0.016188810788167496   |       |
| `da_expm1`    | 0.502 | 0.50156 |  0.21978316641916474    |       |
| `da_log10p1`  | 0.501 | 0.50000 | -0.0726479652231704     |       |
| `da_log1p`    | 0.501 | 0.50015 | -0.9817410747950317     |       |
| `da_compound` | 0.509 | 0.50674 |  0.11202826290621188    |  2420 |
| `da_rootn`    | 0.501 | 0.50049 | 1.6333302192279144E+124 |    -3 |
| `da_rootnm1`  | 0.503 | 0.50209 | -0.07171053626029002    |     2 |

| function   | bound | error   | x                  | y                  |
|------------|-------|---------|--------------------|--------------------|
| `da_powr`  | 0.505 | 0.50305 | 1.1258663721992297 | 2497.7645031695606 |

`da_atan2d`, of bound 0.505, has its largest error known, 0.50351,
at y = 3.177170939598876E-6 and x = 4.646365843129711, and
`da_atan2`, of the same bound, 0.50402, at
y = -1.5428488654156496E-28 and x = 3.875058821547361E-20.
`da_atan`, which is `da_atan2(x, 1)`, was not searched apart.

`da_sincosd` returns what `da_sind` and `da_cosd` do.

The functions of `hyperbolic.c`, with the figure that `hyperbolic.h`
gives for each, the error rounded up:

| function   | `hyperbolic.h` | error   | argument             |
|------------|----------------|---------|----------------------|
| `da_sinh`  | 3.3            | 3.25005 | 10.597433572076314   |
| `da_cosh`  | 1.6            | 1.53673 |  2.0637443799539239  |
| `da_tanh`  | 2.6            | 2.51265 |  0.04005299160434968 |
| `da_asinh` | 1.9            | 1.89846 | 20.50382078030046    |
| `da_acosh` | 6.0            | 5.99170 |  1.0000000801035229  |
| `da_atanh` | 1.8            | 1.70843 |  0.9730501007934201  |

### The bounds

The following bounds are computed, not measured: half a unit for the
rounding, plus the most that the error before the rounding can be,
rounded up to the third decimal. For each argument, the constants are
taken as they are, the polynomials with the error they have there, and
every truncation of the kernel as anything from nothing to a unit of
its place, whatever the others are, which is more freedom than the
arguments have. The largest sum of these over the arguments of each
function:

| function   | before rounding | where                                |
|------------|-----------------|--------------------------------------|
| `da_sind`  | 0.00398         | 8.506799, a point of the table       |
| `da_cosd`  | 0.00398         | 81.493201, the same sine             |
| `da_tand`  | 0.01845         | 88.569048, the result below 40.032   |
| `da_sin`   | 0.00735         | 8.506799 degrees once reduced        |
| `da_cos`   | 0.00735         | the same                             |
| `da_tan`   | 0.01510         | 14.025468 degrees once reduced, the  |
|            |                 | result below 4.0032                  |

The computation was checked on 2.4 million arguments of each
function, the sine and the cosine sharing theirs: in exact
arithmetic, it gives the value that the library hands to its
rounding, and the error of that value is between the two ends
computed for its argument, within 0.0001 of one of them for some.

For `da_sin`, `da_cos` and `da_tan`, the same computation runs over
the three paths of `direct_rad.c`, on the reduced angle:
in the table, anywhere within half a unit of 2^-8 femtodegree of the
one it is given, and below 4.0032 degrees, its 129 bits anywhere from
1.087 units below their value to 0.087 above, the truncation and the
error of the reduction, and its scaled high word anywhere from its
value to a unit below. The sine and the cosine of the reduced angle
serve both `da_sin` and `da_cos`, and its tangent and cotangent
`da_tan`. The largest sums, over about 3 million arguments denser at
the tops of the decades of the results and at the points of the table:

| path         | result    | before rounding | where                     |
|--------------|-----------|-----------------|---------------------------|
| below 0.07   | sine      | 0.00219         | the top of a decade       |
|              | cosine    | 0.00008         |                           |
|              | tangent   | 0.00797         | the top of a decade       |
| table        | sine      | 0.00735         | 8.506799 degrees          |
|              | cosine    | 0.00109         | 47.002 degrees            |
|              | tangent   | 0.01364         | 8.506799 degrees          |
|              | cotangent | 0.01510         | 14.025468, below 4.0032   |
| below 4.0032 | sine      | 0.00482         | 2.294277, below 0.040032  |
| degrees      | cosine    | 0.00010         |                           |
|              | tangent   | 0.00883         | 0.229365, below 0.0040032 |
|              | cotangent | 0.01423         | 1.430953, below 40.032    |

The angles are those of the reduced angle, the numbers after them the
top of the decade that the result is just below. The computation was
checked against an instrumented copy of the library on 317556
finite nonzero arguments of each function, drawn as
`test-math-random.c` draws them: the value handed to the rounding is
always within the interval computed for its argument, and so is its
error.

The bounds of `da_log10`, `da_exp10`, `da_exp`, `da_exp10m1`,
`da_expm1`, `da_log10p1`, `da_log`, `da_log1p`, `da_compound`,
`da_powr`, `da_rootn` and `da_rootnm1` follow instead from the
analysis at the top of `log.c`, which bounds the error of the
logarithm by 2^-71.8 of its value and that of ten to the x by
1.38e-20 of its value, before the rounding.
For `da_exp10`, that is 0.00056 unit in the last place at most. For
`da_exp`, y = x log10 e is within 1.09 units of Q118 of its value,
which moves the result by less than 10^-35 of its value, and the
0.00056 of ten to the x is left. For `da_exp10m1`, it is the relative
error of its polynomial next to 0, 0.0028 unit in the last place at
most, and elsewhere the error of 10^x, from which 1 is taken exactly,
0.0020 at most. For `da_expm1`, it is the relative error of its own
polynomial next to 0, 0.0015 unit in the last place at most, and from
1/16 on the error of e^x, from which 1 is taken exactly, 0.0020 at
most as for `da_exp10m1`. For `da_log10` and `da_log10p1`, it is
0.00001 unit in the last place, at most. For `da_log` and `da_log1p`,
the logarithm in base ten is multiplied by ln 10 before the rounding:
the constant of ln 10 - 2 makes the result smaller by 3.8e-21 of its
value at most and, next to 1, that of `da_log1p` larger by 5.9e-22,
0.00017 unit in the last place at most in all. For `da_compound`, n
log10(1 + x) in Q64 is at most 1.62 units below its value and 0.62
above, the logarithm being within 0.62 unit either way and the
truncation of the product making it smaller by less than a unit, and
each unit moves the result by 0.005 unit in the last place at most,
to which the kernel of ten to the x adds 0.00056: 0.0087 in all. For
`da_powr`, y log10 x in Q69 is from 0.76 unit of Q64 below its value
to 0.63 above: the truncations of its factors and of their product
make it smaller, by 0.14 at most, and the logarithm, within 2^-71.8
of its value, by 0.62 either way: 0.0044 in all.

The error of y log10 x before rounding was mapped with an
instrumented library, which records it, against MPFR at 320 bits:
the relative error of the logarithm on 45 million x, by zone,
weighted by the largest |t| each path reaches from that x, 142.3
or less, and the error of y log10 x itself on 5.9 million pairs
whose |t| is from 120 to 142.3, with x in the decade of 1 or next
to 1. For a |t| of 142.3, the logarithm is from 0.553 unit below its
value, at 1.1257430340526963, to 0.543 above, at 1.1218686216397937,
and y log10 x from 0.53 below to 0.45 above. Two million pairs whose
result is just below the top of its decade were then drawn twice
against MPFR, with x anywhere, in the decade of 1 or next to 1: the
largest errors found are 0.50086 and 0.50099, and ten million pairs
drawn by `test-math-random.c` found 0.50097. The largest known was
found by choosing x first: of 30 million x, those that put |t| the
furthest from its value, for a |t| of 128.6, were kept, and 21
million y were drawn for them, for a result just below the top of a
decade near one end of the range. The largest errors are all for x
just below 1.1259, where |t| is up to 0.58 unit below its value;
MPFR at 2048 bits confirms the one of the table.

For `da_rootn`, the error of log10(x) is that of z W alone, whatever
the magnitude of the logarithm: its integer part is exact and the
table within 2^-118. Within 2^-71.8 of 0.0515 at most, and with the
division by n, through the reciprocal of |n| and a correction by the
remainder, which adds less than 2^-86, log10(x) / n is within
2^-76.1 of its value, 0.00023 unit of Q64: 0.000002 unit in the
last place, on top of the 0.00056 of ten to the x.

For `da_rootnm1`, u = log10(1 + x) / n keeps the relative precision
of the logarithm: next to 1, where Q119 would not, the logarithm is
the significand of x times a Q128 factor, as for `da_log10p1`, and
its quotient by n has 83 bits or more. Below 1/32, the result is u
times the polynomial of `da_exp10m1`, whose error is the error
before rounding with that of u: 0.0029 unit in the last place at
most, 0.0001 more than for `da_exp10m1`, whose argument is exact.
From 1/32 on, it is that of 10^u - 1, 0.0020, to which the error of
u adds 0.00004 at most.

The bounds of `da_atan2d`, `da_asind` and `da_acosd` follow from the
analysis at the top of `inv_trig.c`, which takes each truncation
as anything from nothing to a unit and the turn of each entry of the
table as MPFR gives it: 0.0043 unit in the last place before rounding
for the arctangent of a small quotient, which keeps its relative
precision, and 0.0035 in the table, to which the root of `da_asind` and
`da_acosd` adds up to 0.0022. Their errors before rounding were mapped
with an instrumented copy of the library on 1.5 million small
quotients and 300000 arguments of each function whose result is in
the top 2.5% of a decade below 4 degrees, the largest found being
0.0037 for `da_atan2d`, 0.0051 for `da_asind` and 0.0053 for
`da_acosd`, and 0.0021 in the table. Their largest errors were then
searched on 640 million arguments drawn so, 320 million of
`da_atan2d` and 160 million of each of the others, and 80 million
whose results are from 4.022 to 40.032 degrees, 30 million of
`da_atan2d` and of `da_asind` and 20 million of `da_acosd`. Those whose
value before rounding was within 0.0015 unit of a midpoint were
checked against MPFR.

`da_atan2`, `da_atan`, `da_asin` and `da_acos` take the same value
before rounding to radians, multiplied by 100π/180 in `K100`, which
is 2.2e-21 of its value above, where a rounding to Q64 could have
left 1.6e-20: 0.0001 unit in the last place at most. The relative
error of a small quotient is the same, and so are the bounds, but in
the table, which serves from 0.0702 radian on, a unit of 2^-64
radian weighs 0.0054 unit in the last place up to 0.40032 radian,
22.94 degrees, the top of a decade, against 0.0031 in degrees. The
same analysis, entry by entry, over the t of each of the entries 1
to 5, which alone give results below 0.40032, finds the error from
0.0037 unit in the last place below to 0.0014 above, entry 4 giving
the first and entry 2 the second, and from 0.0053 below to 0.0028
above with the root: the bounds hold, 0.505 for the arctangents and
0.507 for the others. The errors before rounding mapped on 1.2
million arguments of each function in each zone are, in units in
the last place, lowest and highest:

| result         | `da_atan2`     | `da_asin`      | `da_acos`      |
|----------------|----------------|----------------|----------------|
| top 2.5%, S    | -0.0039 0.0035 | -0.0039 0.0047 | -0.0055 0.0051 |
| 0.0702-0.40032 | -0.0035 0.0013 | -0.0046 0.0022 | -0.0046 0.0020 |
| 0.40032-0.7853 | -0.0003 0.0004 | -0.0005 0.0005 | -0.0005 0.0005 |
| 0.786-1.5707   | -0.0003 0.0004 | -0.0005 0.0006 | -0.0004 0.0005 |

The two zones where the error weighs the most were then searched on
124 billion arguments, from random starts and consecutive from
there: results in the top 2.5% of a decade below 0.07, 36 billion
of `da_atan2`, 21 billion of `da_asin`, its results below 4e-9 left
out, which are x itself to a fraction next to 0, and 31
billion of `da_acos`, and results from 0.0702 to 0.40032, 13, 12 and
11 billion. The 318 million whose value before rounding was within
0.0015 unit of a midpoint were checked against MPFR. The largest
errors before rounding found were 0.0040, 0.0048 and 0.0059 unit,
and the largest errors those of the table above, with 0.50351 for
`da_atan2` in the table, at y = -3.9322963456520996E-07 and
x = 1.2459662258383637E-06, 0.50453 for `da_asin` there, at
-0.30138406614910256, and 0.50457 for `da_acos`, at
0.952884258086597.

### Where they are

The error before the rounding counts most in the lowest decade of a
result, where a unit of the fixed point is worth the most units in the
last place, and is largest at the top of that decade when it is
relative.

  - Sine and cosine: a reduced angle next to a point of the table,
    here 8.5068 degrees, where the sine is below 0.4. The error
    before rounding is within 0.0040 on both sides of every such
    point.

  - Tangent: the inverse of the tangent of a small angle, when the
    result is just below 40.032, the top of a decade. The 60 bits
    kept of the divisor and two other truncations all make the
    result larger, by up to 0.018. The same happens below 89.857
    and 89.9857 degrees.

  - Sine and cosine in radians: the same places, once the angle is
    reduced, and 8.5068 degrees first, where the angle rounded to
    the units of the table, 2^-8 femtodegree, adds up to 0.0034 to
    the error of the kernel.

  - Tangent in radians: the inverse of the tangent, just below
    4.0032 in the table, for a reduced angle next to 14.0255
    degrees, where the error before rounding reaches 0.0151, and
    just below 40.032 by the path of the small reduced angles, which
    keeps their relative precision, where it reaches 0.0143.

  - Arctangent, arcsine and arccosine: a result just below 4.0032
    times a power of ten, where the table is not used and the error
    before rounding is relative, the arcsine and the arccosine
    adding that of their integer root. In radians, also a result
    from 0.0702 to 0.40032 in the table, where its error is worth
    1.7 times what it is in degrees.

  - Ten to the x: no place stands out. The error before rounding,
    within 0.0005 everywhere it was mapped, is that of the rounding
    of d and of the truncations of |d| E, at the top of a decade.

  - Ten to the x less one: x next to ±0.0162, where the result is
    just below 0.04003, the top of its decade, and the polynomial
    next to an extremum of its relative error.

  - e to the x less one: x from 1/16, where the kernel of ten to the
    x takes over, to 0.3367, where the result is 0.40032: the result
    has the unit of 0.04 and the error of e^x, which is that of
    ten to the x at the top of a decade times 2.5 e^x. It is largest
    for x from 0.2197 to 0.2210, 0.0016 above the exact value. Next
    to 0, it is within 0.0009, below the exact value.

  - (1 + x)^(1/n) - 1: a result just below 0.04003 in magnitude,
    as for ten to the x less one, of which it has the polynomial:
    the error before rounding is largest for results from 0.0370 to
    0.0385, 0.00204 above the exact value, and from -0.0370 to
    -0.0358, 0.00209 below it in magnitude. It is within 0.0015 for
    the results just below 0.0040032, 0.0013 just below 0.40032,
    where the kernel of ten to the x has taken over, and 0.0006 in
    the other decades.

  - Logarithm and log10(1 + x): the error before rounding is within
    0.00001 everywhere, and below 0.0000015 except next to 1, where
    it reaches 0.0000051 below the exact value and 0.0000039 above
    for x from 0.920 to 0.930 and from 1.078 to 1.087: the result,
    about ±0.035, is just below 0.04003, the top of its decade.

  - (1 + x)^n: x from 0.10 to 0.1259, in the zone of 10^16 for
    1 + x, where z is the largest and the logarithm up to 2.1e-22 of
    its value too small, with an |n| from 2300 to 2700 whose product
    by the logarithm leaves almost a unit to its truncation: |y| is
    then up to 1.6 units of Q64 too small, and the result is at the
    top of a decade, with |y| above 100.

The errors of the functions of `hyperbolic.c` are those of the
operations they call, each within about half a unit of its own
result. They count most where an intermediate result is rounded in
a decade above that of what is computed from it, half its unit being
five of the smaller, and at the top of the decade of the result,
where a relative error is the most units in the last place.

  - `da_sinh`: t = e^|x| - 1 from 2 to 1 below 4.0032 times a power
    of ten, from 38.032 to 39.032 for the first: 1 + t is exact,
    below the decade in which t + 2 rounds, and its double rounds
    there too. Both errors depend on the last digit of t: they
    cancel when it is 0, 1, 2, 8 or 9, and are together worth 5 units
    of t for the others, 2.5 units of the result, which is about
    t / 2 with the unit of t. The error of t adds 0.25 and the
    rounding of the quotient 0.5. This happens for |x| next to 3.68,
    5.99, 8.29, 10.60, 12.90, 15.20 and 17.51.

  - `da_cosh`: |x| just below 2.0643, where the result is just below
    4.0032 and h = e^|x| / 2, 3.94, in its decade: the error of h,
    up to one unit, counts for 0.98, the quotient 0.25 / h adds 0.05
    and the sum rounds.

  - `da_tanh`: a result just below 4.0032 times a power of ten, from
    4.0032e-6 to 0.040032. The four errors, of t = e^-|x| - 1, of
    1 + t and t + 2, which is the same in both, of the denominator
    and of the quotient, are worth about 0.52, 0.98, 0.52 and 0.5
    unit just below 0.040032.

  - `da_asinh`: |x| just above 20.5038, where a + q, which is
    e^r - 1 for the result r, passes 40.032: its unit is 100 times
    that of r, 3.714, and half of it moves r by 1.22 units. The
    errors of q and of the root it is computed from add 0.18, and
    `da_log1p` half a unit.

  - `da_acosh`: t + s above 4.0032 times a power of ten when s and
    the result are below it, s being the hyperbolic sine of the
    result and t + s its e^r - 1. The sum then rounds in the decade
    above the result, where half a unit is five of the result's, to
    which the root and `da_log1p` add half a unit each. x is 1 plus
    a multiple of 1e-16, and few x are there: at most one for a
    result next to 4.0032e-6, 320 next to 4.0032e-5, where x is next
    to 1.0000000008, 320651 next to 4.0032e-4, where x is next to
    1.00000008, and 320 million next to 0.0040032. The sum counts for
    less as the result grows, t + s being divided by 1 + t + s.

  - `da_atanh`: |x| from 0.6022 to 0.9993, where log10(1 - |x|) is
    from 0.40032 to 3.176 in magnitude, a decade above log10(1 + |x|):
    their difference rounds, half a unit after the half unit of the
    first and 0.05 from the second, and the product by ln 10 / 2,
    in the same decade, makes that 1.21 units before its own
    rounding, the result being below 4.0032. The same happens for
    the smaller |x| between the two at which the logarithms pass
    4.0032 times a power of ten, next to 9.2177 times that power.

### Other peaks

The largest errors found at the other places where the error before
rounding has a local maximum:

| function   | error   | argument            | where                     |
|------------|---------|---------------------|---------------------------|
| `da_sind`  | 0.50386 | 22.017600270766119  | another table point       |
| `da_sind`  | 0.50366 |  2.2942771589400011 | no table, sine below 0.04 |
| `da_cosd`  | 0.50385 | 67.98240145790127   | another table point       |
| `da_tand`  | 0.51784 | 88.56898778552451   | same place as the largest |
| `da_sin`   | 0.50678 | 71.95095605781997   | another table point       |
| `da_sin`   | 0.50476 | 12.52632806246668   | small angle, sine         |
| `da_cos`   | 0.50663 | 70.38015815201665   | another table point       |
| `da_cos`   | 0.50479 | 23.521902403674605  | small angle, sine         |
| `da_tan`   | 0.51320 | 70.71081080894296   | small angle, cotangent    |
| `da_tan`   | 0.51306 | 40.98917761070089   | table point, tangent      |
| `da_tan`   | 0.50843 | 65.96944395286633   | small angle, tangent      |

### How the known worst errors were found

The 64-bit haystack is too large for random testing to get close: one
million random inputs for each function, with the seed 1,
`./test-math-random 1 1000000`, reach only the bounds summarised
below:
```
sin       bound 0.504, worst 0.50278 at -0.019220882461691444
cos       bound 0.504, worst 0.50244 at 265.35540754075205
tan       bound 0.519, worst 0.50766 at 89.84602223235581
sin_rad   bound 0.508, worst 0.50507 at -0.35122709971845843
cos_rad   bound 0.508, worst 0.50510 at -1.6010653184066378E+45
tan_rad   bound 0.516, worst 0.50901 at -376.86725960203646
exp10     bound 0.501, worst 0.50018 at -64.46678784880961
exp       bound 0.501, worst 0.50006 at 53.15693600104206
exp10m1   bound 0.503, worst 0.50109 at -0.031250000000000044
expm1     bound 0.502, worst 0.50042 at 0.264906401178873
log10     bound 0.501, worst 0.50000 at 0.9999999999936182
log10p1   bound 0.501, worst 0.50000 at 1.0713669309868253E-76
log       bound 0.501, worst 0.50012 at 865763868858629.7
log1p     bound 0.501, worst 0.50006 at 2301131672646251.6
asin      bound 0.507, worst 0.50154 at -6.8E-05
acos      bound 0.507, worst 0.50230 at 0.998335558918163
asin_rad  bound 0.507, worst 0.50319 at -0.00038601765790609764
acos_rad  bound 0.507, worst 0.50257 at 0.955746143261813
atan_rad  bound 0.505, worst 0.50259 at 0.00035369182300173268
compound  bound 0.509, worst 0.50451 at -0.0992800745258957
          with n = -2832
rootn     bound 0.501, worst 0.50026 at 2.4980018530623105E+52
          with n = -1
rootnm1   bound 0.503, worst 0.50173 at 0.07831941762124893
          with n = -2
powr      bound 0.505, worst 0.50081 at 0.9308900593469792
          with y = 4003.199668773767
atan2     bound 0.505, worst 0.50185 at -3.948792638174403E-127
          with x = 5.78E-75
atan2_rad bound 0.505, worst 0.50297 at -4.125467788279954E-102
          with x = 1.4708189506038812E-101
```

Instead, an instrumented version of the library records the 128-bit
value that `nearest` receives, and MPFR gives its error on a regular
grid of arguments: this shows where the error before rounding peaks.
Every consecutive representation of such a place is then tried, a few
billions of them, and those whose value before rounding is next to a
midpoint are checked against MPFR. The result is wrong by half a unit
plus the distance of the exact value to the midpoint when the two are
on different sides of it.

The error of ten to the x before rounding was mapped on 300000
arguments in each of these places: ten to the x
anywhere, and with a fraction from 0.55 to 0.6025, below the top of
its decade; ten to the x less one from -1/32 to 1/32, uniformly and
in magnitude, from 1/32 to 1, from -1 to -1/32, from 1 to 128.6,
from -17 to -1, and with a result just below 0.40032; `da_compound`
on rates with six decimals and on x from -0.15 to 0.35 with the n
that brings n log10(1 + x) anywhere between the thresholds of
overflow and underflow. Then, against MPFR, one million consecutive
representations below each of six x whose ten to the x is just below
4.0032 times a power of ten, 400000 around each of seven x of
`da_exp10m1`, next to ±0.0162, ±0.0017, 0.0955, 0.1005 and 0.1462,
and 1.6 million pairs of `da_compound`.

The error of `da_compound` before rounding was then taken apart, as
the analysis at the top of `log.c` does, with the instrumented
library. That of n log10(1 + x), in Q64, is |y| times the relative
error of the logarithm, less the fraction that the truncation of the
product drops. Mapped against MPFR on 1.5 million x, the relative
error of the logarithm is from 2.08e-22 below its value, next to
0.1258, to 2.14e-22 above, next to 0.1225. Ten to the x adds 0.0005
unit at most at the top of a decade. For x drawn in each region, from
1.4e-7 to 10^6 and from -0.6 to -1.4e-7, every n that puts the result
in the top 1% of a decade, with |y| from 100 on, and leaves a fraction
below 0.1 or above 0.9, was computed as the library does, and the
values before rounding within 0.0075 unit of a midpoint checked
against MPFR: 20 processes of 12 minutes, 7 of them from 0.10 to 0.16,
tried 94 billion pairs and found 0.50674 at the arguments of the
table, which MPFR at 2048 bits confirms. Then 12 more, from 0.118 to
0.1259 and from -0.099 to -0.094, where the logarithm is the furthest
below its value, with |y| from 115 on, tried 43 billion and found
0.50664. Elsewhere, the largest were 0.50631 from -0.099 to -0.06,
0.50545 from -0.6 to -0.1, 0.50531 for the other x from 1.4e-7 to 0.1
in magnitude, 0.50529 from 0.16 to 0.36, 0.50513 from 0.36 to 3.5 and
0.50485 above.

`da_exp` has the kernel of ten to the x, whose error before rounding
is largest at the top of a decade. 16 processes each tried 10 million
consecutive representations from 300 x drawn so that e^x is from 3.8
to 4.0032 times a power of ten, 48 billion x in all, and checked
against MPFR the 47 million whose value before rounding is within
0.0005 unit of a midpoint. The largest error before rounding found was
0.000499 unit, and the largest error 0.50048, at the argument of the
table, whose exact value is 0.00048 below the midpoint and which ends
the cases of `da_exp` in `test-fixed.c`.

The error of `da_expm1` before rounding was mapped on 400000
arguments in each of eight ranges, the two signs of 4.0032e-18 to
1/16, of 0.004 to 0.04, of 0.04 to 1/16 and of 1/16 to 39, then on
3 million from 1/16 to 0.4 and as many from 0.2158 to 0.2262. 16
processes then each tried 4 billion consecutive representations, 64
billion x in all, from where the map is largest: ten x from 0.199
to 0.337, 0.0720, -0.0669, and next to 0, 0.003995, 0.0321 and
-0.0331. The 141 million whose value before rounding is within
0.0011 unit of a midpoint were checked against MPFR. The largest
error before rounding found was 0.00159 unit, and the largest error
0.50156, at the argument of the table, which ends the cases of
`da_expm1` in `test-fixed.c`; next to 0, they were 0.00084 and
0.50083, at 0.003994882873972777.

`da_log10`, on the kernel of `da_log10p1`, was searched as the
functions of `direct_deg.c` were. The error before rounding, mapped
against MPFR on random x over the whole range, then by bins of 0.001
next to 1, is largest at the places told above: on 500000 x in each
of the two ranges, it is from 0.0000051 below the exact value to
0.0000039 above. 12 processes tried 190 billion consecutive
representations from 24 x drawn in each range, and checked against
MPFR the 3.4 million whose value before rounding is within 0.000009
unit of a midpoint. The largest errors, 0.5000049 at the argument of
the table, whose less 1 is the argument of the largest of
`da_log10p1`, the same 0.5000049, and 0.5000048 at
0.9262807200503043, 0.9276850661918896, 1.0792782853847583 and
0.9227548609202185, end the cases of `da_log10` in `test-fixed.c`,
and MPFR at 2048 bits confirms them.

`da_log` and `da_log1p` round the logarithm in base ten times ln 10,
computed as 2 + (ln 10 - 2), the second constant 0.32 unit of Q65
below its value, 3.8e-21 of ln 10: 0.000151 unit in the last place
at the top of a decade, to which the logarithm in base ten, within
2^-71.8 of its value, could add 0.0000094. Next to 1,
`da_log1p` has its own constant, and its error before rounding,
mapped on 200000 x below the top of each decade from 0.040032 to
4.0032e-17, of either sign, is above the value, by 0.000027 at
most. The map of 200000 x in each of the places where the result is
in the top 0.01% of a decade, from -40.032 to 40.032, found the
largest, 0.0001526 below, for results just above -4.0032: x next to
0.01826 for `da_log`, and next to -0.98174 for `da_log1p`. 24
processes then tried 2 billion consecutive representations each,
12 for each function, from x spread over these places, and checked
against MPFR the 14.7 million whose value before rounding is within
0.000153 unit of a midpoint. The largest errors, 0.5001524 for both
functions, are at the arguments of the table, and MPFR at 2048 bits
confirms them.

The error of `da_rootn` before rounding is that of ten to the x:
on the largest errors, the logarithm and the division add 0.00004
unit at most. Mapped on 120 million results in the top 1% of a
decade for n = -1, x being the power n of the result, rounded, then
on fewer for n from -100 to 12, it is the same for every n and every
decade there, from 0.00046 unit below the exact value to 0.00034
above, and moves by as much from one x to the next, so that no place
stands out. 120 processes, 12 at a time, each tried 4 billion
consecutive representations from an x whose result is in the top 1%
of a decade, 72 with n = -1 and 12 for each of -3, -2, 2 and 3, 480
billion x in all, and checked against MPFR the 413 million whose
value before rounding is within 0.00043 unit of a midpoint. The
largest error was 0.500444, at x = 2.5077143052276479E-84 and
n = -1, and from 0.500442 to 0.500443 for each other n. The values
before rounding were further above the exact value, by 0.000465,
only for results 1.38% below the top of a decade, where consecutive
subnormal x had brought one process. Mapped again on 40 million
results in the top 2% of a decade, for n = -3, the error of ten to
the x before rounding is from 0.00045 unit below the exact value to
0.00024 above in the top 0.6%, but 0.00036 above at 1% below the
top, 0.00050 above at 1.57%, and 0.00049 below at 1.98%: there, the
argument of the polynomial is from -1/32 to -0.0226. Another 120
processes then tried as many x from 120 others, whose result is
from 0.9% to 2% below the top of a decade, and checked the 480
million within 0.0005 unit of a midpoint: the largest error is
0.5004918, at the arguments of the table, and 0.5004911 for n = -1,
at x = 2.5393053077167833E-66. 60 processes tried as many x for ten
to the x, k + f for k from -126 to 127 with the results in the same
places, and checked 240 million: the largest error is 0.5004895, at
the x of the table. MPFR at 2048 bits confirms them.

The error of `da_rootnm1` before rounding was mapped on 30000 results
in the top 0.03% of each decade from 4.0032e-24 to 4.0032e-18 and from
4.0032e-7 to 4.0032e6, of either sign below 1, with n from -12 to 12
or any, x being the power n of 1 + the result, less 1, rounded; then
on 400000 results across the decade below 0.040032, where it is
largest. 24 processes then each tried 4 million consecutive
representations of x from 150 such x, whose result is from 0.0370 to
0.0385 or from -0.0370 to -0.0358, with n from -12 to 12 for two
thirds of them, up to 1200 in magnitude or to 2^31 for the others:
13.4 billion arguments, of which the 60 million whose value before
rounding is within 0.00215 unit of a midpoint were checked against
MPFR. The largest error is 0.5020869 at the arguments of the table, a
negative result, and 0.5020447 for a positive one, at x =
0.16042616477914324 and n = 4; MPFR at 2048 bits confirms both. The
same search again, 13.5 billion arguments of which 48 million were
checked, found 0.5020852 at x = 112146.33224108185 and n = -310 and,
for a positive result, 0.5020424 at x = 0.11704475000125834 and n = 3.

`da_sin`, `da_cos` and `da_tan` were searched at the places where the
computation of their bounds finds the largest errors before rounding,
with a copy of `direct_rad.c` that records what
`nearest` receives. Each of 24 processes tried 250 million consecutive
arguments from each of ten starts, x below 125 whose reduced angle is
next to 8.5068 degrees or just below 17.514, or whose sine is just
below 0.040032, for `da_sin` and `da_cos`, and for `da_tan`, whose
cotangent is just below 40.032 or 4.0032, or whose tangent is that of
8.5068 degrees or just below 0.0040032. From one argument to the next,
the reduced angle moves by 6e-13 degree at most, and stays where the
bounds peak. Those whose value before rounding is within 0.003 unit of
a midpoint, 0.006 for `da_tan`, were checked against MPFR: 60 billion
arguments in all, of which 541 million were checked. The largest
errors, 0.50722, 0.50714 and 0.51471, at the arguments of the table,
which MPFR at 4096 bits confirms, are 0.0001, 0.0002 and 0.0004 below
the bounds computed before their rounding up, 0.50735 for the sine and
the cosine and 0.51510 for the tangent.

The functions of `hyperbolic.c` were searched last, and otherwise:
there is no value before rounding to record, their errors being the
sum of those of several roundings, and where these count most
depends on the decades of the intermediate results. A copy of
`hyperbolic.c` whose operations record their results gave these for
any argument. From a grid of 50 arguments per decade, from 4.0032e-27
to 40032, bisection found every argument at which an intermediate
result or the result of a function changes decade, or the function
its formula: 1134 arguments for the six functions. On each side of
each, 20000 arguments were drawn in each of the windows of 10^2 to
10^15 representations, or all of them tried in a window that has
fewer; 20000 more were drawn in each hundredth of each decade from
4.0032e-31 to 40032. The exact result was approximated by the
functions of the C library in `long double`, with a correction for
the conversion of the argument: the error so measured is within
0.006 unit of the one MPFR gives at the six arguments of the table,
and takes 0.55 microsecond for an argument, the function included.

This found the places told above. 85.7 billion arguments were then
tried there, all of those of a window that has 2.5 billion or fewer
and arguments drawn in the others. The 64 million whose error was
within 0.05 unit of the twelfth largest met so far by their process
were checked against MPFR at 256 bits, with the oracle and the
measure of `test-math-random.c`. The six arguments of the table,
with the results returned, end the cases of `test-fixed.c`.

  - `da_sinh`, 18.8 billion: 4 billion drawn in each of the four
    windows next to 3.68, 5.99, 8.29 and 10.60, which have 2.5e14 to
    2.5e10 arguments, and all of the 2.5 billion next to 12.90, 250
    million next to 15.20 and 25 million next to 17.51. The largest
    errors of the seven windows are 3.21203, 3.24624, 3.24958,
    3.25005, 3.15983, 3.24926 and 3.24010.

  - `da_cosh`, 11 billion, drawn in the 10^15 and the 10^13
    representations below 2.0643: 1.53641 and 1.53673.

  - `da_tanh`, 25.2 billion, drawn in the 10^14 and the 10^12
    representations below each of the nine arguments whose result is
    4.0032 times a power of ten, from 4.0032e-9 to 0.40032. The
    largest errors are 2.21385 for the first, below 2.17 for the
    next two, 2.48439, 2.48822, 2.49403, 2.49126 and 2.51265 for the
    results from 4.0032e-6 to 0.040032, and 2.46291 for the last.

  - `da_asinh`, 14.4 billion, drawn in the 10^13 and the 10^11
    representations above 20.5038, above 2.8318, where 1 plus the
    root passes 4.0032, and below 0.9, where the formula changes:
    1.89846, 1.87105 and 1.86464.

  - `da_acosh`, 2.32 billion: all the arguments of the three windows of
    320 to 320 million told above, where the largest
    errors are 5.82736 at 1.0000000008012595, 5.99170 and 5.97801 at
    1.0000079986795517, and 2 billion drawn in the fourth, of 3.1e11
    arguments next to 1.0008, where the result is next to 0.040032:
    5.78778.

  - `da_atanh`, 14 billion: 8 billion drawn from 0.6022 to 0.9993,
    and 2 billion in each of the windows next to 9.2177e-5,
    9.2177e-4 and 9.2177e-3: 1.70843, 1.70796, 1.70816 and 1.70831.
