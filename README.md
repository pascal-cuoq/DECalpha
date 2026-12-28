This is DEC α version 1.0, the "Dec 26, 26" release.

DEC α is a new 64-bit decimal floating-point format, and a C11 library to
manipulate this format.

The advantage of a decimal floating-point format over the widespread
hardware implementations of binary floating-point is that decimal
floating-point allows to represent exactly values such as 123E45 or
0.1 in a compact manner. Note that in a decimal floating-point system
with at least 3 digits of precision, the value 3.14 is represented
exactly, but π isn't represented any more exactly in decimal than it
is in binary. For computations that involve physical measurements or
any constants not chosen by humans (including the irrational values π
or e, or the Avogadro constant until 2019-05-20), binary
floating-point is more efficient. Decimal is only better in specific
usecases such as monetary computations or computations involving the
Avogadro constant after 2019-05-20
(https://en.wikipedia.org/wiki/Avogadro_constant ).

DEC α represents numbers with 16 or 17 decimal digits of
precision. Unlike in many other decimal floating-point formats, each
representable value has only one representation, and each 64-bit unsigned
integer represents some DEC α value (which can be a NaN value).

For an expository, executable example, see the file TUTORIAL.md.

## Who this library is for

The state of decimal floating-point, rare in hardware and found mostly
in libraries few programs use and that their authors have not bothered
optimising much, may suggest that people who ask for decimal actually
want something else: arbitrary precision, rationals, or symbolic
computation. The computation `0.1 + 0.2` may be the first one novice
programmers stumble on, and that is solved by using base 10, but anyone
who thinks the problem was base 2 is going to be disappointed when next
they compute `(31 / 3 - 10) * 3`.

What decimal provides is that the numbers people write (prices, rates,
coordinates in decimal degrees) are the numbers the program computes
with, and that a result fitting in 16 digits is exact, which the
inexact flag confirms. DEC α was designed for any computations where
this is useful and where a fixed 64-bit format is enough:
finance-adjacent ones, with `da_compound`, `da_rootnm1`, `da_powr` and
the rounding modes of `da_quantize`, navigation-adjacent ones, with
trigonometric functions in degrees (`da_sind` to `da_atan2d`),
correctly rounded `da_hypot` and `da_hypot3`, and statistics-adjacent
ones (the type `da_acc` behind `da_hypot` and `da_hypot3` is exposed
and can be used to compute accurate means and standard deviations, by
accumulating the differences from any one of the data, without
bothering with the complexity and cost of Welford's online algorithm).

## What sets DEC α apart

The DEC α values of positive sign are represented in increasing order
from 0 (representing +0) to 0x7f8e38e38e38e38e (representing the
maximum finite value, 4.0031996687737742E128) and 0x7f8e38e38e38e38f
(representing +inf). Within this range, the next representable value
after a DEC α number D can always be obtained by adding one to the
representation of D. This aspect is similar to binary IEEE 754
formats, although the decimal formats specified in IEEE 754-2008 do
not have these properties. These properties are also absent from
.NET's 128-bit decimal format and Douglas Crockford's DEC64 format.

Being available as a C library also distinguishes DEC α from both. Its
only exotic requirement is a 128-bit integer type, so it should work
with many old compilers as long as they target a 64-bit processor, and
with many 32-bit processors given a modern compiler. This should
include the eponymous architecture, DEC Alpha: GCC still targets it,
and though it does not implement `_BitInt` there, it provides
`__int128` as on every 64-bit target, as it has since GCC 4.6 (C11's
`_Thread_local`, for the inexact flag, needs GCC 4.9). `test-fixed`,
cross-compiled for Alpha with GCC 11, passes under QEMU.

DEC α does not rely on binary floating-point instructions. A given
version computes the same results everywhere, regardless of rounding
mode or other state (its x86-64 assembly functions return results
bit-identical to the C), though results may change from one version to
the next. It can run on a RV64IM processor without floating-point, and
if you were going to embed binary floating-point emulation only for a
few computations where decimal is at least as appropriate, you can
embed DEC α in its place: it is small and featureful. Only the
compatibility layer in `compatibility.c`, aiming at breadth rather
than purity, uses binary floating-point and breaks the guarantees
above.

## Representation

A DEC α value is a 64-bit unsigned integer `r`. Bit 63 is the sign and
the 63 remaining bits encode a magnitude, as follows.

* `r` below `DECADE_LO` = 4003199668773775 is zero or a subnormal, of
  value `r` × 10^-142.
* Otherwise, let `o` = `r` − `DECADE_LO`. The biased exponent is
  `e` = `o` >> 55, and the significand is `sd` = `DECADE_LO` + (`o` mod
  2^55). For `e` from 0 to 254, the value is `sd` × 10^(`e` − 142), with
  `sd` between `DECADE_LO` and `DECADE_HI` = 40031996687737742.
* `e` = 255 encodes infinity when `sd` is `DECADE_LO`, and NaN otherwise.

Each decade thus contains exactly 2^55 significands, so that splitting
a representation into exponent and significand is a subtraction and a
shift. The gap between two consecutive values is one unit inside a
decade, and eight units at the boundary between two decades, because
9 × `DECADE_LO` exceeds 2^55 by 7.

Unlike in IEEE 754 binary formats, where biased exponent 0 encodes the
subnormals and they share the scale of biased exponent 1, here biased
exponent 0 is the first normal decade, from `DECADE_LO` × 10^-142 up.
The subnormals form a separate range below `DECADE_LO`, for which the
computation of `e` is not defined. They share the scale of the first
normal decade instead: `sd` = `r` when `e` = 0, so the value is
`r` × 10^-142 for every `r` below `DECADE_LO` + 2^55, with a gap of
one unit, not eight, at `DECADE_LO`.

## Precision

Every decimal number with at most 16 significant digits is represented
exactly when it is within range. A decimal number with 17 significant
digits is represented exactly when its 17 digits form an integer at most
40031996687737742. The README's "16 or 17 digits" should be read with
this in mind: a 17-digit number that starts with 5, 6, 7, 8 or 9 is
rounded, as are some 17-digit numbers starting with 4.

The boundary at 4.0032 × 10^k is a trade-off. The alternative could
have been decades of 9 × 10^15 significands starting at 10^15,
representing exactly the 16-digit decimals, with 1024 decades of
exponent range instead of 255, at the cost of a division by a constant
when splitting a representation. On modern processors such a division
compiles to a multiplication by a precomputed reciprocal, and the
alternative remains worth exploring.

The choice of 2^55 significands keeps the separation of exponent and
significand a subtraction, a shift and a mask, in software as in
hardware. IEEE 754 arguably gave this up when it defined two encodings
for its decimal formats: the binary integer encoding, meant for
software, stores the exponent at one of two positions depending on the
two leading bits of the combination field, and the densely packed
encoding, meant for hardware, stores the digits three by three in
declets that need decoding. This is a genuine simplification, but a
modest one: extracting the fields is a small part of any operation,
whose cost is dominated by the divisions by powers of ten of the
rounding, and the division by a constant that decades of 9 × 10^15
significands would need costs a few cycles on modern processors. The
properties of DEC α that stand on their own are the unique
representation and the monotone encoding, which do not depend on the
number of significands per decade.

The choice of 55 in 2^55 buys worst-case relative precision at the
cost of range. The unit roundoff, the largest relative error of
rounding to nearest, is half a unit divided by `DECADE_LO`:

| Format                 | Unit roundoff |
|------------------------|---------------|
| DEC α                  | 1.25e-16      |
| IEEE 754 binary64      | 1.11e-16      |
| IEEE 754 decimal64     | 5e-16         |

DEC α is thus almost as precise as binary64 in the worst case, while
decimal64 is four times less precise.

The largest finite value is `DECADE_HI` × 10^112, about 4.0032e128.
The smallest normal value is `DECADE_LO` × 10^-142, about 4.0032e-127,
and the smallest subnormal is 10^-142. The range is small compared to
decimal64, which extends from 10^-398 to almost 10^385. The exponent
bias of 142 follows the IEEE 754 convention that the overflow threshold
times the smallest normal value is about the square of the radix: the
reciprocal of every normal value is finite, 1/x is subnormal when x
exceeds about 2.5e126, and 1/x overflows to infinity only when x is
itself subnormal, below about 2.5e-129.

A small exponent range, as long as it remains reasonable for the
intended uses of a decimal format, also keeps the library small: the
table used in the argument reduction of the trigonometric functions in
radians has a size linear in the number of possible exponents. Fast
correctly rounded conversion between DEC α and binary floating-point
formats would likewise need tables whose size grows with the exponent
range.

## Rounding

All operations return the representable value nearest to the exact
result, with ties going to the even representation, but for
`da_mul_q64_prepared`, the product by a constant prepared in binary,
whose ties, which only some constants have, go away from zero. Since
`DECADE_LO` is odd, the parity of a representation is that of its
significand, and this holds across decade boundaries as well: on the
midpoint between `DECADE_HI` × 10^k and `DECADE_LO` × 10^(k+1), which is
40031996687737746 × 10^k, the result is `DECADE_HI` × 10^k.

The same rule decides overflow: a result rounds to infinity when it is
strictly greater than 40031996687737746 × 10^112, and to the largest
finite value when it is at most that midpoint. A result below half the
smallest subnormal rounds to zero.

There is no other rounding mode for the operations. A program that
wants a result to a given number of decimal places, rounded in a given
direction, can use `da_quantize`, which takes a rounding direction,
the five of IEEE 754 and one more, as `int64_of_da` does for an
integer result. Of IEEE 754's exception flags, only inexact exists, as
an option selected at compile time.
Overflow, underflow, division by zero and invalid operation cannot be
observed other than through the result. This is a deliberate
simplification.

## Special values

Zero is signed. A product or quotient that is zero has the exclusive-or
of the signs of the operands. A sum that is exactly zero is +0, except
that (−0) + (−0) is −0. A result that underflows to zero keeps the
sign the exact result would have.

Infinities behave as in IEEE 754: x / 0 is infinite with the sign of x
for x nonzero and finite, and inf − inf, 0 × inf, 0 / 0, inf / inf,
the remainder of inf or by 0 and the square root of a negative number
are NaN. The square root of −0 is −0.

Every representation above that of infinity, in either sign, is a NaN.
There are 32025597350190192 of them per sign, no distinction between
quiet and signalling, and no a priori meaning attached to the payload.
An operation with NaN operands returns its first NaN operand unchanged.
An invalid operation with non-NaN operands returns the NaN of
representation `DA_R_NAN`, just above +inf.

## Ordering

The representations of values of positive sign are in increasing
order, as the introduction says. Values of negative sign are in
sign-magnitude form, so their representations are in decreasing order
of value, as in the IEEE 754 binary formats. A total order in the sense
of IEEE 754's `totalOrder`, with −0 below +0, negative NaNs below −inf
and positive NaNs above +inf, is obtained by comparing as signed 64-bit
integers the representations transformed by
`r ^ (((int64_t)r >> 63) & INT64_MAX)`. `da_total_order` implements it.

## The library

The library is the files `dec-alpha.c`, `printing.c`, `direct_deg.c`,
`direct_rad.c`, `inv_trig.c`, `trig.c`, `log.c` and `acc.c`, with
their interface in `dec-alpha.h` and what they share among themselves
in `internal.h`, and `demo.c` is a program that shows it off. On
x86-64 ELF targets and x86-64 macOS, when compiling for processors
with BMI1, BMI2 and LZCNT (x86-64-v3, from Haswell and Zen on), the
core functions are provided as assembly code that's smaller than GCC
or Clang produce at -Oz and faster than what they produce at -O2. The
source for editing is in `x86-64.S` (for technical reasons, macOS
builds compile `x86-64-macOS.S` instead, generated from it by simple
pre-processing).

The file `dec-alpha.c`, or the assembly file if applicable, holds the
arithmetic, the comparisons and the conversions from and to strings.
The library uses no binary floating point: `da_sqrt`, `da_acc_sqrt`,
and the arcsines and arccosines come with their own square root
implementation using integer operations only, so that no result
depends on the rounding mode of the processor, and no flag of
`<fenv.h>` is ever raised.

`printing.c` holds everything that writes to a stream or allocates,
so that programs that need neither can leave it out. The locale is
ignored both when printing and when parsing.

The library needs a 128-bit unsigned integer type for the products of
two significands and the quotients of such products: C23's
`unsigned _BitInt(128)` when the compiler provides it, which Clang 14
and later do on every target, and GCC 14 and later on IA-32, x86-64
and little-endian AArch64, joined in GCC 16 by 32-bit ARM and RISC-V,
in any language mode, and otherwise the `__uint128_t` extension of
older GCC and Clang, from GCC 4.6 and Clang 3.3 on, which only 64-bit
targets provide.

With either type, the 64×64→128 multiplication compiles to one or two
instructions on 64-bit processors. The division does not compile to
the processor's 128/64→64 division, which faults when the quotient
exceeds 64 bits: compilers cannot prove that it does not, and call the
128-bit division of their runtime library instead, `__udivti3` in
libgcc and in compiler-rt. That routine reaches the same instruction
when the divisor fits in 64 bits, as every divisor of the library
does, a result being divided in two steps when its power of ten
exceeds 64 bits, and the call costs a few cycles over the instruction
alone.

The command `make` builds the demonstration with the project's warning
flags and `-march=native`, where the compiler accepts it, so that the
assembly is used if the processor building it has these extensions.
No maths library is needed at link time.

A build for other machines, such as a distribution's package, gives
`CFLAGS` and `CXXFLAGS` on make's command line, not in the environment,
which the Makefile's values override, with the `-march` of its
baseline instead of `-march=native`, as in
`make CFLAGS='-O2 -march=x86-64' CXXFLAGS='-O2 -march=x86-64' install`.
The assembly is then used only if that baseline has the three
extensions, and the C everywhere else. The flags that the build
itself needs are added to those given.

The header defines the type `da`, whose representation `r` is public,
and the macro `DA_R(m, e)`, the representation of `m` × 10^`e` as a
constant expression so that it can initialise static objects in C11,
as in `static const da pi = {DA_R(31415927, -7)};`. Compilation fails
unless `m` and `e` have integer types, |`m`| is at most `DA_DECADE_HI`
and `m` × 10^`e` is zero or normal. The header defines no compound
literal of type `da`: one written in a function lives only until the
end of the enclosing block, so that its address taken in a branch of
an `if` is invalid after it.

The header can also be included from C++, from C++11 on: the functions
have C linkage and the macro `DA_R` gives the same constants. See
CPP.md for a description of the library's C++ interfaces.

For programs written for C's `<math.h>`, functions with its
interfaces, and its names after `da_`, such as `da_nextafter(x, y)`
where the library has `da_succ` and `da_pred`, are declared in
`compatibility.h` and implemented in `compatibility.c`, which only
programs that need them need to link.

## The inexact flag

`da_inexact` is IEEE 754's inexact flag as a sticky thread-local
variable: the library raises it when a result differs from the exact
one, the infinities of overflow and the zeros of underflow included, and
never clears it. The exits of the accumulator also raise it when it has
dropped nonzero digits that later terms cancelled exactly: the
accumulator cannot tell, and stays marked inexact. `da_mul_q64_prepared`
raises it for every finite nonzero x, exact products included. A flag
left down still proves the result exact. A program that cares clears it
before a computation and reads it after; one that does not can ignore
it. A division by zero or an invalid operation leaves it alone, their
infinity or NaN being the defined result, not a rounded one.

Raising the flag is a compile-time option of the library, as two
macros, of which either, both or none can be defined, the same for all
its files. With `DA_INEXACT`, every function that rounds raises it, but
for `da_snprintf` and `da_asprintf`, and so do `da_acc_add`,
`da_acc_add_da` and `da_acc_times5` when the exponent of the
accumulator overflows. With `DA_INEXACT_PRINTF`, `da_snprintf` and
`da_asprintf` raise it when the precision drops nonzero digits. The
functions whose macro is not defined never touch the flag. The
variable and its declaration exist in every build, so that a program
compiles against the same header whatever the choice. The Makefile
builds the library with none of the macros, `libdec-alpha.a`, and with
both, `libdec-alpha-inexact.a`, and a program links one or the other.
`DA_INEXACT` costs a store per rounded result, one to three
nanoseconds per operation on a current processor.[^tls]

[^tls]: The store is a single instruction when the library is linked
        into the executable. Compiled with `-fPIC` for a shared
        library, the default model of thread-local storage reaches the
        variable through a call to `__tls_get_addr` instead, and
        `-ftls-model=initial-exec` brings the cost back to a load from
        the GOT and the store. That `da_inexact` is the library's only
        thread-local variable makes this model all the more fitting:
        its four bytes take next to nothing of the static TLS space
        that a library loaded by `dlopen` draws on with this model.

## Deliberate gaps

### Conversion to or from binary floating-point

For conversion to binary floating-point, if you need it, use:

```
double double_of_da(da x) {
  char buf[DA_STRING_SIZE];
  da_to_string(buf, x);
  return strtod(buf, 0);
}
```

This works in the default C locale, and if the locale is not C in your
program, it means you already know how to make `strtod` work in the C
locale for this conversion.

`da_to_string` is exact and uses only straightforward arithmetic. Its
cost will probably not stand out compared to the inherent difficulty
of finding the nearest double to a number of the form n × 10^e for e
not close to 0, whatever the method used.

Conversion from binary floating-point raises many questions that you
had better answer explicitly by choosing the exact formatter you pass
to `snprintf` to print your floating-point value into a buffer, which
can then be converted, losslessly or not depending on choices you'll
have made, to `da`. Starting from `0.1f`, do you want the `da` 0.1 or
0.10000000149011612? Both are correct results depending on what you
intended.

If you print your doubles with `%.16e`, the classic round-trip
formatter, be aware that those whose 17 digits form an integer above
40031996687737742, or that are below 4.003199668773775E-127, will be
rounded again upon conversion to `da`, and that some of those will not
round-trip back to the same double. Printing with any of `%.17e` to
`%.33e` before parsing as a `da` also rounds twice
(see https://en.wikipedia.org/wiki/Rounding#Double_rounding ).
A single print guarantees the nearest `da` to every double only from
`%.34e`; an algorithm is provided in `conversion_from_double.md`
that obtains it from fewer digits. To illustrate, the doubles
`0x1.ed11480eb4de0p265` and `0x1.d3000353f2295p-298`, which you also
get when you write `double d5 = 1.1418663325382416e+80;` and
`double d4 = 3.5821045274648232e-90;`, are exactly:

d5: 1.141866332538241650000000000000000156…E+80

d4: 3.582104527464823149999999999999999125…E-90

Printed with between 18 and 33 significant digits, both end in 5
followed only by zeros: the print rounds the 4 and nines of `d4` up to
5 and zeros, and rounds d5 down by truncating it. The function
`strtoda` then (correctly for the information provided to it) rounds
the ties to the even 1.1418663325382416E+80 and
3.5821045274648232E-90, whereas the nearest `da` would have been
1.1418663325382417E+80 and 3.5821045274648231E-90.

Printing with 34 significant digits (`%.33e`) is enough to show that
`d4` is below the midpoint 3.58210452746482315E-90: the print ends in
4 followed by nines, so `strtoda` gives the correct
`3.5821045274648231E-90`. The double `d5`, however, still prints as
1.14186633253824165 followed by zeros (with exponent E+80), which
looks like exactly a DEC α midpoint, so `strtoda` breaks the apparent
tie towards the even `1.1418663325382416E+80`. This is wrong, because
`d5` is slightly above that midpoint and the nearest DEC α is
`1.1418663325382417E+80`.

It is only with 35 significant digits (`%.34e`) that d5 and nine
other `double` numbers can be seen to round the way they should round
instead of being apparent ties that need to go to the even choice. No
double needs more than this number of digits printed when being
converted to DEC α. Two still look like ties with 35 digits, but are
rounded correctly, the even choice being the nearest:
`0x1.59a2783ce70abp-329`, 1.2345501366327440499999999999999999592…E-99,
and `0x1.3de005bd620dfp+216`,
1.3076622631878653500000000000000000037…E+65. Note that the search
for these numbers took advantage of the restricted range of DEC α. For
a decimal format that captures the full range of `double`, there are a
few more candidates below 5E-143 or above 4.0032E+128. On why such
bounds exist, see this fascinating answer by Mark Dickinson to a more
general question of mine on Stack Overflow, about runs of 0 or 9
anywhere in the decimal expansion of a double:
https://stackoverflow.com/a/20302431/139746

The library also provides fast functions for converting to and from
`long double`, particularly but not necessarily in the hope that `long
double` is mapped to `binary80`. These functions are part of the
compatibility layer that sacrifices niceness in favour of exhaustivity.
The properties other functions have, of being correctly rounded or
nearly correctly rounded, and of neither depending on nor disturbing
FPU state, do not apply to them. These conversion functions will
behave differently depending on what representation `long double` is
mapped to on the host and on how the function `powl` behaves on the
host. They are discussed in the file `conversion_from_double.md`.

### Conversion to or from another decimal floating-point format

If you are already using, say, DEC64 or an IEEE 754 decimal format,
why not use it throughout? For instance, neither DEC α's values nor
decimal64's are a subset of the other's, so a conversion between them
rounds in both directions: to decimal64, when the source number has 17
significant digits, and to DEC α, when the result underflows to a
subnormal or zero. The finite decimal64 numbers larger than
4.003199668773774E128 in magnitude also overflow when converted to
DEC α. The format decimal32 converts exactly to DEC α, and DEC α
exactly to decimal128.

Keeping all that in mind, for conversion away from DEC α, the
inexpensive function `int64_and_exp_of_da` gives you an integer and a
decimal exponent representing exactly the finite number you started
with, which some function on the other end may be able to take in.
Infinities and NaNs come out with an exponent of 113, which the macro
`DA_INT64_AND_EXP_EXCEPTIONAL` tests. For conversion to DEC α, the
function `da_of_int64_and_exp` is inexpensive and takes in something
that the other end may be able to produce inexpensively. Only use it
if the significand of the source number fits in an `int64_t`. An
infinity can be passed as any value that overflows, but a NaN needs
its own case. If you care about −0 being converted to −0, you need to
handle that explicitly, as the sign of zero is lost in the transit
through the integer-and-exponent form. If the `int64_t`-and-exponent
form does not work for you, converting to ASCII and from ASCII is the
suboptimal but easy route. To avoid double rounding, it is recommended
to convert the starting number exactly to ASCII, regardless of whether
the destination format will be able to capture all the digits. You
could try to print only the digits the destination format can keep,
rounded correctly, but between subnormals and DEC α's decades being
misaligned with most other formats, converting losslessly from the
source format to ASCII is the safe way.

### Hyperbolic functions

The library has no native hyperbolic functions. The file
`hyperbolic.c`, with its interface `hyperbolic.h`, composes sinh,
cosh, tanh, asinh, acosh and atanh from the library's functions, in a
few lines each. It also serves as a tutorial for the library, whose
comments explain the choice of each formula, and code that can be
compiled with the library and used as it is.

Composed from several rounded operations, these functions are within
1.6 to 6.0 units in the last place, the largest errors found, which
`MATH.md` records, where the library's own are within about half a
unit.

### Other rounding modes

The operations round to nearest, ties to even, and nothing else. This
is the one known and deliberate gap that could be revisited if there
were signs that this library has users and that it could be even more
useful to them. Note that `da_quantize` and `int64_of_da` take a
rounding mode, and that the format is wide enough for this to go a
long way: if you have an amount in euros, such as 5.11 or 1512365.00,
you can already compute how many French francs it represents by
multiplying it by 6.55957, losslessly as the inexact flag tells you,
and round once to the centime using the official rounding mode for
that conversion, which is ties away from zero, `DA_TIES_TO_AWAY`
(Council Regulation (EC) No 1103/97, article 5). This gives 33.52 and
9920464.08 francs, and the product remains exact for amounts with
cents up to 610 million euros, or amounts in whole euros up to
61 billion.

### Remainder with integer quotient

There is no truncated division, the one that returns the full integer
quotient together with a remainder of the sign of `x`, as C's `fmod`
paired with `trunc(x / y)`. C's `remquo` is not that function, and is
not missing: its remainder is the one `da_remainder` returns, and of
the quotient it gives only the sign and the low three bits or more,
which serves the reduction of arguments in trigonometry and nothing
else.

The two halves are not equally missing. `fmod` is `da_remainder`
followed by one exact correction when the result and `x` differ in
sign, and is provided in `compatibility.c`. By contrast, the
quotient does not follow from anything: `da_div` followed by
`da_quantize` with `DA_TOWARD_ZERO` rounds twice, so that a quotient
just below an integer can come out as that integer.

The reason to want it would be money, splitting an amount into n
parts, and that is better done in integers:
`int64_of_da(x, -2, mode)` gives the cents, C's `/` and `%` split
them, and `da_of_int64_and_exp(q, -2)` brings each part back. The gap
is only felt when the quotient does not fit in an `int64_t` or when
the divisor is not an integer.

## Use of AI

LLMs were involved in finishing the library (commits from 2026 and
later). If you are looking for code untainted by LLM use, you have to
go back to the 2019 commits. The format design was already there but
be warned that the implementation sucked then.
