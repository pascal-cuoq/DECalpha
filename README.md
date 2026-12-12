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

The DEC α values of positive sign are represented in increasing order
from 0 (representing +0) to 0x7f8e38e38e38e38e (representing the
maximum finite value, 4.0031996687737742E128) and 0x7f8e38e38e38e38f
(representing +inf).  Within this range, the next representable value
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
`_Thread_local` needs GCC 4.9). `test-fixed`, cross-compiled with
GCC 11, passes under QEMU.

DEC α does not rely on binary floating-point instructions. A given
version computes the same results everywhere, regardless of rounding
mode or other state (its x86-64 assembly functions return results
bit-identical to the C), though results may change from one version to
the next. It can run on a RV64IM processor without floating-point, and
if you were going to embed binary floating-point emulation only for a
few computations where decimal is at least as appropriate, you can
embed DEC α in its place: it is small and featureful.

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
when splitting a representation. That cost was overestimated when
DEC α was designed: on modern processors such a division compiles to a
multiplication by a precomputed reciprocal, and the alternative
remains worth exploring.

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

## Rounding

All operations return the representable value nearest to the exact
result, with ties going to the even representation. Since `DECADE_LO` is
odd, the parity of a representation is that of its significand, and this
holds across decade boundaries as well: on the midpoint between
`DECADE_HI` × 10^k and `DECADE_LO` × 10^(k+1), which is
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
quiet and signaling, and no a priori meaning attached to the payload.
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

The library is the files `dec-alpha.c`, `da_printing.c`,
`da_direct_deg.c`, `da_direct_rad.c`, `da_inv_trig.c`, `da_trig.c`,
`da_log.c` and `da_acc.c`, with their interface in `dec-alpha.h` and
what they share among themselves in `da_internal.h`, and `demo.c` is a
program that shows it off. On x86-64 ELF targets and x86-64 macOS, the
core functions are provided as assembly code that's smaller than GCC
or Clang produce at -Oz and faster than what they produce at -O2. The
source for editing is in `x86-64.S` (for technical reasons, on macOS
from `x86-64-macOS.S`, generated from it by simple pre-processing, is
compiled).

The file `dec-alpha.c`, or the assembly file if applicable, holds the
arithmetic, the comparisons and the conversions from and to strings.
The library uses no binary floating point: `da_sqrt`, `da_acc_sqrt`,
and the arcsines and arccosines come with their own square root
implementation using integer operations only, so that no result
depends on the rounding mode of the processor, and no flag of
`<fenv.h>` is ever raised.

`da_printing.c` holds everything that writes to a stream or allocates,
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
flags. No math library is needed at link time.

The header defines the type `da`, whose representation `r` is public,
the constants `DA_DECADE_LO` and `DA_DECADE_HI`, the representations
`DA_R_MINUS_ZERO`, `DA_R_TRUE_MIN`, `DA_R_MIN`, `DA_R_MAX`,
`DA_R_INFINITY`, `DA_R_MINUS_INFINITY` and `DA_R_NAN`, the extremes
being named after those of `float.h`, and the macro `DA_R(m, e)`, the
representation of `m` × 10^`e` as a constant expression, all of type
`uint64_t` so that they initialize static objects in C11, as in
`static const da pi = {DA_R(31415927, -7)};`. Compilation fails unless
`m` and `e` have integer types, |`m`| is at most `DA_DECADE_HI` and
`m` × 10^`e` is zero or normal. The header defines no compound literal
of type `da`: one written in a function lives only until the end of
the enclosing block, so that its address taken in a branch of an `if`
is invalid after it.

The header can also be included from C++, from C++11 on: the functions
have C linkage and the macro `DA_R` gives the same constants.

`dec-alpha.hpp` adds, for C++, the operators `+`, `-`, `*`, `/`, their
compound assignments and the comparisons, IEEE 754's, on `da` itself,
the other operand being a `da` or an integer: of 64 bits at most for `*`,
which rounds once, and of 32 bits at most otherwise, converted
exactly. A defaulted `<=>` can compare a class with a `da` member
from C++20 on. The literal suffix `_da`, from C++14 on, gives the
`da` of a decimal literal as a constant expression: `1.10_da`,
`-0._da`, `1e-142_da`. A literal whose value would be rounded, or is
beyond the largest finite value, does not compile.

`<<` writes a `da` as `num_put` writes a `double`, following
`fixed`, `scientific`, `setprecision`, `setw` and the other flags of
the stream, and `>>` reads what `strtoda` reads, `inf` and `nan`
included. Where the standard library has `std::format`, a `da`
formats as a floating type does, `{:.2f}`, `{:>10}` or `{:+e}`, and
`{}` writes its exact value: `std::format("{}", 0.1_da + 0.2_da)` is
`0.3`. `to_string` writes that text too, and from C++17 on `to_chars`
writes it, or with `fixed` or `scientific` the exact value in that
style, or with a precision what `printf` writes. These need
`dec-alpha-cpp.cpp`.

Generic code works with `da` as with `double`: `std::numeric_limits`
gives its limits and `std::hash` agrees with `==`, and the functions of
`<cmath>` that DEC α has, from `sqrt` and `fma` to `isnan` and
`nextafter`, are found where generic code calls them after `using
std::sqrt` and the like. C23's `exp10`, `exp10m1`, `log10p1`, `powr`,
`rootn` and `compoundn` are there too, the last two taking an
`int32_t` n where C23 takes a `long long`: an n of another type fails
to compile. IEEE 754's minimum and maximum take C23's names
`fminimum` and `fmaximum`. `sin`, `cos`, `tan`, `asin`, `acos`,
`atan` and `atan2` take or return radians, as in `<cmath>`; the
trigonometric functions in degrees are `sind`, `cosd`, `tand`,
`asind`, `acosd` and `atan2d`, so that no code meant for radians
calls them.
`da_accumulator` is a `da_acc` with `+=`, `-=` and `add_product`, and
`da(a)` rounds it once: `da_sum(first, last)` sums with it, giving 1
for 1e20, 1 and −1e20, where `std::accumulate` gives 0. From C++17 on,
`da_exactly(f)` returns what `f()` returns, or nothing when the
inexact flag rose during the call, with the objects that raise it.
`test-cpp.cpp` tests all of these.

The demo `demo-cpp.cpp`, built by `make demo-cpp`, keeps an order book
in a `std::map` keyed by DEC α prices, where a book keyed by `double`
splits a price level: one template keeps both, `da` having the
operators and the stream output of `double`.

The header declares the functions:

* `da_of_uint64(uint64_t)` and `da_of_int64(int64_t)`, which round an
  integer to nearest, 0 giving +0;
* `da_of_uint64_and_exp(uint64_t m, int e)` and
  `da_of_int64_and_exp(int64_t m, int e)`, which round `m` × 10^`e` for
  any `e` from −30000 to 30000;
* `int64_and_exp_of_da(da x)`, the inverse function of
  `da_of_int64_and_exp`, which returns the significand `m` of the
  representation with the sign of `x`, and its exponent `e`, in a
  struct `da_int64_and_exp`: `x` is exactly `m` × 10^`e`, every finite
  `x` but −0 comes back from `da_of_int64_and_exp(m, e)`, and `m`
  keeps its trailing zeros, 1 being 10^16 × 10^−16. Infinities and
  NaNs have `e` = 113, beyond the 112 of the largest finite value,
  which the macro `DA_INT64_AND_EXP_EXCEPTIONAL(p)` tests;
* `da_ilogb(da x)`, ⌊log10 |`x`|⌋, the exponent of `x` in scientific
  notation, as IEEE 754's `logB` with an integer result. It is not
  a straight offset of the `e` above because of subnormals, and
  because decades start and end around the leading digit 4. For a
  normal `x` it is `e` + 16 when the leading digit is 1 to 3 and
  `e` + 15 when it is 5 to 9.
  Zeros give `INT_MIN`, infinities `INT_MAX` and NaN `-INT_MAX`, the
  inexact flag being raised for them;
* `strtoda(const char *, char **)`, which converts the initial portion of
  a string as `strtod` does in the C locale, whatever the current one,
  correctly rounded whatever the number of digits, minus the hexadecimal
  form and the setting of `errno`;
* `da_neg`, `da_abs` and `da_copysign(da x, da y)`, IEEE 754's
  `negate`, `abs` and `copySign`, which change only the sign bit, of
  NaNs too, defined `inline` in the header so that they cost one
  instruction where the compiler expands them;
* `da_add`, `da_sub`, `da_mul`, `da_div`, `da_sqrt` and `da_fma`,
  correctly rounded for all inputs, including special values;
* `da_muldiv(da x, da y, da z)`, `x` × `y` / `z` with a single
  rounding, where `da_div` after `da_mul` rounds twice, and gives an
  infinity, a zero or NaN when the product alone is out of range;
* `da_remainder(da x, da y)`, IEEE 754's `remainder`: `x` − n × `y`
  for the integer n nearest `x` / `y`, ties to even, so that the result
  is at most |`y`| / 2 in magnitude. It is always exact.
  A zero result has the sign of `x`;
* `da_mul_int64(da x, int64_t y, int e)`, `x` × `y` × 10^`e` with a
  single rounding: the product by an integer, or by a constant of 18 or
  19 digits, more than a `da` holds, and
  `da_mul_uint64(da x, uint64_t y, int e)`, the same for an unsigned
  `y`, of up to 20 digits;
* `da_mul_q64(da x, int e, int t, uint64_t c)`, `x` × K with a
  single rounding, for a constant K = `c` × 2^−(56+`t`) × 10^`e`
  prepared beforehand. The contract of this function is quite
  convoluted, it is intended for statically prepared constants. The
  library uses it for conversions between radians and degrees;
* `da_acc_set_da`, `da_acc_mul`, `da_acc_mul_int64` (by an integer and
  10^`e`), `da_acc_add`, `da_acc_add_da`,
  `da_acc_half`, `da_acc_times5`, `da_of_acc` and `da_acc_sqrt`, in
  `da_acc.c`, an accumulator `da_acc` for sums of products rounded
  once at the end: a 128-bit significand with a sticky bit, or an
  infinity or NaN, `{0}` being +0. Products are exact, and so are
  sums while the significand has room; `x` × `y` + `z` gives
  `da_fma`'s result, and √(`x`² + `y`²) is correctly rounded. A half
  and a product by 5 are exact too whenever the significand can hold
  them, and are taken before the rounding, where `da_half` would
  round again: (`x` × `y` + `z` × `w`) / 2 is correctly rounded;
* `da_hypot(da x, da y)`, also in `da_acc.c`, IEEE 754's `hypot`,
  correctly rounded: +inf when `x` or `y` is infinite, even beside a
  NaN, and `da_hypot3(da x, da y, da z)`, √(`x`² + `y`² + `z`²),
  likewise;
* `da_twice(da x)`, 2 times `x`, as `da_add(x, x)` gives it but faster;
* `da_half(da x)`, half of `x`, as `da_mul` by 0.5 gives it but faster;
* `da_scaleup(da x, int k)` and `da_scaledown(da x, int k)`, `x` ×
  10^`k` for `k` from 0 to 254 and from -255 to 0, as
  `da_mul_int64(x, 1, k)` gives it but faster;
* `da_quantize(da x, int e, int mode)`, `x` rounded to a multiple of
  10^`e`, which is IEEE 754's `quantize` without the restriction on the
  number of digits of the result: a value too large to have digits below
  10^`e` is returned unchanged. The rounding direction is an argument,
  one of `DA_TIES_TO_EVEN`, `DA_TIES_TO_AWAY`, `DA_TOWARD_ZERO`,
  `DA_TOWARD_POSITIVE` and `DA_TOWARD_NEGATIVE`, the five of IEEE 754,
  or `DA_AWAY_FROM_ZERO`. Ties away from zero is the rule of the euro
  conversions and of commercial rounding, as ties to even is that of
  banker's rounding;
* `int64_of_da(da x, int e, int mode)`, `x` / 10^`e` rounded to an
  integer in one of the modes of `da_quantize`, with a single rounding:
  `int64_of_da(x, -2, DA_TIES_TO_AWAY)` gives the cents of an amount.
  The result saturates to `INT64_MIN` or `INT64_MAX` beyond the range
  of `int64_t`, infinities included, as in Java and Rust, and is
  `-INT64_MAX` for NaN, the inexact flag being raised in these cases.
  No other argument gives these three values, which are consecutive as
  unsigned integers, so that `DA_INT64_EXCEPTIONAL(n)` tests for all
  of them in one comparison;
* `da_succ` and `da_pred`, the next value toward +inf and toward −inf,
  as IEEE 754's `nextUp` and `nextDown`;
* `da_sind` and `da_cosd`, in `da_direct_deg.c`, the sine and cosine of an
  angle in degrees, within 0.504 unit in the last place (ULP) of the
  exact value. The reduction of the argument is exact, so the angles
  that are exact in degrees give the expected results, `da_cosd(90)`
  being 0 and `da_sind(30)` 0.5, and a zero result has the sign that
  IEEE 754's `sinPi` and `cosPi` give it;
* `da_tand`, the tangent of an angle in degrees, within 0.519 ULP.
  `da_tand(45)` is 1, and the zeros and infinities have the signs of
  IEEE 754's `tanPi`, `da_tand(90)` being +inf and `da_tand(180)` −0;
* `da_sincosd`, the sine and the cosine of one angle, as a `da_pair`
  of the values `da_sind` and `da_cosd` return, which costs about a
  third more than one of them;
* `da_atan2d`, `da_asind` and `da_acosd`, in `da_inv_trig.c`, the
  inverse functions in degrees, IEEE 754's `atan2Pi`, `asinPi` and
  `acosPi` times 180, within 0.505, 0.507 and 0.507 ULP. Their exact
  results are the multiples of 45 and of 30, with the signed zeros
  and the limits at the infinities of `atan2Pi`;
* `da_degrees_of_radians` and `da_radians_of_degrees`, also in
  `da_direct_deg.c`, a small angle in radians converted for the functions
  above, and one in degrees for the radians their results may be
  wanted in: one `da_mul_q64` by 180/π or π/180 as Q64 fractions, both
  within 0.501 ULP;
* `da_sin`, `da_cos` and `da_tan`, in `da_direct_rad.c`,
  the sine, cosine and tangent of an angle in radians, for every
  finite argument, within 0.508, 0.508 and 0.516 ULP. The argument is
  reduced by a multiple of π/2 with 2/π to as many bits as the largest
  arguments need, and the kernel is that of `da_sind`;
* `da_sin_medrange`, `da_cos_medrange` and `da_tan_medrange`, also
  in `da_direct_rad.c`, the same below 400.32, bit for
  bit, and NaN from there on: compiled without `DA_RAD_FULLRANGE`,
  which the Makefile defines, the file has only these three, and
  1512 bytes less of the table of the reduction;
* `da_atan2`, `da_atan`, `da_asin` and `da_acos`, in
  `da_inv_trig.c`, the inverse functions in radians, within 0.505,
  0.505, 0.507 and 0.507 ULP, on the kernel of `da_atan2d`, whose
  result is multiplied by π/180 before its one rounding. Their only
  exact results are zeros, and `da_atan(x)` is `da_atan2(x, 1)`;
* `da_exp10` and `da_log10`, in `da_log.c`, ten to the power x and the
  logarithm in base ten, both within 0.501 ULP. The base makes the
  reduction of the argument exact, as degrees do for the angles:
  `da_exp10` of an integer is the power of ten, `da_log10` of a power
  of ten is the integer, and they are otherwise inexact;
* `da_exp`, also in `da_log.c`, e to the power x, IEEE 754's `exp`,
  within 0.501 ULP. It is exact for 0 only, e^x being irrational
  elsewhere;
* `da_exp10m1`, also in `da_log.c`, 10^x − 1, IEEE 754's `exp10m1`
  and the inverse of `da_log10p1`, within 0.503 ULP: no intermediate
  rounding, so that `da_exp10m1(1e-20)` is 2.3025850929940457E-20,
  and the integers from −16 to 16 give exact results, `da_exp10m1(2)`
  being 99;
* `da_expm1`, also in `da_log.c`, e^x − 1, IEEE 754's `expm1`, within
  0.502 ULP: no intermediate rounding, so that `da_expm1(1e-10)` is
  1.00000000005E-10;
* `da_log10p1`, also in `da_log.c`, log10(1 + x), IEEE 754's
  `log10p1`, within 0.501 ULP: no intermediate rounding, so that
  `da_log10p1(1e-20)` is 4.342944819032518E-21;
* `da_log` and `da_log1p`, also in `da_log.c`, ln x and ln(1 + x),
  IEEE 754's `log` and `logp1`, within 0.501 ULP: the logarithm in
  base ten, multiplied by ln 10 before it is rounded, and no
  intermediate rounding of 1 + x, so that `da_log1p(1e-10)` is
  9.9999999995E-11;
* `da_ln_of_log10`, also in `da_log.c`, a logarithm in base ten
  converted to the natural one: one `da_mul_int64` by the constant
  ln 10 represented with 19 digits, giving a result within 0.501 ULP.
  Applied to `da_log10` and `da_log10p1`, it gives ln x and ln(1 + x)
  within 1.66 ULPs, the two roundings that `da_log` and `da_log1p`
  avoid;
* `da_compound(x, n)`, also in `da_log.c`, (1 + `x`)^`n` for an
  `int32_t` `n`, IEEE 754's `compound`: what a unit grows to in `n`
  periods at the rate `x`, from which annuities and loan payments
  follow, within 0.509 ULP. The results that are DEC α values are
  exact, `da_compound(0.05, 3)` being 1.157625 and
  `da_compound(0.25, -1)` 0.8, and `da_compound(NaN, 0)` is 1, as in
  IEEE 754;
* `da_powr(x, y)`, also in `da_log.c`, `x`^`y` for `x` ≥ 0,
  IEEE 754's `powr`, within 0.505 ULP. The results that are
  representable in DEC α are exact, `da_powr(6.25, 1.5)` being 15.625;
* `da_rootn(x, n)`, also in `da_log.c`, the `n`-th root of `x` for an
  `int32_t` `n`, IEEE 754's `rootn`, within 0.501 ULP, negative `x`
  included when `n` is odd. The results that are representable in
  DEC α are exact, `da_rootn(-0.001, 3)` being −0.1;
* `da_rootnm1(x, n)`, also in `da_log.c`, (1 + `x`)^(1/`n`) − 1, the
  rate at which a unit grows to 1 + `x` in `n` periods, within 0.503
  ULP: no intermediate rounding, so that `da_rootnm1(0.05, 12)` is
  0.004074123783648302. The results that are representable in DEC α
  are exact, `da_rootnm1(0.1025, 2)` being 0.05;
* `da_compare`, returning −1, 0, 1 or `DA_UNORDERED` (which is 2, so
  that comparing the result to 0 with `<`, `<=`, `==` or `!=` gives the
  IEEE 754 quiet predicate of that name, and `>` and `>=` are obtained by
  swapping the arguments), and `da_total_order`, the −1, 0 or 1 of the
  total order above, for sorting;
* `da_min` and `da_max`, IEEE 754's `minimum` and `maximum`, for which
  −0 is less than +0 and which return their first NaN operand, as the
  arithmetic operations do;
* `da_to_string(char buf[DA_STRING_SIZE], da x)`, which writes the exact
  value to `buf` in the style of C's `%g` with 17 significant digits:
  positional notation such as `0.1` or `1000` when the leading digit has
  a decimal exponent between −4 and 16, and `d.dddE+dd` otherwise. The
  output is at most 24 characters, a sign, 17 digits, a point and a
  three-digit exponent with its sign, so a buffer of `DA_STRING_SIZE`
  bytes always suffices, and the length is returned. This string is
  canonical: it is read back exactly by `strtoda`;
* `da_print`, in `da_printing.c`, which writes `da_to_string` to the
  standard output and returns what `fputs` returns, nonnegative on
  success and `EOF` on a write error;
* `da_snprintf(char *buf, size_t size, const char *fmt, da x)` and
  `da_asprintf(char **strp, const char *fmt, da x)`, also in
  `da_printing.c`, which format `x` as `snprintf` and `asprintf` would
  with a single conversion. `fmt` is what stands between the `%` and the
  conversion letter of a `printf` conversion specification, with the
  letter included: `".2f"`, `"+12.5e"`, `"#G"`. The flags `-`, `+`,
  space, `#` and `0`, the width and the precision have their usual
  meanings, and the letter is one of `f`, `e`, `g` and their uppercase
  forms; `*` is not accepted. Because the value is an exact decimal, the
  output is what `printf` prints for a `double` of the same value when
  such a `double` exists, and the only rounding is to the requested
  precision, with ties to even: `".0f"` prints `2.5` as `2`. The return
  value is the length of the complete output, or −1 when `fmt` is not
  such a specification.

## The inexact flag

`da_inexact` is IEEE 754's inexact flag as a sticky thread-local
variable: the library raises it when a result differs from the exact
one, the infinities of overflow and the zeros of underflow included,
and never clears it. The exits of the accumulator also raise it when
it has dropped nonzero digits that later terms cancelled exactly: the
accumulator cannot tell, and stays marked inexact. A flag left down
still proves the result exact. A program that cares clears it before a
computation and reads it after; one that does not can ignore it. A
division by zero or an invalid operation leaves it alone, their
infinity or NaN being the defined result, not a rounded one.

Raising the flag is a compile-time option, taken file by file:
`dec-alpha.c` compiled with `DA_INEXACT` defined raises it in the
operations and in the conversions from integers and strings,
`da_acc.c` compiled with the same macro in `da_of_acc`, `da_acc_sqrt`,
`da_hypot` and `da_hypot3`, and in `da_acc_add`, `da_acc_add_da` and
`da_acc_times5` when the exponent of the accumulator overflows,
`da_direct_deg.c`, `da_direct_rad.c`, `da_inv_trig.c` and `da_log.c`
compiled with the same macro raise it in their functions, and
`da_printing.c` compiled with `DA_INEXACT_PRINTF` defined raises it in
`da_snprintf` and `da_asprintf` when the precision drops nonzero
digits. A file compiled without its macro never touches the flag. The
variable and its declaration exist in every build, so that a program
compiles against the same header whatever the choice, which is made
when linking: the Makefile builds `dec-alpha-inexact.o`,
`da_direct_deg-inexact.o`, `da_direct_rad-inexact.o`,
`da_inv_trig-inexact.o`, `da_log-inexact.o`, `da_acc-inexact.o` and
`da_printing-inexact.o` beside the plain objects. The option costs a
store per rounded result, one to three nanoseconds per operation on a
current processor.[^tls]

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
`%.34e`; the algorithm provided in `conversion_from_double.md`
obtains it from fewer digits. To illustrate, the doubles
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
1.1418663325382417E+80 and 3.5821045274648231E-90

Printing with 34 significant digits (`%.33e`) is enough to show that
`d4` is below the midpoint 3.58210452746482315E-90: the print ends in
4 followed by nines, so `strtoda` gives the correct
`3.5821045274648231E-90`. The double `d5`, however, still prints as
1.14186633253824165 followed by zeros (with exponent E+80), which
looks like exactly a DEC α midpoint, so `strtoda` breaks the apparent
tie toward the even `1.1418663325382416E+80`. This is wrong, because
`d5` is slightly above that midpoint and the nearest DEC α is
`1.1418663325382417E+80`.

It is only with 35 significant digits (`%.34e`) that d5 and nine
other `double` numbers can be seen to round the way they should round
instead of being apparent ties that need to go to the even choice. No
double need more than this number of digits printed when being
converted to DEC α. Note that the search for them took advantage of
the restricted range of DEC α. For a decimal format that captures the
full range of `double`, there are a few more candidates below 5E-143
or above 4.0032E+128. On why such bounds exists, see this fascinating
answer by Mark Dickinson to a more general question of mine on Stack
Overflow, about runs of 0 or 9 anywhere in the decimal expansion of a
double: https://stackoverflow.com/a/20302431/139746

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

The two halves are not equally missing. The "remainder of the sign of
`x`" follows from `da_remainder`, by adding `y` with the sign of `x`
back when the result has the sign opposite to that of `x`, and that
addition is exact:

```
da da_fmod(da x, da y) {
  da r = da_remainder(x, y);
  if ((r.r ^ x.r) >> 63)
    r = da_add(r, da_copysign(y, x));
  return r;
}
```

The quotient does not follow from anything: `da_div` followed by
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
