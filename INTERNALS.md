## Testing

The command `make check` builds and runs four test programs, and the
self-test of a fifth program:

  - `test-fixed.c` checks hand-written tricky cases with expected
    results: syntax and rounding of `strtoda` on long numerals, signs
    of zero, special values, ties inside a decade and at the decade
    gap, overflow threshold, subnormals, NaN propagation, orderings,
    inexact flag on cases of every kind, the limit of the medium
    range of the sine, the cosine and the tangent in radians, the
    zeros, limits, subnormal results and flags of the inverse
    functions in radians, and output of `da_snprintf` and
    `da_to_string`. It needs nothing
    beyond the library, `hyperbolic.c` and `compatibility.c`.

  - `test-random.c` checks the library against an oracle built on GMP
    rationals. It requires GMP. The command `./test-random seed count`
    chooses the random seed and the number of iterations per section.
    The seed defaults to the time in seconds since 1970, and the first
    line of output reports it, so that a failing run can be repeated.

    The oracle is a single function that rounds a rational to the
    nearest DEC α value, or to the nearest value of its square root,
    using nothing but the definition of the representation: a binary
    search over the monotone encoding finds the two neighbours of the
    exact result, and a comparison with their midpoint decides, ties
    going to the even representation. Decoding the representation of
    +inf as `DECADE_LO` × 10^113 makes the overflow rule fall out of
    the same comparison.

    The random tests exercise each operation both on uniformly random
    operands and on biased ones: exact midpoints for multiplication
    and division, half-unit addends and exponent gaps around the
    cutoff for addition, the decade boundary in all operations,
    arguments whose square root is near a midpoint, subnormal operands
    and results, the overflow region, and every special value. The
    test prints how many exact ties each section met. `da_succ` and
    `da_pred` are checked for adjacency by rounding the midpoint of
    the two values nudged slightly either way.

  - `test-math-random.c` measures the error of the functions of
    `direct_deg.c`, `direct_rad.c`, `inv_trig.c`, `log.c` and
    `hyperbolic.c` against MPFR at 256 bits. It requires MPFR and GMP,
    and takes the arguments of `test-random`. It prints for each
    function the largest error it met and the argument that produced
    it. Errors must stay within the bound that `dec-alpha.h` or
    `hyperbolic.h` documents for the function, and signs, zeros,
    infinities and NaNs must be those of the exact result.

    Its last sections are for the two conversions of
    `compatibility.c`, `da_erf` and `da_tgamma`, which compute in
    `long double` with `powl`, `erfl`, `tgammal` and `sinl`. For
    this test, `compatibility.c` is compiled with `DA_TEST_MATH`
    and calls `pow_mpfr`, `erf_mpfr`, `tgamma_mpfr` and `sin_mpfr`
    instead, which the test defines, correctly rounded by MPFR, so
    that the results depend on the width of the significand of
    `long double` alone, and checks the bounds that
    `compatibility.h` gives under that assumption. Both files
    compiled with `DA_BINARY_FP_DOUBLE` make
    `test-math-random-double`, which runs these sections alone with
    `double` for `long double`, the type `binary_fp` of
    `compatibility.h`: 53 bits on a machine where `long double`
    has more. With the
    functions of an actual `<math.h>`, the results change from one
    C library to the next, and are not tested. The largest errors
    found under that assumption are in the test, not in `MATH.md`,
    with their arguments, which each of these sections checks first.

    `da_sind`, `da_cosd`, `da_tand` and `da_sincosd` share one
    section, its angles and one call of `mpfr_sin_cos` per angle: the
    pair must be the sine and the cosine, with the flag of either. The
    arguments are uniform or drawn around the hard cases: multiples of
    15 degrees, where the exact results are, neighbours of multiples of
    45 degrees, small angles, zeros, subnormals and the tops of the
    decades below 0.07, any value, the values next to multiples of π/2
    at every magnitude and the closest approaches of section "The
    reduction of radians" of `MATH.md`, with their neighbours, for
    `da_sin`, `da_cos` and `da_tan`, on which `da_sin_medrange`,
    `da_cos_medrange` and `da_tan_medrange` must return their results
    bit for bit, with their flag, below 400.32, and NaN without the
    flag from there on, integers and the thresholds of overflow and
    underflow for `da_exp10`, the same thresholds and x next to
    ±5e-17, where the result starts to round to 1, for `da_exp`,
    integers, x next to 0 and to ±1/32, where the kernel of ten to the
    x takes over, and to -17 for `da_exp10m1`, x next to 0, to
    ±4.0032e-18, up to which the result is x, to ±1/16, where the same
    kernel takes over, to -37.5345, where the result starts to round
    to -1, and to -39 for `da_expm1`, powers of ten and neighbours of 1
    for `da_log10`, the x of `da_log10p1` whose 1 + x is a power of
    ten, or next to 1 or to 0, down to the subnormals, or at the ends
    of the zone around 1, results at the top of a decade for
    `da_degrees_of_radians`, `da_radians_of_degrees` and
    `da_ln_of_log10`, and subnormal ones for the second, neighbours of
    ±1, ±0.5 and 1/√2 for `da_asind` and `da_acosd`, and of the x
    where the table of the arctangent takes over, the same for
    `da_asin` and `da_acos`, and for `da_atan` any value, zeros,
    subnormals, x from 1e-4 to 1e4, and neighbours of 9/128 and its
    inverse, of 1 and of the tangents of 0.040032 and 0.40032, where
    the decade of the result changes. `da_compound` has a
    section of its own, whose arguments are pairs: rates with six
    decimals over up to 1200 periods, short decimals with small n,
    where most exact results are, an n that brings n log10(1 + x) next
    to the thresholds of overflow and underflow, and x next to 0 with
    any n. Its oracle computes the power as a rational for |n| up to
    64, which tells whether the result is exact; for a larger |n|, the
    result is exact only when 1 + x is a power of ten. `da_powr` has
    one too: pairs of any kind, any positive x with y within 10 of 0,
    a y that brings y log10 x next to the thresholds of overflow and
    underflow, to ±16, to where the result leaves 1, or anywhere
    between, for any x and for x next to 1, powers of short decimals
    with multiples of the inverse of their exponent, where most exact
    results are, y next to 4003.2, and zeros, infinities, 1 and NaN.
    Its oracle takes the zeros, the infinities and NaN from MPFR's y
    log10 x and its power of ten, and tells an exact result from the
    root of x that the denominator of y asks for, which must be
    rational, and its power as for `da_compound`.

    `da_rootn` shares the section of `da_compound`, with arguments of
    its own: any x with |n| up to 12, n = -1, where the error of the
    logarithm weighs the most, x next to 1 with any n, subnormal x,
    the powers of short decimals, |n| up to 9, and the x whose root is
    just below the top of a decade, for n from -3 to 3. Its oracle is
    MPFR's root of |n|, inverted for a negative n, and tells an exact
    result by the roots of the numerator and the denominator of x.
    `da_rootnm1` shares it too: rates with six decimals over up to
    1200 periods, x next to 0 with any n, down to the subnormals, a
    large x with a small n, x next to -1, the x whose result is next
    to the top of a decade, or to 10^(1/32) - 1 or 10^(-1/32) - 1,
    where the kernel of ten to the x takes over, and the powers of
    short decimals and of integers, less 1, where most exact results
    are. Its oracle is MPFR's expm1 of log1p(x) / n, and tells an
    exact result by the roots of the numerator and the denominator of
    1 + x. `da_atan2d` and `da_atan2` have a section each too, on the
    same pairs: pairs of any kind, with exponents a few decades
    apart, with ratios next to 1 and to the tangents where the table,
    its index and the decade of the result in degrees change, with
    exponents far apart, a subnormal operand, a zero or an infinity,
    or on a circle, at a uniform angle.

    The error is in units in the last place of the exact result,
    which are of three kinds: 10^e inside a decade, 8 × 10^e in the
    gap between the top of the decade and the bottom of the next, and
    10^(e+1) from there. The exact and the computed result may lie in
    intervals of different units, a question every floating-point
    format has at its powers of the radix and this one twice per
    decade. The test settles it with the representation: consecutive
    values have consecutive representations, so the exact result has
    a position between two of them, the fraction of the way from one
    value to the next, and the error is the distance from that
    position to the representation computed. Next to the exact
    result this is the usual definition, the difference divided by
    the distance between the two values around the exact result.
    Farther, each interval crossed counts for one whatever its width,
    so that an error below 0.5 always means a correctly rounded
    result, which the usual definition does not guarantee when the
    computed result falls into the finer interval below the exact
    one.

  - `test-asm.c` checks `x86-64.S` against the C it replaces. That C
    stays in the build with the inexact flag, which the Makefile
    compiles again into `ref-*.o` with `-include ref.h`, a generated
    header whose macros prefix every global name of the library by
    `ref_`: both versions link into one program, and the C calls only
    the C. Every function of `x86-64.S`, those that only `internal.h`
    declares included, and every function of `direct_deg.c`,
    `inv_trig.c` and `log.c`, which call it, must return the result
    of the C bit for bit, NaN payloads and signs of zero included,
    `strtoda` the same end pointer and `da_to_string` the same bytes.
    The flag is not compared: the assembly never touches it. With no
    arithmetic of its own, the test runs 200000 iterations per section
    by default in about a second. Its operands are those of
    `test-random` where they need no oracle, plus raw representations,
    squares and near squares for `da_sqrt`, and for `strtoda` spaces,
    NaN payloads and replaced characters at the edges of the classes
    of characters it tells apart.

  - `suggest_mul.c`, which suggests the functions that multiply by a
    constant and computes the arguments of `da_mul_prepared`, checks
    itself when run as `./suggest_mul test seed count`. It requires
    GMP. The products by constants of all kinds are compared with the
    exact product, rounded: by the constant applied for
    `da_mul_prepared`, and by the constant itself for the other
    function suggested, and for `da_mul_prepared` too when the program
    announces its results as correctly rounded. For the constants it
    announces as having ties, one is exhibited.

The random tests share `test-random.h`: the decoding of a
representation into GMP integers and rationals, the random generator
with the operands it builds without the oracle, the handling of the
command line and the stop at the first failure, which shows the
arguments, the results and the seed that repeats the run.

Each test program but `test-asm` is linked with both builds of the
library, and checks the inexact flag against the build: in the build
with the option, raised exactly when the exact result is not
representable, or when a printed value does not read back as the
value printed, and in the other, never touched.

## Why are there four rounding functions?

The functions are `da_round`, `da_round_wide`, `da_round_narrow`,
and `da_round_any_exp`.

`da_round` is a common tail for the other three. It takes a 128-bit
numerator, a divisor, and a biased exponent. The quotient must already
sit in a decade, or below the first decade when the exponent is zero.
It does one 128/64 division, decides on the remainder with ties
to even, handles the seven holes at the top of the decade by choosing
between the top value and the next decade's bottom one, and lets
`da_wrap` turn an exponent past the limit into infinity. It does no
power-of-ten scaling. The three other functions, plus
`da_of_uint64_and_biased_exp`, end by calling it, except where they
settle the result on their own as exact or as zero. Square root and
quantisation do not use it: their rounding has no division to share,
and each decides inline.

All of them, `da_wrap` included, also take the sign of the result,
which they put on every value they return, zero and infinity
included. An operation can then end with a jump to one of them
rather than with a call followed by its own `or` of the sign.

`da_mul_prepared`, the product by a constant, does not divide at
all: its arguments, which `suggest_mul.c` computes, include a
threshold on the significand of x that tells the decade of the
product in advance, and the constant is scaled so that a shift takes
the place of the division. It goes to `da_wrap`, and to
`da_round_wide` when the result may be subnormal.

Each front-end for `da_round` matches what its callers already know
about where the exact result lies, so that each operation only pays
for the scaling it needs.

  - `da_round_narrow` serves addition and subtraction. The caller knows
    the exact result is in decade j or j+1: a sum of two aligned
    significands can overflow its decade by at most one, and a
    difference without cancellation can drop by at most one. One
    comparison settles which, the divisor is a table entry, and the
    exponent is the smaller operand's, which is never negative, so no
    subnormal or underflow logic is needed. This is the cheapest path.

  - `da_round_any_exp` serves multiplication and division. There the
    quotient (of the arguments of `da_round`) is known to be below the
    top of a decade but may be one or two decades too small for normal
    operands (and further below for subnormal ones). A short
    multiply-by-ten loop fixes that, running zero to two times in the
    normal case. The exponent it receives may already be negative, the
    operands being small, and the loop lowers it further, so this is
    also the entry that must handle a negative exponent: it folds the
    missing power of ten into the divisor so the tail still sees
    exponent zero, and returns zero below -16. It is the only front-end
    whose divisor is not a power of ten, since division passes the
    divisor's significand.

  - `da_round_wide` serves `strtoda`, `da_fma`, `da_mul_int64`,
    `da_mul_uint64`, `da_of_uint64_and_exp`, `da_of_int64_and_exp`
    and the exits of the accumulator, whose exact results can land
    anywhere over dozens of decades: a parsed 19-digit mantissa with
    an arbitrary exponent, a 128-bit product plus addend that may
    have cancelled massively, the product of a significand by an
    integer of 1 to 19 digits, or 20 for `da_mul_uint64`, which is
    all that the two products compute before it, or an integer with
    any exponent, which the two `_and_exp` conversions pass on
    unchanged, or the 128-bit significand of an accumulator, up to
    decade 22. A loop would be too long here, so it uses the decade
    lookup. It also owns cases the others never meet: a result
    already exact, finished with a single 64-bit multiply and no
    division, which matters for fma and for the product by a small
    integer, and a divisor 10^j that exceeds 64 bits, for an
    accumulator, a product by an unsigned integer above 10^19 or a
    subnormal result, up to 10^38: m is divided by 10^min(j-2, 19)
    first, a high word holding 10^19 once at most, and the quotient,
    with its low bit set when the remainder is not zero, by the
    rest, 10^2 or more, which the round to odd needs to give the
    nearest. `da_fma` passes exponents down to -34 for a sum, an
    addend being scaled up by 10^33 to meet the product of two
    subnormals, then by 10 more to make room for the sticky digit, and
    down to -142 for a product alone, the addend being zero.
    `strtoda`, which clamps its decimal exponent to ±300, passes
    exponents down to -159, and the two products and the `_and_exp`
    conversions down to about -2^29, but the underflow test turns
    everything below -38 into zero before the exponent is used.

  - `da_of_uint64_and_biased_exp`, declared in `internal.h`, is
    effectively a fourth front-end for `da_round`. It is the fast path
    of `da_of_uint64`, so it has to accept arbitrary `uint64_t`
    integers, but only the exponents of the representation: the public
    `da_of_uint64_and_exp`, which takes any, goes through
    `da_round_wide` instead. It is also used as the last step of
    subtractions with cancellation, a situation where no rounding is
    necessary but the integer can be arbitrarily small and has to be
    lifted by many powers of ten in order to create a normalised
    representation. The power of ten needed is approximated from the bit
    width of the integer, using 1233/4096 as an approximation of
    log10(2), followed by an optional last multiplication by 10 if the
    result is still too low, written so that the compiler translates it
    branchlessly, which GCC does at `-O2`. Both steps stop at biased
    exponent 0, where the result is subnormal. In the other direction,
    an integer of up to 20 digits can exceed the decade by up to three;
    three comparisons count by how many, and `da_round` divides by that
    power of ten.
