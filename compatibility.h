#ifndef DA_COMPATIBILITY_H
#define DA_COMPATIBILITY_H

/* Functions of C's <math.h> that dec-alpha.h has no counterpart of,
   built in compatibility.c from those it has, for a program written
   for double that takes DEC α as its number type, and for the
   functions of the same names in dec-alpha.hpp. Their zeros,
   infinities and NaNs are those of C's Annex F, a NaN argument being
   returned unchanged where C returns a NaN for it, the first of two.
   The inexact flag, in the build of the library that raises it, is
   raised when the result differs from the exact one, but by the
   last four, which go through long double and say why. */

#include "dec-alpha.h"

#ifdef __cplusplus
extern "C" {
#endif

/* x × 2^n, C's ldexp, rounded once: 2 being no power of ten, the
   result is the da nearest the exact product, infinite or zero when
   out of range. The time grows as the square of |n|: 2^n takes no
   division up to n = 72, 33 at 450 and 127 from 900 on, where every
   x overflows, and 2^-n 3 multiplications up to n = 100, 36 at 450
   and 120 from 900 on, where every x underflows, or up to 16 more for
   a subnormal x. DEC α's own scalings are da_twice, da_half,
   da_scaleup and da_scaledown. */
da da_ldexp(da x, int n);

/* The next da after x towards y, C's nextafter: da_succ(x) or
   da_pred(x), or y when x equals y, so that a zero gets the sign of
   y. */
da da_nextafter(da x, da y);

/* x - n × y for the integer n of x / y truncated, C's fmod: exact, of
   the sign of x when zero, and less than |y| in magnitude. A finite x
   is returned unchanged when y is infinite, NaN when x is infinite or
   y is zero. The time is that of da_remainder. */
da da_fmod(da x, da y);

/* x^y, C's pow: da_powr(|x|, y), negated for a negative x and an odd
   integer y, and NaN for a negative finite nonzero x and a y that is
   no integer. pow(x, ±0), pow(1, y) and pow(-1, ±inf) are 1, NaN or
   not; for a negative x, -0 and -inf included, the time is that of
   da_powr and da_remainder(y, 2). */
da da_pow(da x, da y);

/* binary_fp, the binary floating type of the conversions below,
   which da_erf and da_tgamma go through: long double, or double
   with DA_BINARY_FP_DOUBLE, for a significand of 53 bits where a
   long double has more, as test-math-random-double tests. What
   follows says long double for either. */
#ifdef DA_BINARY_FP_DOUBLE
typedef double binary_fp;
#else
typedef long double binary_fp;
#endif

/* Conversions between da and long double, which da_erf and da_tgamma
   go through. C says neither how many bits the significand of a
   long double has nor how far powl, erfl, tgammal and sinl may be
   from the exact results: what these two conversions, da_erf and
   da_tgamma return changes with the C library and the processor,
   and nothing bounds their errors. The bounds given here hold for
   a significand of p bits and for these four functions of <math.h>
   correctly rounded, which test-math-random.c has MPFR provide in
   their place. One rounding to p bits is then at most 2^-p of its
   result, and r = 4.0032e16 × 2^-p ULP of a da: 0.0022 for the 64
   bits of x86, 4.5 for the 53 of a long double that is a double. A
   function of <math.h> within k ULPs of a long double costs 2 k r
   where it is counted for r.
   A da is m × 10^e with m an int64_t. long_double_of_da_approx
   multiplies m by 10^e from powl, or divides it by 10^-e: where a
   long double holds m and 10^|e|, as one of 64 bits does for
   |e| <= 27, a da from about 4e-12 to 4e43 in magnitude, that is
   one rounding, and the result is the long double nearest x. Each
   of the two that it does not hold is rounded, and allows the
   result one long double further from that one.
   da_of_long_double_approx writes x as m × 10^e with m an integer
   of 18 or 19 digits, from powl and a product, and
   da_of_int64_and_exp rounds that: m is within 0.05 ULP of the
   product, and the result within 0.5 of m, so that the error is at
   most 0.55 ULP + 2 r, 0.555 ULP for 64 bits and 9.5 for 53. From
   64 bits on, a long double from long_double_of_da_approx goes
   back to the da it came from.
   Zeros keep their signs, infinities and NaNs go to theirs, a NaN
   with the default payload, and the results overflow to infinities
   and underflow to zeros as da_of_int64_and_exp does.
   The inexact flag tells nothing of these two, nor of da_erf and
   da_tgamma, which end in the second: it rises when
   da_of_int64_and_exp rounds m, itself rounded, and stays down for
   one inexact result in 10 where m has a digit more than the da, one
   in 100 where it has two, and for the zeros and the infinities of
   an x below 2^-475 or from 2^429 on. Raising it rightly would take
   the exact results from elsewhere than a long double that may be a
   double. */
binary_fp long_double_of_da_approx(da x);
da da_of_long_double_approx(binary_fp x);

/* C's erf and tgamma, computed in long double: x is converted to one,
   the function of <math.h> applied, and the result converted back.
   Under the assumptions above, the error is at most 0.55 ULP + 6 r
   for da_erf and 0.55 ULP + 15 r for da_tgamma: 0.564 and 0.583
   ULP for 64 bits, 27.3 and 67.3 for 53.
   tgamma is steep: it multiplies the relative error of x by 380 at
   86, next to its overflow, where the rounding of x to a long
   double would cost 380 r, and by up to 4e16 next to a negative
   integer. So what the rounding of x dropped, known exactly,
   corrects the result to the first order, and a negative x goes
   through the reflection formula, with its distance to the nearest
   integer computed exactly in DEC α. Zeros, infinities and NaNs
   are those of C's Annex F: tgamma(±0) is ±inf, and tgamma(-inf)
   and of a negative integer are NaN. */
da da_erf(da x);
da da_tgamma(da x);

#ifdef __cplusplus
}
#endif

#endif
