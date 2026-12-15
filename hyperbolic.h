#ifndef DA_HYPERBOLIC_H
#define DA_HYPERBOLIC_H

/* The hyperbolic functions and their inverses, composed in
   hyperbolic.c from the functions of DEC α, which has none of them:
   a tutorial in the use of the library that can also be compiled with
   it. Each rounds several times, and is within the number of units in
   the last place of the exact value given with it: the largest error
   found, rounded up, not a proven bound. MATH.md records the
   arguments and the search.

   Zeros, infinities and NaNs are those of IEEE 754: an odd function
   keeps the sign of a zero, a NaN argument is returned unchanged, and
   an argument outside the domain gives the default NaN, DA_R_NAN. The
   inexact flag, in the build of the library that raises it, is raised
   unless the result is exact, the exact results being the following,
   their arguments the infinities and those listed: sinh, tanh, asinh
   and atanh of ±0, ±0, cosh of ±0, 1, acosh of 1, +0, and atanh of
   ±1, ±inf. Results beyond the largest value overflow to infinities,
   and raise the flag. */

#include "dec-alpha.h"

#ifdef __cplusplus
extern "C" {
#endif

/* within 3.3, ±inf for |x| above 296.811 */
da da_sinh(da x);

/* within 1.6, +inf for |x| above 296.811 */
da da_cosh(da x);

/* within 2.6, ±1 at the infinities */
da da_tanh(da x);

/* within 1.9 */
da da_asinh(da x);

/* within 6.0, NaN below 1 */
da da_acosh(da x);

/* within 1.8, ±inf at ±1 and NaN beyond */
da da_atanh(da x);

#ifdef __cplusplus
}
#endif

#endif
