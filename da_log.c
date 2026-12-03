/* Ten to the x and the logarithm in base ten, in fixed point, and
   from them e^x, 10^x - 1, e^x - 1, log10(1 + x), ln x, ln(1 + x),
   (1 + x)^n, x^y, the n-th root of x and (1 + x)^(1/n) - 1.

   Base ten makes the reduction of the argument exact, in both
   directions. For 10^x, the integer part n of x is a shift of the
   decimal exponent, and what is left to compute is 10^f for the
   fraction f, between 1 and 10. For log10 x, the decimal exponent
   of x is the integer part of the result, and what is left is the
   logarithm of its significand. The results are exact where they can
   be: 10^x for an integer x, log10 of a power of ten, and nowhere
   else, 10^x being irrational for any other rational x.

   The kernels work in fixed point. A Qn integer stands for its
   quotient by 2^n: sums are exact, and each product is one
   64x64->128 multiplication, or two for a 128-bit factor, shifted
   down to the Q of its destination. The constants are rounded to
   their Q and the shifts truncate. The polynomials have positive
   coefficients and an argument below one in Q64, so that a Horner
   step is an addition and the high word of a product.

   10^x. x is m 10^e, and |x| in Q119 is the high half of one
   product: of m 10^(17+e), below 2^64 since 10^x is 0 or infinite
   from 143 on, by 10^-17 in Q183 when x is 0.4 or more, and below,
   of m by 10^e, from the same table of 10^-17-t, 0 from t = 26 on.
   The product gives the integer part and the fraction at once,
   within a unit of Q119, with no division, and the entries of the
   table are rounded up, so that an integer x has no fraction. The
   two's complement y of x is then n + i/16 + d, n + i/16 being y
   rounded to a sixteenth, i from 0 to 15 and d from -1/32 to 1/32,
   rounded to Q68. The table P has 10^(i/16 - 1) in Q127, and
     V = 10^(i/16 - 1 + d) = P (1 + 10 d E(d))
   where E(d) = (10^d - 1) / (10 d) is a polynomial of degree 8 in
   u = d + 1/32, below 1/16, fitted for its relative error, 5.5e-20,
   which 10^x - 1 needs below. Its constant term is in Q128 and the
   others in Q65, and the product of |d| by the constant term is
   computed while the rest is evaluated, |d| E then being in Q71.
   V is from 0.093 to 0.94, and 10^17 or 10^16 times V is the result
   in a decade, as a product whose high word is the significand and
   low word the fraction to round on. When the result is subnormal, a
   lower power of ten puts the same product in units of 10^-142. The
   errors on V, relative, are those of d, 3.9e-21; of |d| E, whose
   truncations make it smaller by 2.26 units of Q71 at most and which
   is a unit above them, 5.7e-21 once multiplied by 10 P over V; and
   of the polynomial, 4.1e-21: 1.38e-20 together, 0.00056 unit in
   the last place of a significand at the top of a decade. Those of
   y, of P and of the last products are below 2^-118. An integer x
   has a d of 0, and V is P[i] within 2^-71: the result is exact.

   e^x. e^x is 10^y for y = x log10 e, and |y| in Q118 is the high
   half of one product, as |x| is for 10^x: of m 10^(16+e), below
   2^62 since e^x is 0 or infinite from 328 on, by log10(e) 10^-16 in
   Q182, 2^127.6, when x is 0.4 or more, and below, of m by
   log10(e) 10^e, from the same table of log10(e) 10^-16-t, 0 from
   t = 17 on, where |x| is below 4.1e-17 and e^x rounds to 1. The
   entries are rounded to nearest: |y| is from 1.09 units of Q118
   below its value to 0.09 above, and from there 10^y is computed as
   for 10^x, within the same 0.00056 unit in the last place. e^x is
   irrational for any rational x but 0, where it is 1, exact.

   10^x - 1. Below 1/32 in magnitude, x is sd 10^(exp-142), and
   10^x - 1 is x 10 E(x): sd E(x) is the significand of the result,
   with the exponent exp + 1, or 10 sd E(x), with exp, when it is
   below the decade, a subnormal x included. u = x + 1/32 takes x in
   binary from the table of 10^-17-t, rounded to Q68, and E is in
   Q128, constant term included. The error relative to the result is
   that of E: 5.5e-20 for the fit, 1.1e-20 for the truncations of its
   evaluation, all below, and 2.1e-21 for u, 0.0028 unit in the last
   place of a significand at the top of a decade.
   From 1/32 on, x is n + i/16 + d as for 10^x, and the result
   V 10^(n+1) - 1. For a positive x, 10^x is V 10^k 10^(exp-142) as
   above, of which 1 is 10^j units, j = k - n - 1: the difference is
   exact, and when x is 16 or more and j negative, 1 is a Q64
   fraction, 10^j from the high word of 10^-17 and below a unit,
   taken as one, from j = -18 on. For a negative x, from -17, where
   the result rounds to -1, to -1/32, 1 - 10^x is 10^16 - V 10^(n+17)
   units of 10^-16. The difference is multiplied by ten when it is
   below the decade, as for x = 1/32, where 10^x - 1 is 0.0746. The
   result has the absolute error of 10^x, the relative error of V
   times 10^x, at most 0.0020 unit in the last place: next to the
   top of a decade, the result just below 0.40032 when 10^x is 1.4.

   e^x - 1. Below 4.0032e-18 in magnitude, the result is x: e^x - 1
   is x + x^2 / 2 + ..., within 0.08 unit in the last place of x.
   From there to 1/16, x is sd 10^(exp-142) and e^x - 1 is
   x 10 F(x), F(x) = (e^x - 1) / (10 x) being a polynomial of its
   own, of degree 8 in u = x / 2 + 1/32, below 1/16, fitted for its
   relative error, 1.6e-20: nothing is converted to base ten. F is
   from 0.0969 to 0.1032, so that sd F(x) is the significand of the
   result with the exponent exp + 1, or ten or a hundred times it
   with exp or exp - 1: the result is in the decade above that of x,
   in the same or in the one below. u takes x in binary from the
   table of 10^-17-t, rounded to Q68, and F is in Q128, constant term
   included. The error relative to the result is that of F: 1.6e-20
   for the fit, 2.0e-20 for the truncations of its evaluation, all
   below, and 1.7e-21 for u, 0.0015 unit in the last place of a
   significand at the top of a decade.
   From 1/16 on, where the result is 0.0645 or more, or -0.0606 or
   less, y = x log10 e is taken to Q119 as for e^x, and the result
   is 10^y - 1 as above, with one multiplication by ten at most, down
   to x = -39, where y is still above -17 and from where the result
   rounds to -1. It has the absolute error of e^x, at most 0.0020
   unit in the last place as for 10^x - 1, the result just below
   0.40032 when e^x is 1.4.

   log10 x. x is sd 10^e, the sd of a subnormal x being first scaled
   to a decade, and the result is e + 16 + log10(sd / 10^16). The
   width of sd in bits and its next two bits give its zone, a quarter
   of an octave, of which c is the middle, but for the zone of 10^16,
   where c is 10^16. With z = (sd - c) / (sd + c), below 0.0593,
     log10(sd / c) = 2 / ln 10 atanh z = z W(z^2)
   where W is a polynomial in z^2, and the table T has
   log10(c / 10^16), 0 for the zone of 10^16. The sum e + 16 + T ± z W
   has a magnitude of 0.0454 at least unless e + 16 and T are both 0:
   the logarithms of the ends of the zone of 10^16 are -0.0454 and
   0.0515. It is scaled by 10^14 to 10^17, the power of ten that puts
   it in a decade, chosen by comparisons, and rounded.
   When e + 16 and T are both 0, x is in the zone around 1, the
   result is ± z W alone, and may be as small as 4.3e-17: x - 1 is
   then ± |sd - 10^16| 10^-16, exact, and the result is its
   log10(1 + x), below.
   The division, the polynomial and the rounding are those of
   log10(1 + x) and (1 + x)^n, which need the logarithm to more bits
   than log10 x does and work on 1 + x without rounding it: log10 x
   is the case of a 1 + x that is a DEC α value, and is so within
   0.00002 unit in the last place of its value before its rounding.

   log10(1 + x) and (1 + x)^n. (1 + x)^n is 10^y for
   y = n log10(1 + x), and n multiplies the error of the logarithm:
   for y to be within 2^-63, 0.01 unit in the last place of 10^y,
   with |y| up to 143 for a finite nonzero result, the logarithm must
   be within 2^-70.2 of its value or, n having 32 bits, within 2^-94.
   The kernel works on 1 + x without rounding it, which log10(1 + x)
   needs as well next to 0.
   When 1 + x is in the zone of 10^16, x from -0.0993 to 0.1259,
   z is x / (2 + x) and the logarithm is z W alone. x is sd 10^e
   with e at most -17, and the table of 10^e in Q183 gives x in
   binary within 1.04 units of Q122, the one conversion from decimal
   to binary;
   from e = -43 on, x is below 4e-27 and taken as 0. Elsewhere, 1 + x
   is (sd + phi) 10^e, sd in a decade and phi a Q64 fraction, and z
   is (sd + phi - c) / (sd + phi + c). From x = 4e16 on, sd is that
   of x and phi is 10^-e, 2^-64 from e = 18 on, where it only marks
   1 + x as not being sd 10^e. Below, 1 + x is the integer
   sd ± 10^-e, up to 1.4e17, times 10^e, which a division by ten
   brings back to a decade, the remainder making phi, or, when x is
   next to -1 and the integer is smaller, an exact scaling.
   z is a / d, both in Q122, d from 2^122 to 2^123.1. A 128-bit
   division gives an inverse of d within 2^-62 and below it, whose
   product by a is z0, below z by 4 units of Q66 at most: the
   remainder a 2^66 - z0 d is so at most 4 d, exact in 128 bits, and
   its product by the inverse corrects z0 to Q127, within 9 units.
   W is of degree 6 in u = z^2, fitted to 5.4e-23 of its value, with
   its constant term in Q128 and the others in Q65. u is the square
   of z in Q68, and the polynomial after the constant term, which
   needs u to less precision than its product does, is evaluated at
   z0^2 while z is corrected. The truncations of u, of that argument
   and of the evaluation make W smaller by 2^-71.0 of its value at
   most, and the fit moves it by 2^-74 either way: z W is within
   2^-70.9 of its value, and less above it than below. The sum
   e + 16 + T ± z W is in Q119, T in two words, and z W is 0.8 of the
   sum at most, the logarithms of the ends of the zones around the
   zone of 10^16 being -0.0454 and 0.0515: the logarithm is within
   2^-70.9 of its value plus 2^-118 everywhere.
   log10(1 + x) is rounded from the sum, from its 119 bits of
   fraction, and is so within 10^-6 unit in the last place of
   its value before the rounding. Next to 1, it is x W / (2 + x),
   the significand sd of x times V / 2 with the exponent of x, where
   V = 2 W / (2 + x) = W (1 - z) = W - z W in Q128, within 2^-70.9,
   0.00002 unit in the last place. A subnormal x stays as it is, and
   so does the result, its exponent being 0.
   For (1 + x)^n, |y| is |n| times the magnitude of the logarithm,
   truncated to Q64, plus a unit: the logarithm and the truncation
   would make |y| smaller, by 2.2 units of Q64 at most, or larger by
   0.43, and the unit centres it, at most 1.2 units below its value
   and 1.43 above. Past two thresholds on y, the result is the
   infinity of an overflow or the zero of an underflow; between them,
   it is 10^y as for 10^x, from y in Q119. For an exact y, the
   result is within 0.00056 unit in the last place of its value
   before its rounding; an error of y adds at most 0.005 unit in the
   last place per unit of Q64, 0.0072 at most, toward a smaller
   result when y is negative and |y| too large. Before its rounding,
   the result is within 0.0077 unit in the last place of the exact
   value, and so exact when that is a DEC α value. The inexact flag,
   raised in the other cases, needs its own test, of 1 + x as an
   integer times a power of ten: inexact_power.
   ln x and ln(1 + x). The natural logarithm is the logarithm in base
   ten of log10 x and log10(1 + x), in Q119, times ln 10 before it is
   rounded: its magnitude M times 2, plus M (ln 10 - 2), the constant
   in Q65, 0.32 unit below its value. The product is below 512, the
   magnitude of the logarithm in base ten being 142 at most, and fits
   in Q119 unsigned; it is 0.104 or more, the logarithms of the ends
   of the zone of 10^16, and is rounded as the logarithm in base ten,
   by 10^14 to 10^17. Next to 1, ln(1 + x) is x W ln 10 / (2 + x):
   the significand sd of x times G = V ln 10 / 20, from 0.094 to
   0.106, the result being in the decade above that of x, in the same
   or in the one below, as for e^x - 1. G is V / 8 less
   V (1/8 - ln 10 / 20), the constant in Q70, 0.08 unit below its
   value, and is in Q128. Below 4.0032e-18 in magnitude, ln(1 + x) is
   x - x^2 / 2 + ..., and x is its value within 0.08 unit in the last
   place, as for e^x - 1. The logarithm in base ten is within 2^-70.9
   of its value plus 2^-118, the constant of ln 10 - 2 makes the
   result smaller by 3.8e-21 of its value at most, that of G larger
   by 5.9e-22, and the other truncations are below 2^-118: ln x and
   ln(1 + x) are within 0.00017 unit in the last place of their value
   before its rounding.
   x^y. x^y is 10^t for t = y log10 x, and the logarithm is that of
   log10(1 + x), from the zone of x itself: sd is the significand of
   x and phi is 0. Next to 1, where the logarithm is z W alone, x is
   sd 10^-16, z is (sd - 10^16) / (sd + 10^16), and x - 1 is
   ± sa 10^-16 for an integer sa below 2^51. |t| is the high half of
   the product of two 128-bit factors, in Q69. When |y| is below
   4003.2, they are |y| in Q115 and the magnitude of the logarithm
   in Q82: y is ± sy 10^ey, ey at most -13, and the product of sy by
   10^ey from the table, or by 10^-17, is shifted by 4 bits, then
   multiplied by 10^(ey+17) when ey is above -17; a y below 4e-27
   counts as 0. From 4003.2 on, |t| is past the thresholds of
   (1 + x)^n unless x is next to 1, and there the logarithm in Q119
   is too coarse for a y that may reach 3.3e18: it is taken as
   sa 10^-16 V / 2 instead, V as for log10(1 + x), and the factors
   are |y| 10^-16 in Q119, from the same table, and sa V / 2 in Q78.
   A y of 4e18 or more, which 10^-16 would not bring below 512, is
   replaced by the largest factor, and a logarithm that is not next
   to 1 by half of it: either takes |t| past the thresholds unless x
   is 1, sa then being 0, and the product stays far enough below
   2^128 for the sum below.
   The truncations of the factors and of the product make |t|
   smaller, by 0.14 unit of Q64 at most, or larger by 0.01, through
   the table of 10^-k rounded up. The logarithm, or V, is within
   2^-70.9 of its value, W being truncated low: next to 1, where it
   is z W or V alone, it is above its value by the fit of W only,
   2^-74, and elsewhere z W may be subtracted from T, being then 0.8
   of the sum at most, and make it too large by 0.8 of 2^-70.9. For
   a |t| of 142.3, |t| is so from 1.33 units of Q64 below its value
   to 0.95 above. Mapped against MPFR on 30 million x, the logarithm
   is at most 0.96 unit below and 0.43 above for that |t|, both at
   1.1259, the end of the zone of 10^16: just below it the logarithm
   is z W alone with the largest z, just above it z W is subtracted.
   Ten units of Q69, 0.31 of Q64, are added to |t|, which is then
   from 1.02 units below its value to 1.26 above by the analysis,
   and from 0.77 below to 0.74 above by the map: before its rounding,
   the result is within 0.0069 unit in the last place of the exact
   value, 0.005 per unit of Q64 and the 0.00056 of 10^x, and so
   exact when that is a DEC α value. The
   inexact flag needs its own test here too, of the exponents of the
   primes in x and in the result: inexact_powr.
   The n-th root of x. x^(1/n) is 10^t for t = log10(x) / n, the
   logarithm being that of x^y, and a negative x with an odd n gives
   the opposite of the root of -x. The magnitude M of the logarithm,
   in Q119 and below 2^126.2, is divided by |n| without a 128-bit
   division: R = (2^64 - 1) / |n|, a division of 64 bits that depends
   on n only, is below 2^64 / |n| by less than 2, so that the high
   half of M R is below M / |n| by less than 2^64.2 units, and the
   remainder of M, below 2^95.2, times R gives the rest, below its
   value by less than 2^32.7 units. |t| is so within 2^-70.9 of its
   value, relatively, as the logarithm, plus 2^-86: from 1.19 units
   of Q64 below its value to 0.95 above for n = -1 or 1 and |t| up
   to 142.3, and half of it at most for the other n, |t| being then
   71.2 at most. Past the thresholds of (1 + x)^n, which only n = -1
   reaches, the result is the infinity of an overflow or the zero of
   an underflow; between them it is 10^t as for 10^x, within 0.0066
   unit in the last place of the exact value before its rounding,
   and so exact when that is a DEC α value. The inexact flag tells
   whether x is the power n of the result, as for x^y with
   y = 1 / n: inexact_ratio.
   (1 + x)^(1/n) - 1. It is 10^u - 1 for u = log10(1 + x) / n, the
   logarithm being that of log10(1 + x) and the division that of the
   n-th root: |u| in Q119, less than 2^32.7 units below the quotient.
   From 1/32 on, the result is 10^u - 1 as for 10^x - 1, from u in
   Q119, down to -17, from where it rounds to -1. The error of the
   logarithm is there that of z W, 0.0515 at most: with the 2^-118 of
   the sum and the 2^-86 of the division, u is within 2^-75.1 of its
   value, which 10^u - 1 multiplies by ln 10 times 10^u over the
   result, 34 at most, 0.00004 unit in the last place, on top of its
   own 0.0020.
   Below 1/32, the result is 10 u E(u) as for 10^x - 1, and u is
   needed with the relative precision of the logarithm, which Q119
   does not give a small one. Next to 1, the logarithm is the
   significand sd of x times V / 2 with the exponent exp of x, as for
   log10(1 + x), M = sd V / 2 being a Q64 fraction below 2^118.1, and
   elsewhere it is 0.0454 or more in magnitude, M in Q119. The
   quotient Q of M by |n|, from a division this time, is 2^83.5 or
   more unless x is subnormal. The high half of the product of Q by
   E, in Q128, and then of that by 10^19 2^64, or by 10^35 2^9, both
   exact, is an integer m, from 10^23 to 10^35 unless x is
   subnormal, and the result is m 10^(exp-18-142), or m 10^-34: one
   multiplication by a power of ten, the same for every decade, and
   da_round_wide finds the decade of m, rounds it, and handles the
   subnormal results and the underflow, down to 1e-142 / 2^31. E
   takes |u| from the quotient of the logarithm in Q119, by the
   reciprocal as for the n-th root, truncated to Q68. The
   error relative to the result is that of E, 5.5e-20 for the fit,
   1.1e-20 for the truncations of its evaluation and 4.0e-21 for
   that of |u|, plus that of u, 2^-70.9 with the 2^-83 of Q, and
   2^-77 for the two products: 7.1e-20 in all, 0.0029 unit in the
   last place of a significand at the top of a decade. An exact
   result, such as 0.05 for x = 0.1025 and n = 2, is so returned,
   and the inexact flag tells whether x is 1 + the result to the
   power n less 1: inexact_rate.

   10^x and e^x are so within 0.501 unit in the last place of the
   exact value, 10^x - 1 within 0.503, e^x - 1 within 0.502, log10 x,
   log10(1 + x), ln x and ln(1 + x) within 0.501, (1 + x)^n within
   0.508, x^y and the n-th root of x within 0.507, and
   (1 + x)^(1/n) - 1 within 0.503. */
#include "da_internal.h"

/* Generated by gen_log.c: do not edit. */
// the least x such that 10^x rounds to infinity, and the
// least such that 10^-x rounds to zero
#define OVER UINT64_C(4624546259152595869)
#define UNDER UINT64_C(4625916121426954303)
// in Q64, the least y such that 10^y rounds to infinity, and
// the least such that 10^-y rounds to zero
#define Y_OVER ((ulll)128 << 64 | UINT64_C(11112452407259771794))
#define Y_UNDER ((ulll)142 << 64 | UINT64_C(5553023288523357133))
// the least x such that e^x rounds to infinity, and the
// least such that e^-x rounds to zero
#define OVER_E UINT64_C(4641297817013566698)
#define UNDER_E UINT64_C(4644452041465959348)

// 10^(i/16 - 1), Q127
static const uint64_t P[16][2] = {
  {UINT64_C(922337203685477580), UINT64_C(14757395258967641293)},
  {UINT64_C(1065098386624840842), UINT64_C(4342506173666667091)},
  {UINT64_C(1229956428796173566), UINT64_C(5329369625759634183)},
  {UINT64_C(1420331525926803562), UINT64_C(17604759961484470776)},
  {UINT64_C(1640173258426760845), UINT64_C(10977878635469262728)},
  {UINT64_C(1894042530600630477), UINT64_C(1151066402819965965)},
  {UINT64_C(2187206192573239889), UINT64_C(5751575091322180400)},
  {UINT64_C(2525746307984799224), UINT64_C(14281803169344203766)},
  {UINT64_C(2916686334356757942), UINT64_C(7913156178957696989)},
  {UINT64_C(3368136833905117551), UINT64_C(5711190945031119416)},
  {UINT64_C(3889463737762619604), UINT64_C(486625072223075656)},
  {UINT64_C(4491482654471196175), UINT64_C(16445046385581129396)},
  {UINT64_C(5186683253928523845), UINT64_C(14840011674500267308)},
  {UINT64_C(5989488381927157755), UINT64_C(11245065145954373414)},
  {UINT64_C(6916553280956294733), UINT64_C(8132852912909905912)},
  {UINT64_C(7987111124993093684), UINT64_C(4168605903224387006)},
};

// (10^d - 1) / (10 d) in u = d + 1/32, d from -1/32 to 1/32,
// its terms of degree 1 to 8 in Q65 and its constant term in
// Q128
static const uint64_t EXPM1[8] = {
  UINT64_C(18498731117150273),
  UINT64_C(67687398392983593),
  UINT64_C(235892976620908896),
  UINT64_C(718030214571787017),
  UINT64_C(1874250553101838531),
  UINT64_C(4079729194619157651),
  UINT64_C(7112959961276289770),
  UINT64_C(9323531168871176188),
};

#define EXPM1_0 \
  ((ulll)UINT64_C(4098303336095438927) << 64 \
   | UINT64_C(2323746942957960825))

// (e^x - 1) / (10 x) in u = x / 2 + 1/32, x from -1/16 to
// 1/16, its terms of degree 1 to 8 in Q65 and its constant
// term in Q128
static const uint64_t EXPM1_E[8] = {
  UINT64_C(2602788346587054),
  UINT64_C(11062664018165091),
  UINT64_C(44357746218659473),
  UINT64_C(155422661016889321),
  UINT64_C(466966622886928440),
  UINT64_C(1169866863542836561),
  UINT64_C(2347106652715410908),
  UINT64_C(3539169552741319108),
};

#define EXPM1_E0 \
  ((ulll)UINT64_C(1788210759183565435) << 64 \
   | UINT64_C(5910752798027666894))

// 2 / ln 10 atanh(z) / z in z^2, z up to 0.0592, to degree 6, its
// terms of degree 1 to 6 in Q65 and its constant term in Q128
static const uint64_t ATANH_WIDE[6] = {
  UINT64_C(2491434166452514720),
  UINT64_C(2913079221400840006),
  UINT64_C(3560586599587470324),
  UINT64_C(4577896662648280916),
  UINT64_C(6409055328235077474),
  UINT64_C(10681758880391427635),
};

#define ATANH0 \
  ((ulll)UINT64_C(16022638320587141525) << 64 \
   | UINT64_C(3861468683074906154))

#define ZONE_E16 5 // the zone of 10^16
// log10 of the centers of the zones, Q63
static const int64_t T[14] = {
  INT64_C(-3453866433552345262),
  INT64_C(-2723548342913364688),
  INT64_C(-1919729849180680837),
  INT64_C(-1250568054547017009),
  INT64_C(-677354789290666696),
  INT64_C(0),
  INT64_C(856781795080997729),
  INT64_C(1525943589714661557),
  INT64_C(2099156854971011870),
  INT64_C(2829474945609992444),
  INT64_C(3633293439342676295),
  INT64_C(4302455233976340123),
  INT64_C(4875668499232690437),
  INT64_C(5605986589871671010),
};

// the rest of T in Q119: T 2^119 - T[i] 2^56
static const int64_t TL[14] = {
  INT64_C(8044460689210417),
  INT64_C(-6087338281976067),
  INT64_C(1456519469397423),
  INT64_C(-27481496618456930),
  INT64_C(18144945664498517),
  INT64_C(0),
  INT64_C(11557004444685524),
  INT64_C(-17381011643168829),
  INT64_C(28245430639786618),
  INT64_C(14113631668600134),
  INT64_C(21657489419973624),
  INT64_C(-7280526667880729),
  INT64_C(-33711678422853218),
  INT64_C(24214116643888234),
};

// 10^-17-j for j from 0 to 25, Q183, rounded up, then 0
static const uint64_t NEG_POWERS[27][2] = {
  {UINT64_C(6646139978924579364), UINT64_C(9574511370178282466)},
  {UINT64_C(664613997892457936), UINT64_C(8336148766501648893)},
  {UINT64_C(66461399789245793), UINT64_C(11901661320875895859)},
  {UINT64_C(6646139978924579), UINT64_C(6724189354200455071)},
  {UINT64_C(664613997892457), UINT64_C(17274488601758641962)},
  {UINT64_C(66461399789245), UINT64_C(14640169711772550328)},
  {UINT64_C(6646139978924), UINT64_C(10687389008032030841)},
  {UINT64_C(664613997892), UINT64_C(8447436530287023731)},
  {UINT64_C(66461399789), UINT64_C(4534092467770612697)},
  {UINT64_C(6646139978), UINT64_C(17055478913115657725)},
  {UINT64_C(664613997), UINT64_C(16462943150279207066)},
  {UINT64_C(66461399), UINT64_C(14559015166624606838)},
  {UINT64_C(6646139), UINT64_C(18057971183001057139)},
  {UINT64_C(664613), UINT64_C(18407866784638702169)},
  {UINT64_C(66461), UINT64_C(7374809900576735702)},
  {UINT64_C(6646), UINT64_C(2582155397428628732)},
  {UINT64_C(664), UINT64_C(11326261983968593843)},
  {UINT64_C(66), UINT64_C(8511323827880680031)},
  {UINT64_C(6), UINT64_C(11919178827013798973)},
  {UINT64_C(0), UINT64_C(12259964326927110867)},
  {UINT64_C(0), UINT64_C(1225996432692711087)},
  {UINT64_C(0), UINT64_C(122599643269271109)},
  {UINT64_C(0), UINT64_C(12259964326927111)},
  {UINT64_C(0), UINT64_C(1225996432692712)},
  {UINT64_C(0), UINT64_C(122599643269272)},
  {UINT64_C(0), UINT64_C(12259964326928)},
  {UINT64_C(0), UINT64_C(0)},
};

// log10(e) 10^-16-t for t from 0 to 16, Q182, then 0
static const uint64_t LOG10E_POWERS[18][2] = {
  {UINT64_C(14431909594017696080), UINT64_C(4239614867351856986)},
  {UINT64_C(1443190959401769608), UINT64_C(423961486735185699)},
  {UINT64_C(144319095940176960), UINT64_C(14799791407641159863)},
  {UINT64_C(14431909594017696), UINT64_C(1479979140764115986)},
  {UINT64_C(1443190959401769), UINT64_C(11216044358302142568)},
  {UINT64_C(144319095940176), UINT64_C(17723674102168810711)},
  {UINT64_C(14431909594017), UINT64_C(12840413854442612041)},
  {UINT64_C(1443190959401), UINT64_C(14196762237040947335)},
  {UINT64_C(144319095940), UINT64_C(3264350631075049895)},
  {UINT64_C(14431909594), UINT64_C(326435063107504990)},
  {UINT64_C(1443190959), UINT64_C(7411341135794571145)},
  {UINT64_C(144319095), UINT64_C(17343203779918053569)},
  {UINT64_C(14431909), UINT64_C(10957692414846581165)},
  {UINT64_C(1443190), UINT64_C(17697838907823254571)},
  {UINT64_C(144319), UINT64_C(1769783890782325457)},
  {UINT64_C(14431), UINT64_C(16779048055416829000)},
  {UINT64_C(1443), UINT64_C(3522579212912638062)},
  {UINT64_C(0), UINT64_C(0)},
};

/* r[0] u^(n-1) + ... + r[n-2] u + r[n-1] with the Q of r, for u in
   Q64 */
static uint64_t horner(const uint64_t *r, int n, uint64_t u) {
  uint64_t p = r[0];
  for (int k = 1; k < n; k++) p = r[k] + ((ulll)u * p >> 64);
  return p;
}

/* The high 128 bits of the 192 of a b. */
static ulll high(ulll a, uint64_t b) {
  return (a >> 64) * b + ((ulll)(uint64_t)a * b >> 64);
}

/* -a when minus is 1, a when it is 0, without a branch. */
static ulll negate(ulll a, uint64_t minus) {
  return (a ^ -(ulll)minus) + minus;
}

/* 10^-j in Q64, truncated, for j from 1 to 17, and 1 from 18 on,
   where it only marks a nonzero fraction. */
static uint64_t neg_power(int j) {
  return j < 18 ? (ulll)da_powers[17 - j] * NEG_POWERS[0][0] >> 55 : 1;
}

/* The polynomial of terms r less its constant term, (10^d - 1) / (10 d)
   for EXPM1 and (e^x - 1) / (10 x) for EXPM1_E, in Q133, for u in Q68:
   d + 1/32, or x / 2 + 1/32. */
static ulll expm1_tail(const uint64_t *r, uint64_t u) {
  return (ulll)u * horner(r, 8, u >> 4);
}

/* E = (10^d - 1) / (10 d) in Q128, for a d of magnitude a 2^-68
   below 1/32, negative when minus is not 0. */
NOINLINE static ulll expm1_ratio(uint64_t a, uint64_t minus) {
  return EXPM1_0 + (expm1_tail(EXPM1, minus ? HALF - a : HALF + a) >> 5);
}

/* 10^y as V 10^(n+1), for y = s 2^-119, a two's complement from -143
   to 129: y is n + i/16 + d, d from -1/32 to 1/32, and V, returned in
   Q127 from 0.093 to 0.94, is P[i] (1 + 10 d E) for
   E = (10^d - 1) / (10 d), whose constant term multiplies |d| while
   the rest is evaluated. */
static inline ulll exp10_fixed(ulll s, int *n) {
  ulll g = s + ((ulll)1 << 114) + ((ulll)1 << 50); // d + 1/32 rounded
  *n = (int)(g >> 119) - (int)(g >> 127 << 9);
  int i = (int)(g >> 115) & 15;
  uint64_t u = (uint64_t)(g >> 51), below = u < HALF,
           d = below ? HALF - u : u - HALF; // |d|, Q68
  uint64_t t = (uint64_t)(expm1_tail(EXPM1, u) >> 64); // Q69
  uint64_t e = (uint64_t)(high(EXPM1_0, d) >> 61) + 1
             + (uint64_t)((ulll)d * t >> 66); // |d| E, Q71
  ulll p = (ulll)P[i][0] << 64 | P[i][1];
  return p + negate(high(p + (p >> 2), e) >> 4, below);
}

/* 10^y for y = s 2^-119, as for exp10_fixed, below the least y of an
   infinite result: V 10^(n+1) is V 10^k 10^(exp-142), k being 17 or
   16 so that V 10^k is in a decade, or less when exp would be
   negative, which leaves a k of 0 for the least n, -143, where V is
   above 0.4999. */
static inline da exp10_scaled(ulll s) {
  int n;
  ulll v = exp10_fixed(s, &n);
  int k = 16 + (v < (ulll)VLO << 63), exp = n + 143 - k;
  if (exp < 0) {
    k += exp;
    exp = 0;
  }
  return nearest(high(v, 2 * da_powers[k]), exp);
}

/* x in Q119, for a magnitude pos below 143: m 10^-17 10^-t, m
   being below 2^64 once x is scaled to m 10^-17, and the entries of
   NEG_POWERS rounded up, the product has no fraction for an integer
   x. The inexact flag is raised unless x is one. */
static inline ulll magnitude(uint64_t pos) {
  uint64_t m;
  int t = -17 - split(pos, &m);
  if (t < 0) m *= da_powers[-t]; // 0.4 or more: t is -3 at least
  const uint64_t *c = NEG_POWERS[t < 0 ? 0 : t < 26 ? t : 26];
  ulll a = high((ulll)c[0] << 64 | c[1], m);
  INEXACT(a << 9 != 0 | t > 25 & m != 0);
  return a;
}

/* 10^x. Past the thresholds, the result is the infinity of an
   overflow or the zero of an underflow, inexact unless x is itself
   infinite, or x when it is NaN. Below them, x in Q119 gives it. */
da da_exp10(da dx) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK;
  if (pos >= (x == pos ? OVER : UNDER)) {
    INEXACT(pos < DA_R_INFINITY);
    return pos > DA_R_INFINITY ? dx
         : (da){x == pos ? DA_R_INFINITY : 0};
  }
  ulll a = magnitude(pos);
  return exp10_scaled(negate(a, x != pos));
}

/* x log10 e in Q119, for a magnitude pos below 328: the product, in
   Q118, of m 10^(16+e) by log10(e) 10^-16 when x is 0.4 or more, and
   below of m by log10(e) 10^e, 0 from e = -33 down, where e^x rounds
   to 1. */
static inline ulll magnitude_e(uint64_t pos) {
  uint64_t m;
  int t = -16 - split(pos, &m);
  if (t < 0) m *= da_powers[-t]; // 0.4 or more: t is -2 at least
  const uint64_t *c = LOG10E_POWERS[t < 0 ? 0 : t < 17 ? t : 17];
  return high((ulll)c[0] << 64 | c[1], m) << 1;
}

/* e^x, the 10^y of y = x log10 e. Past the thresholds of e^x, the
   result is as for 10^x. Below them, y in Q119 gives it. The inexact
   flag is raised unless x is a zero. */
da da_exp(da dx) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK;
  if (pos >= (x == pos ? OVER_E : UNDER_E)) {
    INEXACT(pos < DA_R_INFINITY);
    return pos > DA_R_INFINITY ? dx
         : (da){x == pos ? DA_R_INFINITY : 0};
  }
  ulll a = magnitude_e(pos);
  INEXACT(pos != 0);
  return exp10_scaled(negate(a, x != pos));
}

#define MINUS_ONE (SIGN_MASK | DA_R(1, 0))
// 1/32 and 17
#define SMALL WRAP(UINT64_C(31250000000000000), 124).r
#define SEVENTEEN WRAP(UINT64_C(17000000000000000), 127).r

/* 10^y - 1 with the sign given, 0 or the sign bit, which is that of
   y, for y = ± a 2^-119 from -17 up and below the least y of an
   infinite 10^y, the result being 0.040032 or more in magnitude:
   V 10^(n+1) - 1 as exp10_fixed gives them. For a positive y, it is
   V 10^k 10^(exp-142) as for 10^y, less 1, which is 10^j units for
   j = k - n - 1, and for a negative y, 10^16 - V 10^(n+17) units of
   10^-16, the difference being multiplied by ten when it is below
   the decade. */
static inline da exp10m1_scaled(ulll a, uint64_t sign) {
  int n, k, exp = 126;
  ulll N, v = exp10_fixed(negate(a, sign >> 63), &n);
  if (!sign) {
    k = 16 + (v < (ulll)VLO << 63);
    exp = n + 143 - k;
    int j = k - n - 1;
    N = high(v, 2 * da_powers[k])
      - (j >= 0 ? (ulll)da_powers[j] << 64 : neg_power(-j));
  } else
    N = ((ulll)E16 << 64) - high(v, 2 * da_powers[n + 17]);
  k = N >> 64 < DECADE_LO;
  return (da){nearest(N * da_powers[k], exp - k).r | sign};
}

/* 10^x - 1: x for a zero and NaN, +inf for +inf and -1 for -inf.
   Below 1/32 in magnitude, x is sd 10^(exp-142) and the result
   sd 10 E 10^(exp-142) for E = (10^x - 1) / (10 x): M 10^(exp+1-142)
   for M = sd E, or 10 M 10^(exp-142) when M is below the decade.
   Elsewhere it is the infinity of an overflow from the threshold of
   10^x on, -1 from -17 down, and otherwise 10^x - 1 from x in Q119,
   which 17 or more makes inexact, as a fraction does. */
da da_exp10m1(da dx) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK, sd;
  if (pos - 1 >= DA_R_INFINITY - 1)
    return x == DA_R_MINUS_INFINITY ? (da){MINUS_ONE} : dx;
  if (pos < SMALL) {
    int exp = split(pos, &sd) - EXP_MIN, j = 142 - 17 - exp;
    const uint64_t *c = NEG_POWERS[j < 26 ? j : 26];
    ulll b = high((ulll)c[0] << 64 | c[1], sd << 7); // |x|, Q126
    uint64_t a = (uint64_t)(b + ((ulll)1 << 57) >> 58);  // Q68
    ulll M = high(expm1_ratio(a, x - pos), sd);
    int k = M >> 64 < DECADE_LO;
    INEXACT(1);
    return (da){nearest(M * da_powers[k], exp + 1 - k).r | x - pos};
  }
  if (pos >= (x == pos ? OVER : SEVENTEEN)) {
    INEXACT(1);
    return x == pos ? (da){DA_R_INFINITY} : (da){MINUS_ONE};
  }
  INEXACT(pos >= SEVENTEEN);
  return exp10m1_scaled(magnitude(pos), x - pos);
}

// 4.0032e-18, 1/16 and 39
#define TINY WRAP(DECADE_LO, 109).r
#define SIXTEENTH WRAP(UINT64_C(6250000000000000), 125).r
#define THIRTY_NINE WRAP(UINT64_C(39000000000000000), 127).r
// DECADE_LO / 10 in Q64, DECADE_LO ending in 5: ten times an M
// below it is still below the decade
#define LO_TENTH ((ulll)(DECADE_LO / 10) << 64 | HALF)

/* e^x - 1: x for NaN and below 4.0032e-18 in magnitude, a zero
   included, +inf for +inf and -1 for -inf. Below 1/16 in magnitude,
   x is sd 10^(exp-142) and the result sd 10 F 10^(exp-142) for
   F = (e^x - 1) / (10 x): M 10^(exp+1-142) for M = sd F, or 10 M or
   100 M with an exponent as much lower, whichever is in the decade.
   Elsewhere it is the infinity of an overflow from the threshold of
   e^x on, -1 from -39 down, and otherwise 10^y - 1 from
   y = x log10 e in Q119. The inexact flag is raised unless x is a
   zero, an infinity or NaN. */
da da_expm1(da dx) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK, sd;
  if (pos - TINY >= DA_R_INFINITY - TINY) {
    INEXACT(pos - 1 < DA_R_INFINITY - 1);
    return x == DA_R_MINUS_INFINITY ? (da){MINUS_ONE} : dx;
  }
  INEXACT(1);
  if (pos < SIXTEENTH) {
    int exp = split(pos, &sd) - EXP_MIN; // 109 to 125
    const uint64_t *c = NEG_POWERS[125 - exp];
    ulll b = high((ulll)c[0] << 64 | c[1], sd << 7); // |x|, Q126
    uint64_t a = (uint64_t)(b + ((ulll)1 << 58) >> 59);  // / 2, Q68
    ulll F = EXPM1_E0
           + (expm1_tail(EXPM1_E, x == pos ? HALF + a : HALF - a) >> 5);
    ulll M = high(F, sd);
    int k = (M >> 64 < DECADE_LO) + (M < LO_TENTH);
    return (da){nearest(M * da_powers[k], exp + 1 - k).r | x - pos};
  }
  if (pos >= (x == pos ? OVER_E : THIRTY_NINE))
    return x == pos ? (da){DA_R_INFINITY} : (da){MINUS_ONE};
  return exp10m1_scaled(magnitude_e(pos), x - pos);
}

/* The ends of the zone of 10^16 for 1 + x: the x from
   -0.0992800745259008 to 0.125899906842624, excluded, are next to 1,
   1 + x being 2^53 10^-16 and 5 2^51 10^-16 at the ends. */
#define NEAR_HI WRAP(UINT64_C(12589990684262400), 125).r
#define NEAR_LO (WRAP(UINT64_C(9928007452590080), 125).r + 1)
#define TENTH UINT64_C(0x199999999999999a) // 2^64 / 10, rounded up

/* The zone of sd + phi 2^-64, sd in a decade and phi a Q64 fraction:
   *a and *d are the terms of |z| = a / d in Q122, for
   z = (sd + phi - c) / (sd + phi + c), c being the center of the zone,
   *below tells whether z is negative, and the result is the logarithm
   of c 10^e in Q119, with its least bit set when z is not 0: it is 0
   or 1 in the zone of 10^16 when e is -16, and nowhere else. */
static inline ulll zone(uint64_t sd, uint64_t phi, int e, ulll *a,
                        ulll *d, uint64_t *below) {
  int w = bit_width(sd);        // 52 to 56
  uint64_t top = sd >> (w - 3); // 4 to 7
  int i = 4 * w + (int)top - 215;
  ulll s = (ulll)sd << 64 | phi,
       c = (ulll)(i == ZONE_E16 ? E16 : (2 * top + 1) << (w - 4))
           << 64;
  *below = s < c;
  *a = negate(s - c, *below) << (58 - w);
  *d = (s + c) << (58 - w);
  return ((ulll)(e + 16) << 119) + ((ulll)T[i] << 56) + (ulll)TL[i]
       | *a != 0;
}

/* z W(z^2) in Q127 for z = a / d, a and d in Q122, and *W in Q128. */
NOINLINE static ulll ratio(ulll a, ulll d, ulll *W) {
  // d is from 2^122 to 2^123.1: 2^126 over its high bits plus 1 is
  // an inv below 2^186 / d, within 2^-62, and the quotient fits in
  // 64 bits, dh being above 2^62
  uint64_t dh = (uint64_t)(d >> 60) + 1, inv;
#ifdef X86_64_DIVQ
  uint64_t r;
  X86_64_DIVQ(inv, r, UINT64_C(1) << 62, 0, dh);
#else
  inv = ((ulll)1 << 126) / dh;
#endif
  // z0 is below z by 4 units of Q66 at most: the remainder of a by
  // z0 d is that many times d, below 2^126, and corrects z0 to Q127
  uint64_t z0 = (ulll)(uint64_t)(a >> 56) * inv >> 64;
  ulll rem = (a << 66) - z0 * d;
  ulll z = ((ulll)z0 << 61) + ((ulll)(uint64_t)(rem >> 63) * inv >> 62);
  // W is the constant term plus u times a polynomial in u, which is
  // evaluated at z0^2 while z is corrected: u is then needed only for
  // the product
  uint64_t p = horner(ATANH_WIDE, 6, (ulll)z0 * z0 >> 68);
  uint64_t z68 = z >> 59, u = (ulll)z68 * z68 >> 64; // z^2, Q72
  *W = ATANH0 + ((ulll)u * p >> 9);
  return high(*W, z >> 64)
       + ((ulll)(uint64_t)(*W >> 64) * (uint64_t)z >> 64);
}

/* The logarithm of (sd + phi 2^-64) 10^e in Q119, sd in a decade and
   phi a Q64 fraction: a two's complement, whose least bit is set when
   z is not 0. */
NOINLINE static ulll log10_sum(uint64_t sd, uint64_t phi, int e) {
  ulll a, d, W;
  uint64_t below;
  ulll base = zone(sd, phi, e, &a, &d, &below);
  return base + negate(ratio(a, d, &W) >> 8, below);
}

/* log10(1 + x) for a finite nonzero x above -1, in Q119, a two's
   complement whose least bit is set when 1 + x is not exactly the
   center of its zone, so that it is an integer only for a power of
   ten. Next to 1, *V is 2 W(z^2) / (2 + x) in Q128; elsewhere it is
   0. */
static ulll log10_1p(uint64_t x, uint64_t pos, ulll *V) {
  uint64_t sd, below = x != pos;
  int e = split(pos, &sd);
  if (pos < (below ? NEAR_LO : NEAR_HI)) {
    // z is x / (2 + x), x being ± sd 10^e, e -17 or less: |x| in
    // binary from the table of 10^e
    int j = e > -43 ? -17 - e : 26;
    ulll W, a = high((ulll)NEG_POWERS[j][0] << 64 | NEG_POWERS[j][1],
                     sd << 8) >> 5; // |x|, Q122
    ulll rho = ratio(a, ((ulll)1 << 123) + negate(a, below), &W);
    *V = W + negate(rho << 1, !below);
    return negate(rho >> 8, below);
  }
  // 1 + x is (sd + phi 2^-64) 10^e, sd in a decade: phi is 10^-e in
  // Q64, or 1 from e = 18 on, which only sets a's last bit
  uint64_t phi = 0;
  if (e > 0)
    phi = neg_power(e);
  else {
    uint64_t t = da_powers[-e]; // e is -17 at least
    sd = below ? t - sd : t + sd;
    if (sd > DECADE_HI) {
      phi = sd % 10 * TENTH;
      sd /= 10;
      e++;
    } else if (sd < DECADE_LO) // x next to -1
      e = split(da_of_uint64_and_biased_exp(sd, e + 142, 0).r, &sd);
  }
  *V = 0;
  return log10_sum(sd, phi, e);
}

// the least Q55 at or above DECADE_LO / p
#define DECADE(p) ((uint64_t)((((ulll)DECADE_LO << 55) + (p) - 1) / (p)))

// ln 10 - 2, Q65, 0.32 unit below
#define LN10_2 UINT64_C(11163419541961531575)

/* The logarithm L in base ten, in Q119, rounded, or when ln is 1 the
   natural one, L ln 10, as its magnitude M times 2 plus M (ln 10 - 2),
   which is below 512 and fits in Q119 unsigned: M times 10^k with the
   exponent 142 - k, k from 14 to 17 so that the product is in a
   decade, M being 0.04 or more; the k of an L of 0 is 17. L is an
   integer only for a power of ten, and never 0 when ln is 1: L ln 10
   is then irrational. */
NOINLINE static da round_sum(ulll L, int ln) {
  INEXACT(ln | L << 9 != 0);
  uint64_t minus = L >> 127;
  ulll M = negate(L, minus);
  if (ln) M = 2 * M + (high(M, LN10_2) >> 1);
  uint64_t h = M >> 64; // Q55
  int k = 14 + (h < DECADE(E14)) + (h < DECADE(E15))
        + (h < DECADE(E16));
  uint64_t p = da_powers[k], low = (uint64_t)M & (UINT64_C(1) << 55) - 1;
  ulll n = (M >> 55) * p + ((ulll)low * p >> 55);
  return (da){nearest(n, 142 - k).r | minus << 63};
}

/* log10(1 + x): x for a zero, -inf for -1, NaN below -1, x for +inf
   and NaN. Next to 1, the result is ± M 2^-64 10^(exp-142), M being
   sd W / (2 + x), between 0.4 and 0.46 times the significand sd of x,
   with x's exponent exp: when exp is 0, M is below the decade and
   rounded as it is. */
da da_log10p1(da dx) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK;
  if (pos - 1 >= DA_R_INFINITY - 1 | x >= MINUS_ONE)
    return x == MINUS_ONE ? (da){DA_R_MINUS_INFINITY}
         : x == pos | pos - 1 >= DA_R_INFINITY ? dx : (da){DA_R_NAN};
  ulll V, L = log10_1p(x, pos, &V);
  if (V) {
    uint64_t sd;
    int exp = split(pos, &sd) - EXP_MIN;
    ulll M = high(V, sd) >> 1;
    int k = M >> 64 < DECADE_LO & exp > 0;
    INEXACT(1);
    return (da){nearest(M * da_powers[k], exp - k).r | x - pos};
  }
  return round_sum(L, 0);
}

// 1/8 - ln 10 / 20, Q70, 0.08 unit below
#define LN10_20 UINT64_C(11653319250796832065)

/* ln(1 + x): x for NaN and below 4.0032e-18 in magnitude, a zero
   included, as for e^x - 1, -inf for -1, NaN below -1 and +inf for
   +inf. Next to 1, the result is ± M 2^-64 10^(exp+1-142), or 10 M
   or 100 M with an exponent as much lower, whichever is in the
   decade, M being sd G for the significand sd of x, with x's exponent
   exp, and G = V ln 10 / 20 = V / 8 - V (1/8 - ln 10 / 20), from
   0.094 to 0.106, in Q128. Elsewhere it is L ln 10. The inexact flag
   is raised unless x is a zero, an infinity or NaN, or -1. */
da da_log1p(da dx) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK;
  if (pos - TINY >= DA_R_INFINITY - TINY | x >= MINUS_ONE) {
    INEXACT(pos - 1 < TINY - 1);
    return x == MINUS_ONE ? (da){DA_R_MINUS_INFINITY}
         : x == pos | pos - TINY > DA_R_INFINITY - TINY ? dx
                                                         : (da){DA_R_NAN};
  }
  ulll V, L = log10_1p(x, pos, &V);
  if (V) {
    uint64_t sd;
    int exp = split(pos, &sd) - EXP_MIN; // 109 to 125
    ulll M = high((V >> 3) - (high(V, LN10_20) >> 6), sd);
    int k = (M >> 64 < DECADE_LO) + (M < LO_TENTH);
    INEXACT(1);
    return (da){nearest(M * da_powers[k], exp + 1 - k).r | x - pos};
  }
  return round_sum(L, 1);
}

/* The ends of the zone of 10^16 for x: 2^53 10^-16 and 5 2^51 10^-16,
   the latter excluded. */
#define ONE_LO WRAP(UINT64_C(9007199254740992), 126).r
#define ONE_HI WRAP(UINT64_C(11258999068426240), 126).r

/* log10 x, or ln x when ln is 1: -inf for a zero, NaN for a negative
   x, x for +inf and NaN. Next to 1, x - 1 is ± |sd - 10^16| 10^-16,
   exact, and the result is its log10(1 + x) or ln(1 + x), +0 for 1.
   Elsewhere it is from the sum for the significand of x, that of a
   subnormal x scaled to a decade. */
static inline da log_x(da dx, int ln) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK;
  if (x - 1 >= DA_R_INFINITY - 1)
    return !pos ? (da){DA_R_MINUS_INFINITY}
         : x == pos | pos > DA_R_INFINITY ? dx : (da){DA_R_NAN};
  uint64_t sd;
  int e = split(x, &sd);
  if (x - ONE_LO < ONE_HI - ONE_LO) {
    uint64_t below = sd < E16;
    da t = da_of_uint64_and_biased_exp(below ? E16 - sd : sd - E16,
                                       126, below << 63);
    return ln ? da_log1p(t) : da_log10p1(t);
  }
  for (; sd < DECADE_LO; e--) sd *= 10; // a subnormal x
  return round_sum(log10_sum(sd, 0, e), ln);
}

da da_log10(da dx) {
  return log_x(dx, 0);
}

da da_log(da dx) {
  return log_x(dx, 1);
}

#ifndef X86_64_ASM // x86-64.S
/* x times ln 10: the constant is 2.302585092994045684, 7.8e-21 below
   ln 10 in relative terms, 0.0003 ULP of a result at the top of a
   decade and less elsewhere. It is also 4 times an integer above
   DECADE_HI with no factor 2 or 5, so the product by any nonzero
   finite da conveniently raises the inexact flag. */
da da_ln_of_log10(da x) {
  return da_mul_int64(x, 2302585092994045684, -18);
}
#endif

#ifdef DA_INEXACT
#define POW5_27 UINT64_C(7450580596923828125) // the largest in 64 bits

/* 1 + v as N 10^*E, N without trailing zeros, for a finite v above
   -1 other than a zero: v is ± m 10^e, m without trailing zeros, and
   N is 10^-e ± m, which ends as m does, m 10^e + 1, or m + 1 without
   its trailing zeros. 0 when e is below -38 or above 21, where N may
   not fit in 128 bits. */
static ulll one_plus(uint64_t v, int *E) {
  uint64_t m, pos = v & ~SIGN_MASK;
  int e = split(pos, &m);
  for (; m % 10 == 0; e++) m /= 10;
  *E = e < 0 ? e : 0;
  if (e < -38 | e > 21) return 0;
  int j = e < 0 ? -e : e, h = j < 19 ? 0 : j - 19;
  ulll t = (ulll)da_powers[j - h] * da_powers[h]; // 10^|e|
  if (e < 0) return v == pos ? t + m : t - m;
  if (e > 0) return t * m + 1;
  for (m++; m % 10 == 0; ++*E) m /= 10;
  return m;
}

/* N^n as p 10^(n *k), for an N without trailing zeros: p is N^n and
   *k is 0 when n is positive, and for a negative n, whose power is
   decimal only when N is 2^*k or 5^*k, p is 5 or 2 to the power
   -n *k. 0 when N is 0 or does not fit in 64 bits, when its power is
   not decimal and when p does not fit in 128 bits. */
static ulll power(ulll N, int32_t n, int *k) {
  uint64_t b = N, c = n;
  ulll p = 1;
  *k = 0;
  if (!b | N != b) return 0;
  if (n < 0) {
    if (!(b & b - 1)) {
      *k = bit_width(b) - 1;
      b = 5;
    } else if (POW5_27 % b == 0) {
      for (; b > 1; b /= 5) ++*k;
      b = 2;
    } else return 0;
    c = -(int64_t)n * *k;
  }
  // b^c, which 128 factors or more take past 128 bits unless b is 1
  for (c = c < 128 ? c : 128; c && !(high(p, b) >> 64); c--) p *= b;
  return c ? 0 : p;
}

/* Whether r, the rounding of (1 + x)^n, differs from it. 1 + x is
   N 10^E, and its power p 10^(n (E + k)) as power gives them. The
   result is exact when its significand, without trailing zeros, is
   p, which also rejects the powers that do not fit in a decade, the
   overflows, the underflows and the subnormals that lost digits. */
static int inexact_power(uint64_t x, int32_t n, da r) {
  uint64_t s;
  int E, k;
  if (r.r - 1 >= DA_R_INFINITY - 1) return 1;
  split(r.r, &s);
  for (; s % 10 == 0;) s /= 10;
  return power(one_plus(x, &E), n, &k) != s;
}

/* Whether (1 + r)^n differs from 1 + x, for a finite x above -1
   other than a zero and r the rounding of (1 + x)^(1/n) - 1: a zero
   and -1 always do, and x itself unless n is 1. Otherwise 1 + r is
   N 10^E, its power p 10^(n (E + k)) as power gives them, and 1 + x
   is Nx 10^Ex: p must be Nx, and the exponents equal.
   What one_plus and power leave out is never exact. For n = 2 or
   more, x = (1 + r)^n - 1 is |r| or more in magnitude. When r has
   f digits after the point, x has n f, the last one being that of
   r^n, and no more than 17 in all: (n - 1) f is 16 at most, so that
   N is below 10^17 and Nx below 10^33. When r is an integer, so are
   S = 1 + r and x = S^n - 1, and the factors 5 of x are those of n
   and of one of S - 1, S + 1 and S^2 + 1, which x could not hold 22
   times in 17 digits unless n is 2 or 4; for these, r and r + 2, or
   S - 1 and S + 1, would be next to multiples of 5^22 and of 2^20,
   and a search of the few such S found none: the most zeros that x
   ends with is 18, for the square of 12519836425781249 less 1. For
   a negative n, 1 + r and 1 + x are each a power of 2 or 5 times a
   power of ten, and no such power is within DECADE_HI of 10^18 or of
   a larger power of ten, or ends in 1 as 1 plus a multiple of ten
   does. */
static int inexact_rate(uint64_t x, int32_t n, da r) {
  uint64_t pr = r.r & ~SIGN_MASK;
  int E, Ex, k;
  if (r.r == x) return n != 1;
  if (pr - 1 >= DA_R_INFINITY - 1 | r.r == MINUS_ONE) return 1;
  ulll Nx = one_plus(x, &Ex), p = power(one_plus(r.r, &E), n, &k);
  return !p | p != Nx | (int64_t)n * (E + k) != Ex;
}
#endif

/* (1 + x)^n: 1 when n is 0 or x is a zero, NaN included; x when it is
   NaN; NaN below -1; for -1, +0 when n is positive and +inf
   otherwise, and the reverse for +inf. Otherwise y = n log10(1 + x)
   in Q64 gives 10^y, or its overflow or underflow. */
da da_compound(da dx, int32_t n) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK;
  if (!n | pos - 1 >= DA_R_INFINITY - 1 | x >= MINUS_ONE)
    return !n | !pos ? (da){DA_R(1, 0)}
         : pos > DA_R_INFINITY ? dx
         : x != MINUS_ONE & x != DA_R_INFINITY ? (da){DA_R_NAN}
         : (n > 0) == (x == DA_R_INFINITY) ? (da){DA_R_INFINITY} : (da){0};
  ulll V, L = log10_1p(x, pos, &V);
  uint64_t minus = L >> 127, an = n < 0 ? -(int64_t)n : n;
  // n log10(1 + x), its magnitude a unit of Q64 above its truncation
  ulll y = negate(high(negate(L, minus), an << 9) + 1, minus ^ (n < 0));
  if (y + (Y_UNDER - 1) >= Y_OVER + (Y_UNDER - 1)) {
    INEXACT(1);
    return y >> 127 ? (da){0} : (da){DA_R_INFINITY};
  }
  da r = exp10_scaled(y << 55);
  INEXACT(inexact_power(x, n, r));
  return r;
}

/* The high 128 bits of the 256 of a b, 3 units below at most. */
static ulll high2(ulll a, ulll b) {
  return high(a, b >> 64)
       + ((ulll)(uint64_t)b * (uint64_t)(a >> 64) >> 64);
}

/* m 10^e in Q119, shifted right by q bits: the product of m by 10^e
   from the table when e is -17 or less, 0 from -43 down, and
   otherwise that of m by 10^-17, shifted, times 10^(e+17), which
   must then fit. */
static inline ulll scale(uint64_t m, int e, int q) {
  int t = -17 - e;
  const uint64_t *c = NEG_POWERS[t < 0 ? 0 : t < 26 ? t : 26];
  ulll a = high((ulll)c[0] << 64 | c[1], m) >> q;
  return t < 0 ? a * da_powers[-t] : a;
}

#ifdef DA_INEXACT
/* m without its factors q, their number added to *v. */
static uint64_t factors(uint64_t m, uint64_t q, int64_t *v) {
  for (; m % q == 0; m /= q) ++*v;
  return m;
}

/* Whether r, the rounding of x^(N/D), or of x^(-N/D) when minus is
   1, differs from it, for x = sd 10^e other than 1 and r positive.
   x^(N/D) is r when x^N is r^D or its inverse, that is when N times
   the exponent of each prime in x is ± D times its exponent in r:
   those of 2 and 5 are compared as products, and what is left of the
   significands, A and B, as A^N = B^D, by Euclid's algorithm on the
   exponents, A^(N-D) being (B/A)^D and (A/B)^N being B^(D-N). */
static int inexact_ratio(uint64_t sd, int e, uint64_t N, uint64_t D,
                         uint64_t minus, da r) {
  uint64_t sr;
  if (r.r - 1 >= DA_R_INFINITY - 1) return 1;
  int64_t x2 = e, x5 = e, r2 = split(r.r, &sr), r5 = r2;
  uint64_t A = factors(factors(sd, 2, &x2), 5, &x5),
           B = factors(factors(sr, 2, &r2), 5, &r5);
  if (minus) r2 = -r2, r5 = -r5;
  if ((ulll)N * (ulll)x2 != (ulll)D * (ulll)r2
      | (ulll)N * (ulll)x5 != (ulll)D * (ulll)r5)
    return 1;
  while (A != 1 & B != 1 & !minus)
    if (N >= D) {
      if (B % A) return 1;
      B /= A;
      N -= D;
    } else {
      if (A % B) return 1;
      A /= B;
      D -= N;
    }
  return B != 1 | A != 1 & N != 0;
}

/* Whether r, the rounding of x^y, differs from it, for x = sd 10^e
   other than 1 and y = ± sy 10^ey, minus telling its sign: y is
   ± N / D, D a power of ten. Without its trailing zeros, sy is N
   when ey is 0 or more, and N is below 2^64 when the result is
   finite, which inexact_ratio checks first; from 10^-20 down, D
   exceeds the exponents that a prime may have in x and in A, and
   x^y is irrational. */
static int inexact_powr(uint64_t sd, int e, uint64_t sy, int ey,
                        uint64_t minus, da r) {
  uint64_t N = sy, D = 1;
  for (; N % 10 == 0; ey++) N /= 10;
  if (ey < -19) return 1;
  if (ey < 0) D = da_powers[-ey]; else N *= da_powers[ey];
  return inexact_ratio(sd, e, N, D, minus, r);
}
#endif

/* x^y for x >= 0, IEEE 754's powr, the power of ten of y log10 x:
   the first of x and y that is NaN; NaN for a negative x, for a
   product of a zero and an infinity, the logarithm being zero for
   1 and infinite for a zero and +inf, and otherwise 1 when y is a
   zero, and +inf or +0 when the product is +inf or -inf. For finite
   operands, y nonzero, t = |y log10 x| in Q69 is the high half of a
   product. Below 4003.2, y is in Q115, from 10^-17 times a few
   decades at most, and the logarithm in Q82. From there on, t
   exceeds the thresholds unless x is in the zone of 1, where the
   logarithm is |x - 1| V / 2, |x - 1| being sa 10^-16 for an
   integer sa below 2^51: y 10^-16 is in Q119, 512 or more counting
   as 512, and sa V / 2 in Q78. */
da da_powr(da dx, da dy) {
  uint64_t x = dx.r, y = dy.r, py = y & ~SIGN_MASK;
  if (x - 1 >= DA_R_INFINITY - 1 | py - 1 >= DA_R_INFINITY - 1) {
    uint64_t px = x & ~SIGN_MASK;
    if (px > DA_R_INFINITY) return dx;
    if (py > DA_R_INFINITY) return dy;
    if (x > SIGN_MASK
        | (py ? x == DA_R(1, 0) : px - 1 >= DA_R_INFINITY - 1))
      return (da){DA_R_NAN};
    return !py ? (da){DA_R(1, 0)}
         : (px < DA_R(1, 0)) == (y != py) ? (da){DA_R_INFINITY} : (da){0};
  }
  uint64_t sd, sy, below;
  int e = split(x, &sd), ey = split(py, &sy);
  for (; sd < DECADE_LO; e--) sd *= 10; // a subnormal x
  ulll a, d, W, base = zone(sd, 0, e, &a, &d, &below),
       rho = ratio(a, d, &W), L = base + negate(rho >> 8, below), Y, G;
  uint64_t minus = L >> 127;
  if (ey < -12) {
    Y = scale(sy, ey, 4);
    G = negate(L, minus) >> 37;
  } else {
    ulll V = W + negate(rho << 1, !below);
    Y = ey < 3 ? scale(sy, ey - 16, 0) : ~(ulll)0;
    G = base < 2 ? high(V, (below ? E16 - sd : sd - E16) << 13)
                 : ~(ulll)0 >> 1;
  }
  ulll t = high2(Y, G) + 10; // centred
  minus ^= y >> 63;
  if (t >= (minus ? Y_UNDER : Y_OVER) << 5) {
    INEXACT(1);
    return minus ? (da){0} : (da){DA_R_INFINITY};
  }
  da r = exp10_scaled(negate(t, minus) << 50);
  INEXACT(L && inexact_powr(sd, e, sy, ey, y >> 63, r));
  return r;
}

/* M / an for M below 2^127, less than 2^32.7 units below it, from
   R = (2^64 - 1) / an, which is below 2^64 / an by 2 at most: the
   high half of M R is below M / an by 2^64.2 at most, and the
   remainder, below 2^95.2, gives the rest within 2^32.7 units. */
static inline ulll quotient(ulll M, uint64_t an, uint64_t R) {
  ulll q = high(M, R), rem = M - q * an;
  return q + ((ulll)(uint64_t)(rem >> 32) * R >> 32);
}

/* The n-th root of x, IEEE 754's rootn: NaN when n is 0, x when it
   is NaN, and NaN for a negative x, -0 excepted, when n is even; for
   a zero x a zero when n is positive and an infinity otherwise, the
   reverse for an infinite x, with the sign of x when n is odd and +
   otherwise. A negative x and an odd n give the opposite of the root
   of -x. Otherwise t = log10(x) / n in Q119 gives 10^t, or its
   overflow or underflow, which only n = -1 reaches, the magnitude of
   the logarithm being divided through the reciprocal of |n|. */
da da_rootn(da dx, int32_t n) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK,
           sign = x & (uint64_t)n << 63; // that of x when n is odd
  if (pos - 1 >= DA_R_INFINITY - 1 | !n | x != pos + sign)
    return pos > DA_R_INFINITY ? dx
         : !n | x != pos + sign & pos != 0 ? (da){DA_R_NAN}
         : (da){((pos == 0) == (n < 0) ? DA_R_INFINITY : 0) | sign};
  uint64_t sd, an = n < 0 ? -(uint64_t)n : (uint64_t)n,
           R = UINT64_MAX / an;
  int e = split(pos, &sd);
  for (; sd < DECADE_LO; e--) sd *= 10; // a subnormal x
  ulll L = log10_sum(sd, 0, e);
  uint64_t minus = L >> 127;
  ulll q = quotient(negate(L, minus), an, R);
  minus ^= n < 0;
  if (q >= (minus ? Y_UNDER : Y_OVER) << 55) {
    INEXACT(1);
    return (da){(minus ? 0 : DA_R_INFINITY) | sign};
  }
  da r = exp10_scaled(negate(q, minus));
  INEXACT(L && inexact_ratio(sd, e, 1, an, n < 0, r));
  return (da){r.r | sign};
}

// 10^19 2^64 and 10^35 2^9, both exact
#define TEN19 ((ulll)UINT64_C(10000000000000000000) << 64)
#define TEN35 \
  ((ulll)UINT64_C(2775557561562891351) << 64 \
   | UINT64_C(1089818333265526784))

/* (1 + x)^(1/n) - 1, 10^u - 1 for u = log10(1 + x) / n: x when it is
   NaN, NaN below -1; for a zero x the zero of the sign of x / n, or
   NaN when n is 0; for -1, -1 when n is positive and +inf when it is
   negative, the reverse for +inf, and when n is 0 its limit as n goes
   to +0, +inf for a positive x and -1 for a negative one. Otherwise
   |u| in Q119 is the quotient q of the magnitude of the logarithm by
   |n|. From 1/32 on, it gives 10^u - 1 as for 10^x - 1. Below, the
   result is 10 u E for E = (10^u - 1) / (10 u), which takes |u| in
   Q68 from q, and u is needed to more bits than q has: it is
   Q 2^-64 10^(exp-142) next to 1, Q being the quotient of M by |n|,
   where M 2^-64 is the significand of x times V / 2 as for
   log10(1 + x), with the exponent exp of x, and Q 2^-119 elsewhere,
   where the logarithm is 0.0454 or more, both after a second
   correction by the remainder, which leaves Q 3 units below at most.
   Q E times 10^19, or Q E 2^-119 times 10^35, is an integer m of 24
   to 35 digits unless x is subnormal, and the result is
   m 10^(exp-18-142), or m 10^-34, rounded by da_round_wide. The
   inexact flag is raised unless x is 1 + the result to the power
   n: inexact_rate. */
da da_rootnm1(da dx, int32_t n) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK, minus = x != pos;
  if (!n | pos - 1 >= DA_R_INFINITY - 1 | x >= MINUS_ONE)
    return pos > DA_R_INFINITY ? dx
         : x > MINUS_ONE | !n & !pos ? (da){DA_R_NAN}
         : !pos ? (da){x ^ (uint64_t)(n < 0) << 63}
         : minus == (n < 0) ? (da){DA_R_INFINITY} : (da){MINUS_ONE};
  uint64_t an = n < 0 ? -(uint64_t)n : (uint64_t)n,
           R = UINT64_MAX / an, sign = (minus ^ n < 0) << 63;
  ulll V, M = negate(log10_1p(x, pos, &V), minus),
       q = quotient(M, an, R), C = TEN35;
  int exp = 108;
  da r;
  if (q >= (ulll)1 << 114) {
    // from u = -17 down, which n from -7 to -1 reach, the result
    // rounds to -1, as it does for -17
    ulll low = (ulll)17 << 119;
    r = exp10m1_scaled(sign && q > low ? low : q, sign);
  } else {
    uint64_t a = q >> 51;
    if (V) {
      uint64_t sd;
      exp = split(pos, &sd) - EXP_MIN - 18;
      M = high(V, sd) >> 1;
      C = TEN19;
    }
    // u to the last bit of M: the quotient itself
#ifdef X86_64_DIVQ
    {
      // the high word first: its remainder is below |n|, so that the
      // quotient of the rest fits in 64 bits; that word is 2^32 or
      // more unless x is subnormal, failing Clang's 32-bit test
      uint64_t qh, ql, rem;
      X86_64_DIVQ(qh, rem, 0, M >> 64, an);
      X86_64_DIVQ(ql, rem, rem, M, an);
      q = (ulll)qh << 64 | ql;
    }
#else
    q = M / an;
#endif
#ifdef DA_INEXACT
    // da_round_wide raises the flag for the digits of m that it
    // drops, which tell nothing of the exact result
    int flag = da_inexact;
#endif
    r = da_round_wide(high2(high2(q, expm1_ratio(a, sign)), C), exp,
                      sign);
#ifdef DA_INEXACT
    da_inexact = flag;
#endif
  }
  INEXACT(inexact_rate(x, n, r));
  return r;
}
