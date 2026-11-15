/* Ten to the x and the logarithm in base ten, in fixed point, and
   from them 10^x - 1, log10(1 + x), (1 + x)^n and x^y.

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

   log10 x. x is sd 10^e, the sd of a subnormal x being first scaled
   to a decade, and the result is e + 16 + log10(sd / 10^16). The
   width of sd in bits and its next two bits give its zone, a quarter
   of an octave, of which c is the middle, but for the zone of 10^16,
   where c is 10^16. With z = (sd - c) / (sd + c), below 0.0593,
     log10(sd / c) = 2 / ln 10 atanh z = z W(z^2)
   where W is a polynomial of degree 5 in z^2, and the table T has
   log10(c / 10^16), 0 for the zone of 10^16. sd + c fills one binade,
   that of the width of sd plus one, so that one 128-bit division
   gives its inverse to 63 bits at least, of which the product by
   |sd - c| is z, exact but for the error of the inverse.
   The sum e + 16 + T ± z W is taken in Q64. Its magnitude is 0.0454
   at least unless e + 16 and T are both 0: the logarithms of the
   ends of the zone of 10^16 are -0.0454 and 0.0515. It is then
   scaled by 10^14 to 10^17, the power of ten that puts it in a
   decade, chosen by comparisons, and rounded. The errors are those
   of T, a unit of Q64, and of z W, where z is below 0.06: with the
   truncations, and T as it is, 1.85 units of Q64 at most, or 0.01002
   unit in the last place when the scaling is by 10^17, and less
   otherwise.
   When e + 16 and T are both 0, x is in the zone around 1, the
   result is ± z W alone, and may be as small as 4.3e-17: |sd - c|
   is then scaled to a decade, exactly, before the product, so that
   the result is the product of a significand by the inverse and W,
   between 0.16 and 1.84, with the decimal exponent of |sd - c|. The
   errors are 2^-63 for the inverse, 7e-20 for W and 1.5 unit of
   Q64 on its 0.87, in relative terms, 2.7e-19 together or 0.011
   unit in the last place at worst, and as much for the truncations
   of the product. The truncations all make the result smaller, by
   0.0137 unit in the last place at most: the constant term of W is
   2 units of Q64 above its fit, 0.005 unit in the last place of a
   result at the top of a decade, which leaves the result within
   0.0091 of the exact one before its rounding.

   log10(1 + x) and (1 + x)^n. (1 + x)^n is 10^y for
   y = n log10(1 + x), and n multiplies the error of the logarithm:
   for y to be within 2^-63, 0.01 unit in the last place of 10^y,
   with |y| up to 143 for a finite nonzero result, the logarithm must
   be within 2^-70.2 of its value or, n having 32 bits, within 2^-94.
   The kernel of log10 x is extended for this, and works on 1 + x
   without rounding it, which log10(1 + x) needs as well next to 0.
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
   log10(1 + x) is rounded from the sum as log10 x, but from its 119
   bits of fraction, and is so within 10^-6 unit in the last place of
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

   10^x is so within 0.501 unit in the last place of the exact value,
   10^x - 1 within 0.503, log10 x within 0.511, log10(1 + x) within
   0.501, (1 + x)^n within 0.508 and x^y within 0.507. */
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

// 2 / ln 10 atanh(z) / z in z^2, z up to 0.0592, Q64, the
// constant term 2 units above
static const uint64_t ATANH[6] = {
  UINT64_C(1469653432702205279),
  UINT64_C(1780241519058526166),
  UINT64_C(2288948425599829875),
  UINT64_C(3204527664039882903),
  UINT64_C(5340879440195737274),
  UINT64_C(16022638320587141526),
};

// the same to degree 6, its terms of degree 1 to 6 in Q65 and
// its constant term in Q128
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

/* (10^d - 1) / (10 d) less its constant term, times u, in Q133, for
   u = d + 1/32 in Q68. */
static ulll expm1_tail(uint64_t u) {
  return (ulll)u * horner(EXPM1, 8, u >> 4);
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
  uint64_t t = (uint64_t)(expm1_tail(u) >> 64); // Q69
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
    INEXACT(pos < DA_INFINITY.r);
    return pos > DA_INFINITY.r ? dx : x == pos ? DA_INFINITY : DA_ZERO;
  }
  ulll a = magnitude(pos);
  return exp10_scaled(negate(a, x != pos));
}

#define MINUS_ONE (SIGN_MASK | DA_ONE.r)
// 1/32 and 17
#define SMALL WRAP(UINT64_C(31250000000000000), 124).r
#define SEVENTEEN WRAP(UINT64_C(17000000000000000), 127).r

/* 10^x - 1: x for a zero and NaN, +inf for +inf and -1 for -inf.
   Below 1/32 in magnitude, x is sd 10^(exp-142) and the result
   sd 10 E 10^(exp-142) for E = (10^x - 1) / (10 x): M 10^(exp+1-142)
   for M = sd E, or 10 M 10^(exp-142) when M is below the decade.
   Elsewhere it is the infinity of an overflow from the threshold of
   10^x on, -1 from -17 down, and otherwise V 10^(n+1) - 1 as
   exp10_fixed gives them: for a positive x, V 10^k 10^(exp-142) as
   for 10^x, less 1, which is 10^j units for j = k - n - 1, and for a
   negative x, 10^16 - V 10^(n+17) units of 10^-16, the difference
   being multiplied by ten when it is below the decade. */
da da_exp10m1(da dx) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK, sd;
  if (pos - 1 >= DA_INFINITY.r - 1)
    return x == (SIGN_MASK | DA_INFINITY.r) ? (da){MINUS_ONE} : dx;
  if (pos < SMALL) {
    int exp = split(pos, &sd) - EXP_MIN, j = 142 - 17 - exp;
    const uint64_t *c = NEG_POWERS[j < 26 ? j : 26];
    ulll b = high((ulll)c[0] << 64 | c[1], sd << 7); // |x|, Q126
    uint64_t a = (uint64_t)(b + ((ulll)1 << 57) >> 58);  // Q68
    ulll E = EXPM1_0 + (expm1_tail(x == pos ? HALF + a : HALF - a) >> 5);
    ulll M = high(E, sd);
    int k = M >> 64 < DECADE_LO;
    INEXACT(1);
    return (da){nearest(M * da_powers[k], exp + 1 - k).r | x - pos};
  }
  if (pos >= (x == pos ? OVER : SEVENTEEN)) {
    INEXACT(1);
    return x == pos ? DA_INFINITY : (da){MINUS_ONE};
  }
  ulll a = magnitude(pos), v, N;
  int n, k, exp = 126;
  v = exp10_fixed(negate(a, x != pos), &n);
  if (x == pos) {
    INEXACT(n > 16);
    k = 16 + (v < (ulll)VLO << 63);
    exp = n + 143 - k;
    int j = k - n - 1;
    N = high(v, 2 * da_powers[k])
      - (j >= 0 ? (ulll)da_powers[j] << 64 : neg_power(-j));
  } else
    N = ((ulll)E16 << 64) - high(v, 2 * da_powers[n + 17]);
  k = N >> 64 < DECADE_LO;
  return (da){nearest(N * da_powers[k], exp - k).r | x - pos};
}

// the least Q56 at or above DECADE_LO / p
#define DECADE(p) ((uint64_t)((((ulll)DECADE_LO << 56) + (p) - 1) / (p)))

/* ± M 2^-(64+q) 10^(exp-142), M being the magnitude of a logarithm,
   rounded as M 10^k 2^-q with the exponent exp - k, k from 14 to 17
   so that the product is in a decade; the k of an M of 0 is 17. */
static inline da round_log(ulll M, int q, uint64_t minus, int exp) {
  uint64_t h = M >> (8 + q); // Q56
  int k = 14 + (h < DECADE(E14)) + (h < DECADE(E15))
        + (h < DECADE(E16));
  uint64_t p = da_powers[k], low = (uint64_t)M & ((UINT64_C(1) << q) - 1);
  ulll n = (M >> q) * p + ((ulll)low * p >> q);
  return (da){nearest(n, exp - k).r | minus << 63};
}

/* log10 x: -inf for a zero, NaN for a negative x, x for +inf and NaN.
   Otherwise the result is ± M 2^-64 10^(exp-142), rounded as M 10^k
   with the exponent exp - k. M is the magnitude of the sum in Q64
   and exp is 142; or, when the sum is z W alone, M is the z W of
   |sd - c| scaled to a decade, and exp makes up for the scaling.
   A |sd - c| of 0 stays 0, with an exp of 17, and the k of an M of
   0 is 17: the log10 of 1 is +0. */
da da_log10(da dx) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK;
  if (x - 1 >= DA_INFINITY.r - 1)
    return !pos ? DA_MINUS_INFINITY
         : x == pos | pos > DA_INFINITY.r ? dx : DA_NAN;
  uint64_t sd;
  int e = split(x, &sd);
  for (; sd < DECADE_LO; e--) sd *= 10; // a subnormal x
  INEXACT(sd != E16);
  int w = bit_width(sd);        // 52 to 56
  uint64_t top = sd >> (w - 3); // 4 to 7
  int i = 4 * w + (int)top - 215, exp = 142;
  uint64_t c = i == ZONE_E16 ? E16 : (2 * top + 1) << (w - 4);
  uint64_t below = sd < c, a = below ? c - sd : sd - c;
  // 2^(64+w) / (sd + c), sd + c being between 2^w and 2^(w+1), so
  // that the quotient fits in 64 bits, and |sd - c| 2^(62-w), below
  // 2^59, or 2^64 once scaled to a decade
  uint64_t inv;
#ifdef X86_64_DIVQ
  uint64_t rem;
  X86_64_DIVQ(inv, rem, UINT64_C(1) << w, 0, sd + c);
#else
  inv = ((ulll)(UINT64_C(1) << w) << 64) / (sd + c);
#endif
  uint64_t z = (ulll)(a << (62 - w)) * inv >> 58; // Q68
  uint64_t W = horner(ATANH, 6, (ulll)z * z >> 72);
  ulll base = ((ulll)(e + 16) << 64) + 2 * (ulll)T[i];
  if (!base) exp = split(da_of_uint64_and_biased_exp(a, 125, 0).r, &a)
                 + 159;
  ulll rho = high((ulll)(a << (62 - w)) * inv, W) >> 62; // z W, Q64
  ulll r = base + negate(rho, below);
  uint64_t minus = r >> 127;
  return round_log(negate(r, minus), 0, minus, exp);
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
static inline ulll ratio(ulll a, ulll d, ulll *W) {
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

/* log10(1 + x) for a finite nonzero x above -1, in Q119, a two's
   complement whose least bit is set when 1 + x is not exactly the
   center of its zone, so that it is an integer only for a power of
   ten. Next to 1, *V is 2 W(z^2) / (2 + x) in Q128; elsewhere it is
   0. */
static ulll log10_1p(uint64_t x, uint64_t pos, ulll *V) {
  uint64_t sd, below = x != pos;
  int e = split(pos, &sd);
  ulll a, d, W, base = 0; // |z| = a / d, a and d in Q122
  if (pos < (below ? NEAR_LO : NEAR_HI)) {
    // z is x / (2 + x), x being ± sd 10^e, e -17 or less: |x| in
    // binary from the table of 10^e
    int j = e > -43 ? -17 - e : 26;
    a = high((ulll)NEG_POWERS[j][0] << 64 | NEG_POWERS[j][1],
             sd << 8) >> 5;
    d = ((ulll)1 << 123) + negate(a, below);
  } else {
    // 1 + x is (sd + phi 2^-64) 10^e, sd in a decade: phi is
    // 10^-e in Q64, or 1 from e = 18 on, which only sets a's last
    // bit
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
    base = zone(sd, phi, e, &a, &d, &below);
  }
  ulll rho = ratio(a, d, &W);
  *V = base ? 0 : W + negate(rho << 1, !below);
  return base + negate(rho >> 8, below);
}

/* log10(1 + x): x for a zero, -inf for -1, NaN below -1, x for +inf
   and NaN. Next to 1, the result is ± M 2^-64 10^(exp-142), M being
   sd W / (2 + x), between 0.4 and 0.46 times the significand sd of x,
   with x's exponent exp: when exp is 0, M is below the decade and
   rounded as it is. Elsewhere it is rounded as a log10. */
da da_log10p1(da dx) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK;
  if (pos - 1 >= DA_INFINITY.r - 1 | x >= MINUS_ONE)
    return x == MINUS_ONE ? DA_MINUS_INFINITY
         : x == pos | pos - 1 >= DA_INFINITY.r ? dx : DA_NAN;
  ulll V, L = log10_1p(x, pos, &V);
  if (V) {
    uint64_t sd;
    int exp = split(pos, &sd) - EXP_MIN;
    ulll M = high(V, sd) >> 1;
    int k = M >> 64 < DECADE_LO & exp > 0;
    INEXACT(1);
    return (da){nearest(M * da_powers[k], exp - k).r | x - pos};
  }
  INEXACT(L << 9 != 0);
  uint64_t minus = L >> 127;
  return round_log(negate(L, minus), 55, minus, 142);
}

/* x times ln 10: the constant is 2.302585092994045684, 7.8e-21 below
   ln 10 in relative terms, 0.0003 ULP of a result at the top of a
   decade and less elsewhere. It is also 4 times an integer above
   DECADE_HI with no factor 2 or 5, so the product by any nonzero
   finite da conveniently raises the inexact flag. */
da da_ln_of_log10(da x) {
  return da_mul_int64(x, 2302585092994045684, -18);
}

#ifdef DA_INEXACT
#define POW5_27 UINT64_C(7450580596923828125) // the largest in 64 bits

/* Whether r, the rounding of (1 + x)^n, differs from it. 1 + x is
   N 10^E, N without trailing zeros, and its power is decimal when n
   is positive, N^n 10^(nE), and for a negative n only when N is 2^a
   or 5^b, 5^(a|n|) or 2^(b|n|) times a power of ten. The result is
   exact when its significand, without trailing zeros, is that power,
   which also rejects the powers that do not fit in a decade, the
   overflows, the underflows and the subnormals that lost digits. An
   N above 5^27 is too large for either. */
static int inexact_power(uint64_t x, uint64_t pos, int32_t n, da r) {
  uint64_t m, b, s, c = n;
  int e = split(pos, &m);
  for (; m % 10 == 0; e++) m /= 10;
  if (e < -18 | e > 18) return 1; // N above 9.9e18, beyond 5^27
  ulll N = e < 0 ? da_powers[-e] + (x == pos ? m : -m)
                 : (ulll)m * da_powers[e] + 1;
  if (N > POW5_27) return 1;
  for (b = N; b % 10 == 0;) b /= 10;
  if (n < 0) {
    c = -(int64_t)n;
    if (!(b & b - 1)) {
      c *= bit_width(b) - 1;
      b = 5;
    } else if (POW5_27 % b == 0) {
      for (s = c, c = 0; b > 1; b /= 5) c += s;
      b = 2;
    } else return 1;
  }
  ulll p = 1; // b^c, c being 56 at most, or too large
  for (c = c < 56 ? c : 56; c && p <= DECADE_HI; c--) p *= b;
  if (r.r - 1 >= DA_INFINITY.r - 1) return 1;
  split(r.r, &s);
  for (; s % 10 == 0;) s /= 10;
  return p != s;
}
#endif

/* (1 + x)^n: 1 when n is 0 or x is a zero, NaN included; x when it is
   NaN; NaN below -1; for -1, +0 when n is positive and +inf
   otherwise, and the reverse for +inf. Otherwise y = n log10(1 + x)
   in Q64 gives 10^y, or its overflow or underflow. */
da da_compound(da dx, int32_t n) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK;
  if (!n | pos - 1 >= DA_INFINITY.r - 1 | x >= MINUS_ONE)
    return !n | !pos ? DA_ONE
         : pos > DA_INFINITY.r ? dx
         : x != MINUS_ONE & x != DA_INFINITY.r ? DA_NAN
         : (n > 0) == (x == DA_INFINITY.r) ? DA_INFINITY : DA_ZERO;
  ulll V, L = log10_1p(x, pos, &V);
  uint64_t minus = L >> 127, an = n < 0 ? -(int64_t)n : n;
  // n log10(1 + x), its magnitude a unit of Q64 above its truncation
  ulll y = negate(high(negate(L, minus), an << 9) + 1, minus ^ (n < 0));
  if (y + (Y_UNDER - 1) >= Y_OVER + (Y_UNDER - 1)) {
    INEXACT(1);
    return y >> 127 ? DA_ZERO : DA_INFINITY;
  }
  da r = exp10_scaled(y << 55);
  INEXACT(inexact_power(x, pos, n, r));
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

/* Whether r, the rounding of x^y, differs from it, for x = sd 10^e
   other than 1 and y = ± sy 10^ey, minus telling its sign. y is
   ± N / D, D a power of ten, and x^y is r when x^N is r^D or its
   inverse, that is when N times the exponent of each prime in x is
   ± D times its exponent in r: those of 2 and 5 are compared as
   products, and what is left of the significands, A and B, as
   A^N = B^D, by Euclid's algorithm on the exponents, A^(N-D) being
   (B/A)^D and (A/B)^N being B^(D-N). Without its trailing zeros, sy
   is N when ey is 0 or more, and N is below 2^64, the result being
   finite; from 10^-20 down, D exceeds the exponents that a prime may
   have in x and in A, and x^y is irrational. */
static int inexact_powr(uint64_t sd, int e, uint64_t sy, int ey,
                        uint64_t minus, da r) {
  uint64_t sr, N = sy, D = 1;
  if (r.r - 1 >= DA_INFINITY.r - 1) return 1;
  for (; N % 10 == 0; ey++) N /= 10;
  if (ey < -19) return 1;
  if (ey < 0) D = da_powers[-ey]; else N *= da_powers[ey];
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
  if (x - 1 >= DA_INFINITY.r - 1 | py - 1 >= DA_INFINITY.r - 1) {
    uint64_t px = x & ~SIGN_MASK;
    if (px > DA_INFINITY.r) return dx;
    if (py > DA_INFINITY.r) return dy;
    if (x > SIGN_MASK
        | (py ? x == DA_ONE.r : px - 1 >= DA_INFINITY.r - 1))
      return DA_NAN;
    return !py ? DA_ONE
         : (px < DA_ONE.r) == (y != py) ? DA_INFINITY : DA_ZERO;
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
    return minus ? DA_ZERO : DA_INFINITY;
  }
  da r = exp10_scaled(negate(t, minus) << 50);
  INEXACT(L && inexact_powr(sd, e, sy, ey, y >> 63, r));
  return r;
}
