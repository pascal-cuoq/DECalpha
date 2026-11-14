/* Ten to the x and the logarithm in base ten, in fixed point, and
   from them log10(1 + x) and (1 + x)^n.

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
   64x64->128 multiplication, shifted down to the Q of its
   destination. The constants are rounded to their Q and the shifts
   truncate. The polynomials have positive coefficients and an
   argument below one in Q64, so that a Horner step is an addition
   and the high word of a product.

   10^x. x is m 10^e. When it is 0.04 or more, x 10^17 is the integer
   m 10^(17+e), below 2^64 since 10^x is 0 or infinite from 143 on,
   and a division by the constant 10^17 gives the integer part and a
   remainder, of which F17 makes the fraction f in Q64. F17 is above
   10^-17, by 0.96 unit of its Q120: this excess makes up for the
   truncation of the product, half a unit of Q64 on average, when f
   is around 0.6 and 10^f next to 4, where the errors count most,
   and takes 0.0025 unit in the last place off the largest. Below
   0.04, x is m 10^-17-t, and f the product of m by the high word of
   10^-17-t in Q120, from the table of log10(1 + x) below: one
   product, where a division by 10^t would take longer, and f below
   2^-64, so 0, from t = 19 on, 10^x being then 1 within 1.3e-3 unit
   in the last place. For x below 0, -x is negated as the 128-bit
   integer n 2^64 + f: n is then the floor of x, and f is still
   between 0 and 1.
   With f = i/16 + d, the table has 10^(i/16 - 1), and (10^d - 1)/d
   is a polynomial of degree 7 in d, below 1/16: 10^(f-1) is
   V = P + P (10^d - 1), a fraction of the unit in Q64, of which
   10^17 or 10^16 times is the result in a decade, as a product
   whose high word is the significand and low word the fraction to
   round on. When the result is subnormal, a lower power of ten puts
   the same product in units of 10^-142. The errors on V are those
   of f, below 1.4 units of Q64, or 1.6 below 0.04, where V is 0.11
   at most, multiplied by V ln 10; of P, half a unit; of the
   polynomial, fitted for the least error of 10^d relative to 10^d,
   6e-19, which is that of V; of its evaluation in Q62, 1.1 units
   before the product by d, and of the truncations of the two
   products. When the significand is 10^17 V, V is below 0.4
   and they are within 5.6 units of Q64 together, 0.0303 unit in the
   last place; when it is 10^16 V, a unit of Q64 is a tenth of that. An
   integer x has an f and a d of 0, and V is then P[0], 0.1 within
   half a unit: the result is exact.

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
   with e at most -17, and the table of 10^e in Q184 gives x in
   binary within 2^-122, the one conversion from decimal to binary;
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
   0.4, and the unit centres it, at most 1.2 units below its value
   and 1.4 above. Past two thresholds on y, the result is the
   infinity of an overflow or the zero of an underflow; between them,
   it is 10^y as for 10^x, from y. For an exact y, the significand is
   within 5.1 units of Q64 on V below its value, 0.0277 unit in the
   last place, at the f of 0.599 where 10^x has its largest error,
   and within 0.0252 above it; an error of y adds at most 0.005 unit
   in the last place per unit of Q64, 0.007 at most, toward a smaller
   result when y is negative and |y| too large. Before its rounding,
   the result is within 0.035 unit in the last place of the exact
   value, and so exact when that is a DEC α value. The
   inexact flag, raised in the other cases, needs its own test, of
   1 + x as an integer times a power of ten: inexact_power.

   10^x is so within 0.531 unit in the last place of the exact value,
   log10 x within 0.511, log10(1 + x) within 0.501, and (1 + x)^n
   within 0.535. */
#include "da_internal.h"

/* Generated by gen_log.c: do not edit. */
#define F17 UINT64_C(13292279957849158730) // 10^-17 + 0.96 unit, Q120
// the least x such that 10^x rounds to infinity, and the
// least such that 10^-x rounds to zero
#define OVER UINT64_C(4624546259152595869)
#define UNDER UINT64_C(4625916121426954303)
// in Q64, the least y such that 10^y rounds to infinity, and
// the least such that 10^-y rounds to zero
#define Y_OVER ((ulll)128 << 64 | UINT64_C(11112452407259771794))
#define Y_UNDER ((ulll)142 << 64 | UINT64_C(5553023288523357133))

// 10^(i/16 - 1), Q64
static const uint64_t P[16] = {
  UINT64_C(1844674407370955162),
  UINT64_C(2130196773249681684),
  UINT64_C(2459912857592347133),
  UINT64_C(2840663051853607126),
  UINT64_C(3280346516853521691),
  UINT64_C(3788085061201260954),
  UINT64_C(4374412385146479779),
  UINT64_C(5051492615969598450),
  UINT64_C(5833372668713515885),
  UINT64_C(6736273667810235103),
  UINT64_C(7778927475525239208),
  UINT64_C(8982965308942392352),
  UINT64_C(10373366507857047692),
  UINT64_C(11978976763854315511),
  UINT64_C(13833106561912589467),
  UINT64_C(15974222249986187368),
};

// (10^d - 1) / d for d up to 1/16, Q62
static const uint64_t EXPM1[8] = {
  UINT64_C(97055885781815522),
  UINT64_C(313225474589554969),
  UINT64_C(954648671879934482),
  UINT64_C(2487462950108582480),
  UINT64_C(5401461031276336551),
  UINT64_C(9383298815643982009),
  UINT64_C(12225344693612310234),
  UINT64_C(10618799479599962669),
};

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

// 10^-17-j for j from 0 to 25, Q184, then 0
static const uint64_t NEG_POWERS[27][2] = {
  {UINT64_C(13292279957849158729), UINT64_C(702278666647013315)},
  {UINT64_C(1329227995784915872), UINT64_C(16672297533003297786)},
  {UINT64_C(132922799578491587), UINT64_C(5356578568042240102)},
  {UINT64_C(13292279957849158), UINT64_C(13448378708400910141)},
  {UINT64_C(1329227995784915), UINT64_C(16102233129807732307)},
  {UINT64_C(132922799578491), UINT64_C(10833595349835549039)},
  {UINT64_C(13292279957849), UINT64_C(2928033942354510065)},
  {UINT64_C(1329227995784), UINT64_C(16894873060574047461)},
  {UINT64_C(132922799578), UINT64_C(9068184935541225392)},
  {UINT64_C(13292279957), UINT64_C(15664213752521763832)},
  {UINT64_C(1329227995), UINT64_C(14479142226848862514)},
  {UINT64_C(132922799), UINT64_C(10671286259539662059)},
  {UINT64_C(13292279), UINT64_C(17669198292292562660)},
  {UINT64_C(1329227), UINT64_C(18368989495567852720)},
  {UINT64_C(132922), UINT64_C(14749619801153471403)},
  {UINT64_C(13292), UINT64_C(5164310794857257464)},
  {UINT64_C(1329), UINT64_C(4205779894227636070)},
  {UINT64_C(132), UINT64_C(17022647655761360061)},
  {UINT64_C(13), UINT64_C(5391613580318046329)},
  {UINT64_C(1), UINT64_C(6073184580144670118)},
  {UINT64_C(0), UINT64_C(2451992865385422173)},
  {UINT64_C(0), UINT64_C(245199286538542217)},
  {UINT64_C(0), UINT64_C(24519928653854222)},
  {UINT64_C(0), UINT64_C(2451992865385422)},
  {UINT64_C(0), UINT64_C(245199286538542)},
  {UINT64_C(0), UINT64_C(24519928653854)},
  {UINT64_C(0), UINT64_C(0)},
};

/* r[0] u^(n-1) + ... + r[n-2] u + r[n-1] with the Q of r, for u in
   Q64 */
static uint64_t horner(const uint64_t *r, int n, uint64_t u) {
  uint64_t p = r[0];
  for (int k = 1; k < n; k++) p = r[k] + ((ulll)u * p >> 64);
  return p;
}

/* 10^y for y = fixed 2^-64, a two's complement whose integer part n
   is from -143 to 128, and below the least y of an infinite result:
   y is n + f and the result V 10^(n+1) = V 10^k 10^(exp-142), k
   being 17 or 16 so that V 10^k is in a decade, or less when exp
   would be negative, which leaves a k of 0 for the least n, -143,
   where V is above 0.4999. */
static inline da exp10_fixed(ulll fixed) {
  int n = (int)(int64_t)(uint64_t)(fixed >> 64);
  uint64_t f = (uint64_t)fixed;
  uint64_t d = f << 4 >> 4, p = P[f >> 60];
  uint64_t q = (ulll)d * horner(EXPM1, 8, d) >> 60; // 10^d - 1, Q66
  ulll v = p + ((ulll)p * q >> 66); // up to 2^64, within the errors
  int k = 16 + (v < VLO), exp = n + 143 - k;
  if (exp < 0) {
    k += exp;
    exp = 0;
  }
  return nearest(v * da_powers[k], exp);
}

/* 10^x. Past the thresholds, the result is the infinity of an
   overflow or the zero of an underflow, inexact unless x is itself
   infinite, or x when it is NaN. Below them, x is the 128-bit fixed
   point of exp10_fixed. */
da da_exp10(da dx) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK;
  if (pos >= (x == pos ? OVER : UNDER)) {
    INEXACT(pos < DA_INFINITY.r);
    return pos > DA_INFINITY.r ? dx : x == pos ? DA_INFINITY : DA_ZERO;
  }
  uint64_t m, ip = 0;
  int t = -17 - split(pos, &m); // x is m 10^-17 10^-t
  if (t <= 0) {                 // 0.04 or more: t is -3 at least
    m *= da_powers[-t];
    ip = m / E17;
    m -= ip * E17;
  }
  INEXACT(m != 0);
  // below 0.04, the high word of 10^-17-t, Q120, 0 from t = 26 on
  uint64_t c = t > 0 ? NEG_POWERS[t < 26 ? t : 26][0] : F17;
  uint64_t f = (ulll)m * c >> 56;
  ulll fixed = (ulll)ip << 64 | f;
  if (x != pos) fixed = -fixed;
  return exp10_fixed(fixed);
}

// the least Q56 at or above DECADE_LO / p
#define DECADE(p) ((uint64_t)((((ulll)DECADE_LO << 56) + (p) - 1) / (p)))

/* The high 128 bits of the 192 of a b. */
static ulll high(ulll a, uint64_t b) {
  return (a >> 64) * b + ((ulll)(uint64_t)a * b >> 64);
}

/* -a when minus is 1, a when it is 0, without a branch. */
static ulll negate(ulll a, uint64_t minus) {
  return (a ^ -(ulll)minus) + minus;
}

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
  if (!base) exp = split(da_of_uint64_and_biased_exp(a, 125).r, &a)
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
#define MINUS_ONE (SIGN_MASK | DA_ONE.r)
#define TENTH UINT64_C(0x199999999999999a) // 2^64 / 10, rounded up

/* log10(1 + x) for a finite nonzero x above -1, in Q119, a two's
   complement whose least bit is set when 1 + x is not exactly the
   center of its zone, so that it is an integer only for a power of
   ten. Next to 1, *V is 2 W(z^2) / (2 + x) in Q128; elsewhere it is
   0. */
static ulll log10_1p(uint64_t x, uint64_t pos, ulll *V) {
  uint64_t sd, below = x != pos;
  int e = split(pos, &sd);
  ulll a, d, base = 0; // |z| = a / d, a and d in Q122
  if (pos < (below ? NEAR_LO : NEAR_HI)) {
    // z is x / (2 + x), x being ± sd 10^e, e -17 or less: |x| in
    // binary from the table of 10^e
    int j = e > -43 ? -17 - e : 26;
    a = high((ulll)NEG_POWERS[j][0] << 64 | NEG_POWERS[j][1],
             sd << 8) >> 6;
    d = ((ulll)1 << 123) + negate(a, below);
  } else {
    // 1 + x is (sd + phi 2^-64) 10^e, sd in a decade: phi is
    // 10^-e in Q64, or 1 from e = 18 on, which only sets a's last
    // bit, and z is (sd + phi - c) / (sd + phi + c)
    uint64_t phi = 0;
    if (e > 0)
      phi = e < 18 ? (ulll)da_powers[17 - e] * F17 >> 56 : 1;
    else {
      uint64_t t = da_powers[-e]; // e is -17 at least
      sd = below ? t - sd : t + sd;
      if (sd > DECADE_HI) {
        phi = sd % 10 * TENTH;
        sd /= 10;
        e++;
      } else if (sd < DECADE_LO) // x next to -1
        e = split(da_of_uint64_and_biased_exp(sd, e + 142).r, &sd);
    }
    int w = bit_width(sd);        // 52 to 56
    uint64_t top = sd >> (w - 3); // 4 to 7
    int i = 4 * w + (int)top - 215;
    ulll s = (ulll)sd << 64 | phi,
         c = (ulll)(i == ZONE_E16 ? E16 : (2 * top + 1) << (w - 4))
             << 64;
    below = s < c;
    a = negate(s - c, below) << (58 - w);
    d = (s + c) << (58 - w);
    base = ((ulll)(e + 16) << 119) + ((ulll)T[i] << 56) + (ulll)TL[i]
         | a != 0;
  }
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
  ulll W = ATANH0 + ((ulll)u * p >> 9);
  ulll rho = high(W, z >> 64)
           + ((ulll)(uint64_t)(W >> 64) * (uint64_t)z >> 64); // Q127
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
  da r = exp10_fixed(y);
  INEXACT(inexact_power(x, pos, n, r));
  return r;
}
