/* Sine, cosine and tangent of angles in degrees, in fixed point, and
   the arctangent, the arcsine and the arccosine, at the end.

   Degrees make the reduction of the argument exact. The remainder of
   x by 360 is one 64-bit remainder of the significand, scaled so that
   360 is an integer: for decimal exponents of 3 and more, 10^e is 280
   modulo 360, so that every value of magnitude 4e18 or more is a
   multiple of 40 degrees and its remainder is 40 (7 sd mod 9). The
   folds 360 - x, 180 - x and 90 - x are then subtractions of integers
   in femtodegrees, units of 1e-15 degrees, exact because the result is
   below x. The kernels take 0 to 45 degrees.

   The kernels work in fixed point. A Qn integer stands for its
   quotient by 2^n, the n of each quantity being, mostly, the one that
   fills 64 bits with its largest value: sums are exact, and each
   product is one 64x64->128 multiplication, shifted down to the Q of
   its destination. The constants are rounded to their Q and the shifts
   truncate, by less than a unit of the destination.

   From 4.0032 degrees, the start of a decade, to 45, the table has
   sin t and cos t for t at every 2^52 femtodegrees, 4.5036 degrees,
   less an offset: the high bits of r plus the offset are the index
   of t, a shift, and the low bits are d = r - t, below 4.5036
   degrees, in the range of the polynomials below. Then
     sin r = S + C sin d - S (1 - cos d),
     cos r = C - S sin d - C (1 - cos d),
   one function of (a, b) = (S, C) or (C, S) and of the sign of its
   middle term. sin d is taken in Q67 and 1 - cos d in Q72, the sum in
   Q128, exact, then truncated to Q64, a fraction V of the unit: the
   result is V 10^17 or V 10^16, whichever has its integer part in a
   decade, a product whose high word is the significand and low word
   the fraction to round on. The truncations to Q67 and Q72, the 0.1
   unit of the polynomial of 1 - cos d and the truncation of the sum
   leave V between 1.2 units of Q64 below and 0.3 above what the
   table makes it. A unit of Q64 is 0.0054 unit in the last place of
   the sine in its lowest decade, from sin 4 to 0.4, and a tenth of
   that elsewhere: so S is the sine plus 0.44 unit, the middle of
   these, and the offset, 0.5004 degrees, is the one that puts the
   five sines below 0.4, so raised, within 0.05 unit of a Q64, of
   the 100000 least that keep 4.0032 degrees in the first slice. V
   is there within 0.73 unit of the exact value, 0.0040 unit in the
   last place; elsewhere, with S and C half a unit from what they
   stand for, within 1.7 units.

   Below 4.0032 degrees, sin r = r K (1 - g(θ²)) with θ = r K, K being
   π/180, and g(θ²) = 1 - sin θ/θ, below 8.2e-4: the product is taken
   on the significand of r, exact, and carries the decimal exponent of
   r, which keeps the relative precision and covers the subnormal
   arguments and results, including sin(1e-142) = 0. The only errors
   are those of K (1 - g), a Q69 fraction, in which the one of g is
   negligible, so the result is within 2^-69/K, 1e-19, of the exact
   one in relative terms, 0.004 unit in the last place at worst.
   cos r = 1 - (1 - cos θ), a Q72 fraction subtracted from one in
   Q128, with no error to speak of. θ comes from the significand and
   a table of π/180 times powers of ten, in Q118, down to 4e-9
   degrees, below which θ² is under 5e-21 and the terms in it under
   1e-4 unit of the results, so θ is taken as 0 there.

   1 - sin θ/θ and 1 - cos θ are polynomials of degree 4 in θ², θ²
   times one of degree 3 fitted by Remez's exchange for θ up to
   0.0786, 4.5036 degrees: their errors are below 5.0e-22 and
   5.5e-21, 0.009 and 0.10 unit of Q64. θ² is a Q70 and each Horner
   step shifts by 76, so the coefficients go down by six in Q from
   the one of the highest degree. The sine and cosine are so within
   0.504 unit in the last place of the exact values, and never, by
   Niven's theorem, exact for a nonzero r other than sin 30.

   The tangent is the quotient of the sine and the cosine in fixed
   point, before their rounding, or of the cosine and the sine after
   the fold at 45 degrees: one 128-bit division, with neither a table
   nor a polynomial of its own. The relative errors of the two add up:
   in the table, 0.7 unit of Q64 on a sine of 0.0698 at least and
   1.7 on the cosine cost, with the truncation of the quotient,
   0.0102 unit in the last place at worst, and below 4.0032 degrees
   the errors of K tan θ/θ and the 60 bits kept of the divisor of
   the inverse cost 0.0185. The tangent is so within 0.519 unit in
   the last place of the exact value; tan 45 is 1, the sum of the
   errors there being 0.003 unit.

   da_sincos gives the sine and the cosine of one angle, each as
   da_sin and da_cos round it: the reduction, θ and the polynomials
   serve both, the second one costing the turn that the tangent
   divides by, or the other formula below 4.0032 degrees, and its own
   rounding. */
#include "da_internal.h"

#define E15Q14 (E15 << 14) // 10^15 in Q14
#define DEG(n) (UINT64_C(n) * E15) // n degrees in femtodegrees

/* Generated by gen_sincos.c: do not edit. */
#define K69 UINT64_C(10302605451487463598) // pi/180, Q69
#define R14 UINT64_C(11734175644279259316) // 180/pi 10^14, Q11
#define R15 UINT64_C(14667719555349074145) // 180/pi 10^15, raised, Q8

// pi/180 10^-15-j, Q118: the radians of 10^-15-j degrees
static const uint64_t T[10] = {
  UINT64_C(5799851259033022721),
  UINT64_C(579985125903302272),
  UINT64_C(57998512590330227),
  UINT64_C(5799851259033023),
  UINT64_C(579985125903302),
  UINT64_C(57998512590330),
  UINT64_C(5799851259033),
  UINT64_C(579985125903),
  UINT64_C(57998512590),
  UINT64_C(5799851259),
};

// (1 - sin θ/θ) / θ² and (1 - cos θ) / θ² as polynomials in
// θ² up to (4.5036 degrees)², by Remez's exchange: the
// magnitudes of their coefficients, of alternating signs,
// highest degree first, in Q82, 76, 70, 64 and Q79, 73, 67, 61
static const uint64_t G[4] = {
  UINT64_C(13324077758823916114),
  UINT64_C(14991639480207337971),
  UINT64_C(9838263505973698265),
  UINT64_C(3074457345618258556),
};

static const uint64_t V[4] = {
  UINT64_C(14989131475181373736),
  UINT64_C(13117684471209535854),
  UINT64_C(6148914691230014587),
  UINT64_C(1152921504606846911),
};

// (1 - atan t/t) / t² as a polynomial in t² up to (9/128)²,
// by Remez's exchange: the magnitudes of its coefficients, of
// alternating signs, highest degree first, times 180/pi
// 10^14 in Q13
static const uint64_t H[6] = {
  UINT64_C(3557553670116394235),
  UINT64_C(4266620312994930135),
  UINT64_C(5215188018420517433),
  UINT64_C(6705243223382809478),
  UINT64_C(9387340515421942577),
  UINT64_C(15645567525705678715),
};

// the table has t = i 2^SHIFT - OFFSET femtodegrees, for i from 1 to 10
#define SHIFT 52
#define OFFSET UINT64_C(500399958639162)

// sin t + 0.44 2^-64 and cos t, Q64: the offset is the one
// whose sines below 0.4 are the closest to their Q64
static const uint64_t table[10][2] = {
  {UINT64_C(1287807461123257437), UINT64_C(18401736843679015432)},
  {UINT64_C(2728767391502399541), UINT64_C(18243798821627354637)},
  {UINT64_C(4152876651378210427), UINT64_C(17973201785975034369)},
  {UINT64_C(5551341088499516407), UINT64_C(17591616726158953802)},
  {UINT64_C(6915524912394054736), UINT64_C(17101400004297766996)},
  {UINT64_C(8237004022057831475), UINT64_C(16505578804196524474)},
  {UINT64_C(9507618026420752652), UINT64_C(15807832437896652243)},
  {UINT64_C(10719520636352014202), UINT64_C(15012469625206965659)},
  {UINT64_C(11865228117024795555), UINT64_C(14124401886519042544)},
  {UINT64_C(12937665501437461099), UINT64_C(13149113213211506596)},
};

/* θ, the angle m 10^e degrees in radians, Q67, which holds it up to
   7 degrees; 0 below 4e-9 degrees. */
static uint64_t theta(uint64_t m, int e) {
  int j = -15 - e;
  return j < 10 ? (ulll)m * T[j] >> 51 : 0;
}

/* r[n-1] - u (r[n-2] - u (... - u r[0])) with the Q of r[n-1] for u
   in Q70, each step shifting by s */
static uint64_t horner(const uint64_t *r, int n, int s, uint64_t u) {
  uint64_t p = r[0];
  for (int k = 1; k < n; k++) p = r[k] - ((ulll)u * p >> s);
  return p;
}

/* 1 - sin θ/θ in Q73, and 1 - cos θ in Q72, for u = θ² in Q70 */
static uint64_t g(uint64_t u) {
  return (ulll)u * horner(G, 4, 76, u) >> 61;
}
static uint64_t versine(uint64_t u) {
  return (ulll)u * horner(V, 4, 76, u) >> 59;
}

/* a cos d + b sin d in Q64, or a cos d - b sin d when minus is set,
   for s = sin d in Q67 and v = 1 - cos d in Q72: with (a, b) the
   sine and cosine of t, or its cosine and sine with the minus, the
   sine or the cosine of t + d. */
static uint64_t turn(uint64_t a, uint64_t b, uint64_t s, uint64_t v,
                     int minus) {
  ulll w = ((ulll)a << 64) - ((ulll)a * v >> 8), bs = (ulll)b * s >> 3;
  return (minus ? w - bs : w + bs) >> 64;
}

/* The operations, and the bits of the result of the reduction: bit
   0 is set when the sine and the cosine are swapped, which turns SIN
   into COS and TAN into COT, the inverse of the tangent, and bit 2
   when the sine changes sign, bit 1 when the cosine does, unless it
   is zero. PAIR is the sine then the cosine: its bit 0 is SIN's. */
enum { SIN, COS, TAN, COT, PAIR };

/* Reduces the angle of representation pos, finite and positive, to
   m 10^e degrees, at most 45: either the angle itself, when it is
   below 40.032, or with e at -15 for m in femtodegrees from 4.0032
   degrees, or m and e split from less than that. Returns the
   bits above. */
static int reduce(uint64_t pos, uint64_t *pm, int *pe) {
  uint64_t m;
  int e = split(pos, &m), folds = 0;
  if (e >= -14) { // 40.032 or more: reduce to femtodegrees, up to 45e15
    if (e >= 3) { // 10^e is 280 modulo 360: x is a multiple of 40
      m = 40 * (7 * m % 9);
      e = 0;
    }
    for (; e > 0; e--) m *= 10;
    m = m % (360 * da_powers[-e]) * da_powers[e + 15];
    if (m >= DEG(180)) { // sin(x - 180) = -sin x, and likewise cos
      m -= DEG(180);
      folds = 6;
    }
    if (m >= DEG(90)) { // sin(180 - x) = sin x, cos(180 - x) = -cos x
      m = DEG(180) - m;
      folds ^= 2;
    }
    if (m >= DEG(45)) { // sin(90 - x) = cos x, cos(90 - x) = sin x
      m = DEG(90) - m;
      folds |= 1;
    }
    e = -15;
    // below 4.0032 degrees, back to a significand and its exponent
    if (m < DECADE_LO)
      e = split(da_of_uint64_and_biased_exp(m, 127, 0).r, &m);
  }
  *pm = m;
  *pe = e;
  return folds;
}

/* n 2^-64 10^(exp-142) scaled to a decade, rounded, with its sign.
   The loop runs at most twice: the sine is 0.0698 at least in the
   table, m K is 7e13 at least for a normal m, and a tangent is
   0.0699 at least; an arctangent is 4.02 degrees at least in the
   table, and below it, R q 10^15 is 5.7e13 at least, q being 0.001
   at least. */
static inline da finish(ulll n, int exp, uint64_t sign) {
  for (; n >> 64 < DECADE_LO & exp > 0; exp--) n *= 10;
  return (da){nearest(n, exp).r | sign};
}

/* The op of dx, SIN, COS, TAN or PAIR, as the first member of the
   result, PAIR having the cosine as the second. Every case ends with
   n and exp such that the result is n 2^-64 10^(exp-142) before
   rounding, and with n2 and exp2 for the second of PAIR.

   In the table, the sine and the cosine are a fraction V of the
   unit in Q64, and the result is V 10^17 or V 10^16. For the
   tangent, they are the two Q64 values a and b, and a 10^15 2^14 / b
   is their quotient times 10^15, in Q14: the scaling by at most 100
   leaves it within 0.007 unit of the quotient. Below 4.0032 degrees,
   K sin θ/θ is divided by cos θ, a Q63 here so that it fits when it
   is 1, and the product by m is the sine's. The inverse of that,
   2^69 10^-e / (m k), is only asked of a normal m with e from -31 to
   -16, or of 0: with b = m k 2^-55, of 60 bits at least, it is
   10^-e-30 times 10^30 2^28 / b, again a Q14.

   Below 4.0032 degrees the sine and the cosine are both computed
   whatever the op, the one that is not asked for with its polynomial
   at 0: a branch around its multiplications costs as much as they
   do. */
static da_pair trig(da dx, int op) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK;
  if (pos >= DA_R_INFINITY) {
    da r = pos == DA_R_INFINITY ? (da){DA_R_NAN} : dx;
    return (da_pair){r, r};
  }
  uint64_t m;
  int e, folds = reduce(pos, &m, &e), tangent = op == TAN;
  int co = (op ^ folds) & 1, nz = m != 0;
  // The sine is odd and the cosine even, which also gives the sign
  // of a zero result: that of x for the sine, + for the cosine, as
  // IEEE 754's sinPi and cosPi. The tangent has the sign of their
  // quotient, as tanPi: both flips when it is finite and nonzero,
  // and when m is 0, the flip of the one that is not zero, which is
  // the flip of the sine either way, the cosine's being the same at
  // 180 degrees.
  int flip = tangent ? folds >> 2 ^ (nz & folds >> 1)
                     : (nz | co) & folds >> (2 - (op & 1));
  uint64_t sign = (uint64_t)(op != COS & x != pos ^ flip & 1) << 63;
  // By Niven's theorem, the sine of a rational number of degrees is
  // irrational but for 0, 1/2 and 1, and its tangent but for 0 and
  // 1: the result is inexact unless r is 0, or 30 for the sine alone,
  // or 45 for the tangent.
  INEXACT(nz & (e != -15 | (tangent ? m != DEG(45)
                                    : op == PAIR | co | m != DEG(30))));
  // In the table, r = t + d, t being i 2^SHIFT - OFFSET for the
  // index i, the high bits of r + OFFSET, and d its low bits.
  uint64_t i = 0, d = m;
  if (e == -15) {
    d += OFFSET;
    i = d >> SHIFT;
    d &= (UINT64_C(1) << SHIFT) - 1;
  }
  uint64_t th = theta(d, e), u = (ulll)th * th >> 64;
  // the table, the tangent and the pair take both polynomials
  int both = e == -15 | op >= TAN;
  uint64_t gu = both | !co ? g(u) : 0, v = both | co ? versine(u) : 0;
  ulll n, n2 = 0;
  int exp = 126, exp2 = 126;
  if (e == -15) {
    const uint64_t *sc = table[i - 1];
    uint64_t s = th - ((ulll)th * gu >> 73); // sin d, Q67
    uint64_t a = turn(sc[co], sc[!co], s, v, co);
    int low = a < VLO;
    n = (ulll)a * (low ? E17 : E16);
    exp = 126 - low;
    if (op >= TAN) { // the other of the sine and the cosine
      uint64_t b = turn(sc[!co], sc[co], s, v, !co);
      if (tangent) {
        // no X86_64_DIVQ: the cotangent, up to 14.3, takes 68 bits,
        // and a split into two divq is what __udivti3 does
        n = (ulll)a * E15Q14 / b << 50;
        exp = 127;
      } else {
        low = b < VLO;
        n2 = (ulll)b * (low ? E17 : E16);
        exp2 = 126 - low;
      }
    }
  } else {
    ulll c = ((ulll)E16 << 64) - ((ulll)v * E16 >> 8); // cos θ
    uint64_t k = K69 - ((ulll)K69 * gu >> 73); // K sin θ/θ, Q69
    // divided by cos θ, above 0.997: the quotient stays below 2^64
    if (tangent) {
#ifdef X86_64_DIVQ
      uint64_t rem;
      X86_64_DIVQ(k, rem, k >> 1, k << 63, HALF - (v >> 9));
#else
      k = ((ulll)k << 63) / (HALF - (v >> 9));
#endif
    }
    n = (ulll)m * k >> 5;
    exp = e + 142;
    n2 = c;
    if (co > tangent) { // the cosine first, not the inverted tangent
      n2 = n;
      exp2 = exp;
      n = c;
      exp = 126;
    }
    if (tangent & co) {
      uint64_t b = n >> 50;
      n = (ulll)DECADE_LO << 64; // the infinity of 90 degrees
      exp = 255;
      if (m) {
        // no X86_64_DIVQ: b below 2^63.3 makes the quotient 65 to
        // 68 bits, which __udivti3 splits into two divq
        n = (ulll)E15Q14 * E15Q14 / b << 50;
        exp = 112 - e;
      }
    }
  }
  da_pair r = {finish(n, exp, sign), (da){0}};
  if (op == PAIR) // the cosine: the other fold bit, and co inverted
    r.cos = finish(n2, exp2,
                   (uint64_t)((nz | !co) & folds >> 1 & 1) << 63);
  return r;
}

da da_sin(da x) {
  return trig(x, SIN).sin;
}

da da_cos(da x) {
  return trig(x, COS).sin;
}

da da_tan(da x) {
  return trig(x, TAN).sin;
}

da_pair da_sincos(da x) {
  return trig(x, PAIR);
}

#ifndef X86_64_ASM // x86-64.S
/* x radians in degrees: x times the constant 180/π, encoded through a
   Q64 fraction. The encoding is 2.5e-21 below 180/π in relative
   terms, causing an error before rounding of 0.0001 ULP for a
   returned value at the top of a decade. */
da da_degrees_of_radians(da x) {
  return da_mul_q64(x, 0, 2, 0xe52ee0d31e0fbdc3);
}

/* x degrees in radians: x times the constant π/180, encoded through a
   Q64 fraction. The encoding is 2.2e-21 above π/180 in relative
   terms. */
da da_radians_of_degrees(da x) {
  return da_mul_q64(x, -3, 3, 0x8ba057d4256c4dfa);
}
#endif

/* The arctangent. Its kernel takes t = tm 2^-(63+z) 10^-G, below 1,
   with tm from 2^63 to 2^64, and the folds, bit 0 for 90 - φ, bit 1
   for 180 - φ, both for 90 + φ, where φ = atan t in degrees.

   From 9/128 on, which is 4.022 degrees, G is 0 and φ is t_i + ψ for
   the t_i of the table nearest to φ, as the linear estimate below
   finds it, within 3.65 degrees: the vector (1, t) turned by -t_i is
   (C + t S, t C - S) for (S, C) the sine and cosine of t_i, and ψ is
   the arctangent of their quotient δ. Below 9/128, δ is t itself and
   t_i 0. ψ = R δ (1 - u h(u)), R being 180/π, u = δ² and h a
   polynomial of degree 5 in u fitted up to (9/128)², whose
   coefficients have R in them: R u h(u) is in degrees, and taken
   off R, ψ needs no other product by R. The sum of t_i
   and ψ is taken in units of 10^-14 degrees, in Q64, the folds with
   it, and the result is its rounding, or that of ten times it below
   40.032. Below 9/128 and with no fold, the result keeps the
   relative precision of t instead: R t (1 - u h(u)) 10^15 is the
   product of tm by R 10^15 (1 - u h(u)), of the exponent -15 - G.

   h is fitted to 6.3e-22 of the result. In the table, the sines and
   cosines turn the vector by 0.04 to 0.59 unit of 2^-64 radians more
   than t_i, depending on i, and the truncations of tm, of δ and of
   its divisor move ψ by -1.05 to 0.18 unit: half a unit added to t_i
   leaves the sum between -1.13 and 0.64 unit, 0.0035 unit in the
   last place below 40.032 and a tenth of that above. Without the
   table, the truncation of tm takes up to 2^-63 of the result off
   it, 1.59 unit of R15. R15 is 0.54 unit above R 10^15 in Q8, and
   R 10^15 u h(u) is taken off it from 0.51 unit above its value to
   0.77 below: the result is from 1.56 unit of R15 below its value
   to 1.31 above, 1.07e-19 of it below and 9e-20 above, within
   0.0043 unit in the last place at the top of a decade. R15 is the
   integer above R 10^15 plus half a unit, the one that centres that
   best: the integer below would leave the result from 2.56 units
   below to 0.31 above. da_atan2 is so within 0.505 unit in the last
   place of the exact value. */
#define TAU (UINT64_C(9) << 57) // 9/128, Q64
// the t_i, i 2^SHIFT - OFFSET femtodegrees, in units of 10^-14
// degrees in Q64, and 90 and 180 degrees
#define STEP14 (((ulll)1 << (SHIFT + 64)) / 10)
#define OFFSET14 (((ulll)OFFSET << 64) / 10)
#define DEG14(n) ((ulll)(UINT64_C(n) * E14) << 64)

/* R 10^14 u h(u) in Q(13 - s), for u = d², d in Q67, from 0.01
   unit above its value to 1.05 below: H has R 10^14 h in Q13. R14
   is in Q11, and R15, 1.25 times R14 in Q8, takes the term of s = 0
   plus a quarter of it, rounded in shifting by 2: from 0.51 unit
   of R15 above R 10^15 u h(u) to 0.77 below, where the truncated
   shift would leave it from 0 to 1.27 below. */
static uint64_t atan_w(uint64_t d, int s) {
  uint64_t u = (ulll)d * d >> 64; // Q70
  return (ulll)u * horner(H, 6, 70, u) >> (70 + s);
}

/* n 2^-64 10^-j units of 10^-142, a subnormal or zero result,
   rounded: n 2^-64 is below 10^16. */
static da tiny(ulll n, int j, uint64_t sign) {
  if (j > 16) return (da){sign};
#ifdef X86_64_DIVQ
  // no 32-bit test, which Clang would make, on this cold path
  uint64_t p = da_powers[j], q, r;
  X86_64_DIVQ(q, r, 0, n >> 64, p);
  ulll rem = (ulll)r << 64 | (uint64_t)n;
#else
  uint64_t p = da_powers[j], hi = n >> 64, q = hi / p;
  ulll rem = (ulll)(hi - q * p) << 64 | (uint64_t)n;
#endif
  return (da){(q + (rem > (ulll)(p >> 1) << 64)) | sign};
}

/* The folded angle of t = tm 2^-(63+z) 10^-G, as described above.
   z is from 1 to 10, and at least 4 below 9/128: tm 2^-(63+z) is
   below 9/128 when G is 0, and below 0.1 otherwise. */
static da arctan(uint64_t tm, int z, int G, int fold, uint64_t sign) {
  uint64_t t = tm >> (z - 1); // Q64 when G is 0
  int minus = (fold ^ fold >> 1) & 1;
  ulll base = fold & 1 ? DEG14(90) : fold ? DEG14(180) : 0, phi;
  if (G == 0 && t >= TAU) {
    int i = (int)(((t >> 7) * 82 + (UINT64_C(9) << 57)) >> 60);
    if (i > 10) i = 10;
    const uint64_t *sc = table[i - 1];
    // C + t S and t C - S in Q127, the second as its magnitude
    ulll a = (ulll)tm * sc[1] >> z, b = (ulll)sc[0] << 63;
    ulll y = a < b ? b - a : a - b;
    ulll x = ((ulll)sc[1] << 63) + ((ulll)tm * sc[0] >> z);
    uint64_t d; // |δ|, Q67
#ifdef X86_64_DIVQ
    // the quotient, |δ| 2^67 with |δ| below 0.064, fits in 64 bits
    uint64_t rem;
    X86_64_DIVQ(d, rem, y >> 61, y << 3, x >> 64);
#else
    d = (y << 3) / (uint64_t)(x >> 64);
#endif
    ulll psi = (ulll)d * (R14 - atan_w(d, 2)) >> 14;
    phi = i * STEP14 - OFFSET14 + (R14 >> 12);
    phi = a < b ? phi - psi : phi + psi;
  } else {
    t = tm >> (z - 4); // Q67
#ifdef X86_64_DIVQ
    // t is 2^57 or more: Clang's test of a 32-bit division would fail
    if (G) {
      uint64_t rem;
      if (G < 20) X86_64_DIVQ(t, rem, 0, t, da_powers[G]);
      else t = 0;
    }
#else
    if (G) t = G < 20 ? t / da_powers[G] : 0;
#endif
    if (fold == 0) {
      uint64_t w = atan_w(t, 0);
      ulll n = (ulll)tm * (R15 - (w + (w >> 2) + 2 >> 2)) >> (7 + z);
      return 127 - G < 0 ? tiny(n, G - 127, sign)
                         : finish(n, 127 - G, sign);
    }
    phi = (ulll)t * (R14 - atan_w(t, 2)) >> 14;
  }
  return finish(minus ? base - phi : base + phi, 128, sign);
}

/* φ degrees, 0 or 45, folded, with the sign */
static da exact(int phi, int fold, uint64_t sign) {
  int base = fold & 1 ? 90 : fold ? 180 : 0;
  int deg = (fold ^ fold >> 1) & 1 ? base - phi : base + phi;
  return da_of_uint64_and_biased_exp((uint64_t)deg, 142, sign);
}

/* m and e such that the finite positive da pos is m 10^e with m in a
   decade, the significand of a subnormal being scaled up */
static int unpack(uint64_t pos, uint64_t *m) {
  int e = split(pos, m);
  if (*m >= DECADE_LO) return e;
  return split(da_of_uint64_and_biased_exp(*m, 127, 0).r, m) - 127;
}

/* a / b as tm 2^-(63+z), tm from 2^63 to 2^64: returns z */
static int quotient(uint64_t a, uint64_t b, uint64_t *tm) {
  int la = 64 - bit_width(a), lb = 64 - bit_width(b);
  a <<= la;
  b <<= lb;
  int up = a >= b;
  ulll n = (ulll)a << (64 - up);
#ifdef X86_64_DIVQ
  // the high word, a >> up, is below b
  uint64_t rem;
  X86_64_DIVQ(*tm, rem, n >> 64, n, b);
#else
  *tm = n / b;
#endif
  return la - lb + 1 - up;
}

/* The angle of (x, y) in degrees, as IEEE 754's atan2Pi times 180.
   With a and b the magnitudes of y and x, swapped when a is the
   larger, t = a / b and the folds are those of the kernel. t is 0 or
   1, or b infinite, in the exact cases. Otherwise, a 10^-g / b with g
   the difference of the exponents is q 10^-G for q = a / (b 10^c),
   c being g up to 2: q is t itself when G is 0, below 0.1 when it is
   not, and the quotient that the kernel takes. */
da da_atan2(da dy, da dx) {
  uint64_t y = dy.r, x = dx.r, a = y & ~SIGN_MASK, b = x & ~SIGN_MASK;
  if (a > DA_R_INFINITY || b > DA_R_INFINITY)
    return a > DA_R_INFINITY ? dy : dx;
  uint64_t sign = y & SIGN_MASK, ma, mb, tm;
  int fold = (a > b) | (int)(x >> 63) << 1;
  if (a > b) {
    ma = a;
    a = b;
    b = ma;
  }
  // By Niven's theorem, the tangent of a rational number of degrees is
  // irrational but for 0 and 1: the other results are inexact.
  if (a == 0 || a == b || b == DA_R_INFINITY)
    return exact(a == b && a ? 45 : 0, fold, sign);
  INEXACT(1);
  int g = unpack(b, &mb) - unpack(a, &ma), c = g < 2 ? g : 2;
  int z = quotient(ma, mb * da_powers[c], &tm);
  return arctan(tm, z, g - c, fold, sign);
}

#define ONE_HALF WRAP(UINT64_C(5000000000000000), 126).r

/* The arcsine and the arccosine, as atan2(x, s) and atan2(s, x) for
   s = √(1 - x²). x is m 10^e, and m is cut to mc 10^ec with ec at
   least -18, exactly unless x is below 0.004, where the cut moves s
   by 4e-21 of its value at most. Then s is √w 10^ec for the integer
   w = 10^-2ec - mc², below 2^120. Shifted left by an even number sh
   of bits, w is from 2^126 to (2^64 - 1)², as no square mc² lies
   within 2^(2l-63) above 10^-2ec - 2^2l, and da_root gives the nearest
   integer r to √w 2^(sh/2), from 2^63 to 2^64, within 1/2 + 2^-19:
   within 2^-64 (1 + 2^-18) of its value. t is x / s or s / x,
   whichever is below 1: the second when m² exceeds w. The error of r
   adds 0.5 unit of 2^-64 radians, and 2^-19 of one, to the 1.13 of
   the arctangent in the table, and 0.0022 unit in the last place
   without the table: the results are within 0.507 unit in the last
   place of the exact values. By Niven's theorem, they are inexact
   unless x is 0, ±0.5 or ±1. */
static da arcsine(da dx, int cosine) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK, sign = x - pos;
  if (pos > DA_R(1, 0)) return pos > DA_R_INFINITY ? dx : (da){DA_R_NAN};
  int lt = pos == 0, neg = (int)(x >> 63) << 1;
  if (pos - 1 >= DA_R(1, 0) - 1) // 0 or 1, and s 1 or 0
    return exact(0, cosine ? lt | neg : !lt, cosine ? 0 : sign);
  INEXACT(pos != ONE_HALF);
  uint64_t m, tm;
  int e = unpack(pos, &m), ec = e < -18 ? -18 : e;
  uint64_t mc = m;
#ifdef X86_64_DIVQ
  // m is 10^15 or more: Clang's test of a 32-bit division would fail
  if (e < -18) {
    uint64_t rem;
    if (-18 - e < 20) X86_64_DIVQ(mc, rem, 0, m, da_powers[-18 - e]);
    else mc = 0;
  }
#else
  if (e < -18) mc = -18 - e < 20 ? m / da_powers[-18 - e] : 0;
#endif
  ulll w = (ulll)da_powers[-ec] * da_powers[-ec] - (ulll)mc * mc;
  lt = e < -16 || (ulll)m * m < w;
  uint64_t hi = w >> 64;
  int sh = (128 - (hi ? 64 + bit_width(hi) : bit_width((uint64_t)w)))
         & ~1;
  uint64_t r = da_root(w << sh);
  // √w = r 2^bs and x / s = (m / r) 2^-bs 10^(e-ec)
  int bs = -sh / 2;
  int z = lt ? quotient(m, r, &tm) + bs : quotient(r, m, &tm) - bs;
  int fold = cosine ? lt | neg : !lt;
  return arctan(tm, z, ec - e, fold, cosine ? 0 : sign);
}

da da_asin(da x) {
  return arcsine(x, 0);
}

da da_acos(da x) {
  return arcsine(x, 1);
}
