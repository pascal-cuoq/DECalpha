/* Sine, cosine and tangent of angles in degrees, in fixed point, and
   the conversions between degrees and radians, at the end. The
   inverse functions are in inv_trig.c.

   Degrees make the reduction of the argument exact. The remainder of
   x by 360 is one 64-bit remainder of the significand, scaled so that
   360 is an integer: for decimal exponents of 3 and more, 10^e is 280
   modulo 360, so that every value of magnitude 4e18 or more is a
   multiple of 40 degrees and its remainder is 40 (7 sd mod 9). The
   folds x - 180, 180 - x and 90 - x are then subtractions of integers
   in femtodegrees, units of 1e-15 degrees, exact because the result is
   below x. The kernels take 0 to 45 degrees.

   The kernels work in fixed point. A Qn integer stands for its
   quotient by 2^n, the n of each quantity being, mostly, the one that
   fills 64 bits with its largest value: sums are exact, and each
   product is one 64x64->128 multiplication, shifted down to the Q of
   its destination. The constants are rounded to their Q and the shifts
   truncate, by less than a unit of the destination.

   From 4.0032 degrees, the start of a decade, to 45, the table, in
   trig.c, has sin t and cos t for t at every 2^52 femtodegrees,
   4.5036 degrees, less an offset: the high bits of r plus the offset
   are the index of t, a shift, and the low bits are d = r - t, below
   4.5036 degrees, in the range of the polynomials below. Then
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

   da_sincosd gives the sine and the cosine of one angle, each as
   da_sind and da_cosd round it: the reduction, θ and the polynomials
   serve both, the second one costing the turn that the tangent
   divides by, or the other formula below 4.0032 degrees, and its own
   rounding. */
#include "internal.h"
#include "trig.h"

#define DEG(n) (UINT64_C(n) * E15) // n degrees in femtodegrees

/* Generated by gen_trig.c for direct_deg.c: do not edit. */
#define K69 UINT64_C(10302605451487463598) // pi/180, Q69

// pi/180 10^-15-j, Q118: the radians of 10^-15-j degrees
static const uint64_t T[10] = {
  DA_TRIG_T0,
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

/* θ, the angle m 10^e degrees in radians, Q67, which holds it up to
   7 degrees; 0 below 4e-9 degrees. */
static uint64_t theta(uint64_t m, int e) {
  int j = -15 - e;
  return j < 10 ? (ulll)m * T[j] >> 51 : 0;
}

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

/* The op of dx, SIN, COS, TAN or PAIR, as the first member of the
   result, PAIR having the cosine as the second. Every case ends with
   n and exp such that the result is n 2^-64 10^(exp-142) before
   rounding, and with n2 and exp2 for the second of PAIR.

   The table path is trig_table's, in trig.h, which takes r in
   units of 2^-8 femtodegrees: m 2^8, below 2^63.4, the index and d
   being those of m and θ the same. Below 4.0032 degrees,
   K sin θ/θ is divided by cos θ, a Q63 here so that it fits when it
   is 1, and the product by m is the sine's. The inverse of that,
   2^69 10^-e / (m k), is only asked of a normal m with e from -31 to
   -16, or of 0: with b = m k 2^-55, of 60 bits at least, it is
   10^-e-30 times 10^30 2^28 / b, a Q14 as in trig_table.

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
  uint64_t sign = trig_sign(op, folds, nz, x != pos);
  // By Niven's theorem, the sine of a rational number of degrees is
  // irrational but for 0, 1/2 and 1, and its tangent but for 0 and
  // 1: the result is inexact unless r is 0, or 30 for the sine alone,
  // or 45 for the tangent.
  INEXACT(nz & (e != -15 | (tangent ? m != DEG(45)
                                    : op == PAIR | co | m != DEG(30))));
  ulll n, n2 = 0;
  int exp = 126, exp2 = 126;
  if (e == -15) {
    trig_table(m << 8, co, op, &n, &exp, &n2, &exp2);
  } else {
    uint64_t th = theta(m, e), u = (ulll)th * th >> 64;
    // the tangent and the pair take both polynomials
    int both = op >= TAN;
    // K θ² in Q75, beside the polynomial of g
    uint64_t ku = (ulll)K69 * u >> 64;
    uint64_t gk = both | !co ? (ulll)ku * horner(da_trig_G, 4, 76, u)
                                 >> 70 : 0;
    uint64_t v = both | co ? versine(u) : 0;
    ulll c = ((ulll)E16 << 64) - ((ulll)v * E16 >> 8); // cos θ
    uint64_t k = K69 - gk; // K sin θ/θ, Q69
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

da da_sind(da x) {
  return trig(x, SIN).sin;
}

da da_cosd(da x) {
  return trig(x, COS).sin;
}

da da_tand(da x) {
  return trig(x, TAN).sin;
}

da_pair da_sincosd(da x) {
  return trig(x, PAIR);
}

#ifndef X86_64_ASM // x86-64.S
/* x radians in degrees: x times 180/π, by prepare_constant.c's
   constant, 3.5e-22 below 180/π in relative terms, which causes an
   error before rounding of 0.00002 ULP at most. */
da da_degrees_of_radians(da x) {
  return da_mul_q64_prepared(x, 2 * 256 + 239, 0x9d1c3cb8509752be,
                             0x1533526d90268008);
}

/* x degrees in radians: x times π/180, by prepare_constant.c's
   constant, 7.5e-22 below π/180 in relative terms. */
da da_radians_of_degrees(da x) {
  return da_mul_q64_prepared(x, -1 * 256 + 17, 0xa8356b9d63e5dd09,
                             0x8687bc51dc7cfa06);
}
#endif
