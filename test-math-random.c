/* Random tests for direct_deg.c, direct_rad.c, inv_trig.c
   and log.c, with MPFR as the oracle, for the compositions of
   hyperbolic.c, and for the functions of compatibility.c that go
   through long double, last, with MPFR in the place of <math.h> too.
   These functions are not correctly rounded: each documents a bound on
   its error, in units in the last place of the exact result, which is
   the largest error found, rounded up, for those of hyperbolic.c. The
   test measures that error on random arguments, uniform or drawn
   around the hard cases, and reports for each function the largest
   error it met and the argument that produced it. Signs, zeros,
   infinities and NaNs must be the ones of the exact result, and the
   inexact flag is compared with what the theorems say when the
   library was built with it, and checked to stay clear otherwise. The
   first result that breaks one of these rules, or exceeds the bound,
   stops the test.

   The unit in the last place. Consecutive values have consecutive
   representations, so the exact result y has a position on the scale of
   the representations: lo + t, when it is the fraction t of the way from
   the value of representation lo to the next one. The error of a result
   of representation r is |r - lo - t|. As long as the result is one of
   the two neighbors of y, this is |result - y| in units of their
   distance, the unit in the last place of the exact result, of which the
   format has three in turn: 10^e inside a decade, 8 10^e in the gap from
   the top of the decade to the bottom of the next, where 7 significands
   are missing, then 10^(e+1). Past the neighbors, each interval crossed
   counts for one, whatever its width. So the correct rounding is always
   within 0.5, and only it is below 0.5: dividing by the unit of the exact
   result throughout would instead call a result 3 values below the gap
   0.44 off when y is just above the top of the decade. Decoding the
   representation of +inf as DECADE_LO 10^113 gives the last interval,
   and an exact result beyond it has the position of +inf.

   Build: cc -std=c11 -O2 test-math-random.c dec-alpha.o printing.o
             direct_deg.o direct_rad.o inv_trig.o trig.o
             log.o hyperbolic.o compatibility-test.o -lmpfr
             -lgmp -lm
          with either build of the library, and compatibility.c
          compiled with -DDA_TEST_MATH; with -DDA_BINARY_FP_DOUBLE
          for both, the functions that go through long double alone,
          with double instead
   Usage: ./test-math-random [seed] [count]
          (defaults: the time in seconds since 1970, and 2000) */

#include <float.h>
#include <math.h>
#include <stdio.h> /* before mpfr.h, which then declares mpfr_printf */
#include <mpfr.h>

#if MPFR_VERSION < MPFR_VERSION_NUM(4,1,0)
/* mpfr_cmpabs_ui appeared in MPFR 4.1.0. */
static int mpfr_cmpabs_ui(mpfr_srcptr x, unsigned long u)
{
  mpfr_t t;
  int r;
  if (mpfr_nan_p(x))
    return mpfr_cmp_ui(x, u); /* 0 and the erange flag, as in 4.1.0 */
  mpfr_init2(t, mpfr_get_prec(x));
  mpfr_abs(t, x, MPFR_RNDN); /* exact at the same precision */
  r = mpfr_cmp_ui(t, u);
  mpfr_clear(t);
  return r;
}
#endif
#include "test-random.h"
#include "hyperbolic.h"
#include "compatibility.h"

#define E15 UINT64_C(1000000000000000)
#define E16 (10 * E15)
#define PREC 256 /* the working precision of the oracle, in bits */

/* y = x, to the precision of y */
static void fr_of(mpfr_t y, da x) {
  mpq_t q;
  if (is_nan(x.r)) {
    mpfr_set_nan(y);
    return;
  }
  if (is_inf(x.r)) {
    mpfr_set_inf(y, x.r & SIGN ? -1 : 1);
    return;
  }
  mpq_init(q);
  q_of(q, mag(x.r));
  if (x.r & SIGN) mpq_neg(q, q);
  mpfr_set_q(y, q, MPFR_RNDN);
  mpq_clear(q);
}

/* The error of the magnitude r as a result when the exact one is y, of
   the same sign, in units in the last place as defined above. A binary
   search over the representations finds the two neighbors of y, relying
   only on the encoding being monotone. */
static double ulps(uint64_t r, const mpfr_t y) {
  mpfr_t s;
  mpz_t z, w;
  mpfr_init2(s, PREC);
  mpz_inits(z, w, NULL);
  /* s is |y| at the scale of z_of */
  mpfr_mul_z(s, y, pow10z[BIAS], MPFR_RNDN);
  mpfr_abs(s, s, MPFR_RNDN);
  uint64_t lo = 0, hi = INF;
  double t = 0;
  z_of(z, INF);
  if (mpfr_cmp_z(s, z) >= 0) lo = INF;
  else {
    while (hi - lo > 1) {
      uint64_t mid = lo + (hi - lo) / 2;
      z_of(z, mid);
      if (mpfr_cmp_z(s, z) >= 0) lo = mid; else hi = mid;
    }
    z_of(z, lo);
    z_of(w, hi);
    mpz_sub(w, w, z);
    mpfr_sub_z(s, s, z, MPFR_RNDN);
    mpfr_div_z(s, s, w, MPFR_RNDN);
    t = mpfr_get_d(s, MPFR_RNDN);
  }
  mpfr_clear(s);
  mpz_clears(z, w, NULL);
  return fabs((double)(int64_t)(r - lo) - t);
}

/* The relative error of the magnitude r as a result when the exact
   one is y, |r - y| / |y|, in units of the unit roundoff
   u = 1 / (2 DECADE_LO), the largest relative error of rounding to
   nearest. Within a decade, a ULP is between 2u and 2u / 10 relative
   to the result: an error in ULPs bounds a relative one only through
   the factor 2u of the bottom of a decade, while a computation that
   chains results adds up their relative errors. It is the result's
   precision for its user, where the ULP is what the format allows.
   Measured where u bounds the rounding, from the smallest normal
   value to the largest finite one: 0 for a subnormal or infinite r
   or y, and for a zero y. */
static double rel_u(uint64_t r, const mpfr_t y) {
  if (r >= INF || mpfr_inf_p(y)) return 0;
  mpfr_t s, d;
  mpz_t z;
  mpfr_inits2(PREC, s, d, (mpfr_ptr)0);
  mpz_init(z);
  mpfr_mul_z(s, y, pow10z[BIAS], MPFR_RNDN); // at the scale of z_of
  mpfr_abs(s, s, MPFR_RNDN);
  double e = 0;
  if (r >= LO && mpfr_cmp_ui(s, LO) >= 0) {
    z_of(z, r);
    mpfr_z_sub(d, z, s, MPFR_RNDN);
    mpfr_abs(d, d, MPFR_RNDN);
    mpfr_mul_ui(d, d, 2 * LO, MPFR_RNDN);
    mpfr_div(d, d, s, MPFR_RNDN);
    e = mpfr_get_d(d, MPFR_RNDN);
  }
  mpfr_clears(s, d, (mpfr_ptr)0);
  mpz_clear(z);
  return e;
}

/* ---- the oracles ----

   Each sets y to the exact result of x, as close as PREC bits allow,
   with the sign that a zero or an infinity must have, or to NaN, which
   is exact. Each returns whether the result is inexact, which no
   precision would tell: the theorems do. */

/* s and c = the sine and the cosine of x degrees, from one
   mpfr_sin_cos. The reduction is exact: |x| is k quarter turns plus r,
   from -45 to less than 45 degrees, so that a result near 0 is the sine
   of a small r, as precise as any other, and the sine and the cosine of
   r give those of |x|, swapped for an odd k and negated as the quarter
   turn k mod 4 requires. A zero is then +0, and the sine is negated for
   a negative x, as the library documents. By Niven's theorem, the sine
   of r is rational at 0 and ±30 degrees only, its cosine at 0, and
   their quotient at 0 and -45: returns those of the sine, the cosine
   and the tangent of x that are not, as bits 0, 1 and 2. */
static int sincosd(mpfr_t s, mpfr_t c, da x) {
  if (mag(x.r) >= INF) {
    mpfr_set_nan(s);
    mpfr_set_nan(c);
    return 0;
  }
  mpq_t r, t;
  mpz_t n;
  mpfr_t pi;
  mpq_inits(r, t, NULL);
  mpz_init(n);
  mpfr_init2(pi, PREC);
  q_of(r, mag(x.r));
  mpz_mul_ui(n, mpq_denref(r), 45);
  mpz_add(n, n, mpq_numref(r));
  mpz_fdiv_q(n, n, mpq_denref(r));
  mpz_fdiv_q_ui(n, n, 90);
  int k = (int)mpz_fdiv_ui(n, 4);
  mpz_mul_ui(n, n, 90);
  mpq_set_z(t, n);
  mpq_sub(r, r, t);
  mpfr_const_pi(pi, MPFR_RNDN);
  mpfr_set_q(s, r, MPFR_RNDN);
  mpfr_mul(s, s, pi, MPFR_RNDN);
  mpfr_div_ui(s, s, 180, MPFR_RNDN);
  mpfr_sin_cos(s, c, s, MPFR_RNDN);
  if (k & 1) mpfr_swap(s, c);
  if (k & 2) mpfr_neg(s, s, MPFR_RNDN);
  if (k + 1 & 2) mpfr_neg(c, c, MPFR_RNDN);
  if (mpfr_zero_p(s)) mpfr_set_zero(s, 1);
  if (mpfr_zero_p(c)) mpfr_set_zero(c, 1);
  if (x.r & SIGN) mpfr_neg(s, s, MPFR_RNDN);
  mpq_abs(t, r);
  int r0 = mpq_sgn(r) == 0, r30 = mpq_cmp_ui(t, 30, 1) == 0,
      r45 = mpq_cmp_ui(t, 45, 1) == 0;
  int sin_rational = r0 | r30 & !(k & 1);
  int cos_rational = r0 | r30 & k & 1;
  mpq_clears(r, t, NULL);
  mpz_clear(n);
  mpfr_clear(pi);
  return !sin_rational | !cos_rational << 1 | !(r0 | r45) << 2;
}

/* 10^x is rational for an integer x only, and then representable from
   10^-142 to 10^128; the limits at the infinities are exact. */
static int o_exp10(mpfr_t y, da x) {
  fr_of(y, x);
  int exact = !mpfr_number_p(y) || mpfr_integer_p(y)
              && mpfr_cmp_si(y, -BIAS) >= 0 && mpfr_cmp_si(y, 128) <= 0;
  mpfr_exp10(y, y, MPFR_RNDN);
  return !exact;
}

/* e^x is rational for x = 0 only; the limits at the infinities are
   exact. */
static int o_exp(mpfr_t y, da x) {
  fr_of(y, x);
  int exact = !mpfr_number_p(y) || mpfr_zero_p(y);
  mpfr_exp(y, y, MPFR_RNDN);
  return !exact;
}

/* 10^x - 1, from expm1(x ln 10), which needs no rounding of 10^x: an
   integer x from -16 to 16 gives an exact result, -1 for -inf too,
   a larger integer one that needs more than 17 digits. A zero keeps
   its sign, which fr_of drops. */
static int o_exp10m1(mpfr_t y, da x) {
  fr_of(y, x);
  int exact = !mpfr_number_p(y) || mpfr_integer_p(y)
              && mpfr_cmpabs_ui(y, 16) <= 0;
  if (mpfr_integer_p(y) && mpfr_cmpabs_ui(y, 16) <= 0) {
    mpfr_exp10(y, y, MPFR_RNDN);
    mpfr_sub_ui(y, y, 1, MPFR_RNDN);
  } else {
    mpfr_t ln10;
    mpfr_init2(ln10, PREC);
    mpfr_log_ui(ln10, 10, MPFR_RNDN);
    mpfr_mul(y, y, ln10, MPFR_RNDN);
    mpfr_expm1(y, y, MPFR_RNDN);
    mpfr_clear(ln10);
  }
  if (mpfr_zero_p(y)) mpfr_setsign(y, y, x.r >> 63, MPFR_RNDN);
  return !exact;
}

/* e^x - 1 is rational for x = 0 only; the limits at the infinities
   are exact. A zero keeps its sign, which fr_of drops. */
static int o_expm1(mpfr_t y, da x) {
  fr_of(y, x);
  int exact = !mpfr_number_p(y) || mpfr_zero_p(y);
  mpfr_expm1(y, y, MPFR_RNDN);
  if (mpfr_zero_p(y)) mpfr_setsign(y, y, x.r >> 63, MPFR_RNDN);
  return !exact;
}

/* log10 x is rational for a power of ten only. A zero, an infinity
   and a negative x have exact results or none. */
static int o_log10(mpfr_t y, da x) {
  int inexact = 0;
  if (x.r - 1 < INF - 1) { // positive and finite
    mpz_t z;
    mpz_init(z);
    z_of(z, x.r);
    mpz_remove(z, z, pow10z[1]);
    inexact = mpz_cmp_ui(z, 1) != 0;
    mpz_clear(z);
  }
  fr_of(y, x);
  mpfr_log10(y, y, MPFR_RNDN);
  return inexact;
}

/* log10(1 + x), from log1p, which needs no rounding of 1 + x: rational
   when 1 + x is a power of ten only. A zero keeps its sign, which
   fr_of drops. */
static int o_log10p1(mpfr_t y, da x) {
  int inexact = 0;
  if (mag(x.r) - 1 < INF - 1 && x.r < (SIGN | DA_R(1, 0))) {
    mpq_t q; /* 1 + x, nonzero and finite */
    mpq_init(q);
    q_of(q, mag(x.r));
    if (x.r & SIGN) mpq_neg(q, q);
    mpz_add(mpq_numref(q), mpq_numref(q), mpq_denref(q));
    mpz_remove(mpq_numref(q), mpq_numref(q), pow10z[1]);
    mpz_remove(mpq_denref(q), mpq_denref(q), pow10z[1]);
    inexact = mpz_cmp_ui(mpq_numref(q), 1) | mpz_cmp_ui(mpq_denref(q), 1);
    mpq_clear(q);
  }
  mpfr_t ln10;
  mpfr_init2(ln10, PREC);
  mpfr_log_ui(ln10, 10, MPFR_RNDN);
  fr_of(y, x);
  mpfr_log1p(y, y, MPFR_RNDN);
  mpfr_div(y, y, ln10, MPFR_RNDN);
  if (mpfr_zero_p(y)) mpfr_setsign(y, y, x.r >> 63, MPFR_RNDN);
  mpfr_clear(ln10);
  return inexact != 0;
}

/* ln x is rational for x = 1 only, where it is 0. A zero, an
   infinity and a negative x have exact results or none. */
static int o_log(mpfr_t y, da x) {
  fr_of(y, x);
  int inexact = x.r - 1 < INF - 1 && x.r != DA_R(1, 0);
  mpfr_log(y, y, MPFR_RNDN);
  return inexact;
}

/* ln(1 + x), irrational for a finite nonzero x above -1. A zero keeps
   its sign, which fr_of drops. */
static int o_log1p(mpfr_t y, da x) {
  fr_of(y, x);
  int inexact = mpfr_regular_p(y) && mpfr_cmp_si(y, -1) > 0;
  mpfr_log1p(y, y, MPFR_RNDN);
  if (mpfr_zero_p(y)) mpfr_setsign(y, y, x.r >> 63, MPFR_RNDN);
  return inexact;
}

/* Whether the positive rational v is a DEC alpha value: v is S 10^J
   for an S without trailing zeros, which must then fit in a decade,
   J being at least -142 and v at most the largest finite value. */
static int representable(const mpq_t v) {
  mpz_t d, s;
  mpz_inits(d, s, NULL);
  mpz_set_ui(s, 2);
  long t = (long)mpz_remove(d, mpq_denref(v), s);
  mpz_set_ui(s, 5);
  long t5 = (long)mpz_remove(d, d, s);
  if (t5 > t) t = t5;
  int ok = !mpz_cmp_ui(d, 1); /* the denominator divides 10^t */
  if (ok) {
    mpz_ui_pow_ui(s, 10, t);
    mpz_mul(s, s, mpq_numref(v));
    mpz_divexact(s, s, mpq_denref(v));
    long j = (long)mpz_remove(s, s, pow10z[1]) - t;
    if (j > 112) { /* v is S 10^(j-112) units of 10^112 */
      mpz_ui_pow_ui(d, 10, j - 112);
      mpz_mul(s, s, d);
    }
    set_u64(d, HI);
    ok = mpz_cmp(s, d) <= 0 && j >= -BIAS;
  }
  mpz_clears(d, s, NULL);
  return ok;
}

/* Whether q^n is a DEC alpha value, q then being set to it. For |n|
   up to 64 the power is computed as a rational, which tells; for a
   larger |n|, no power of an integer other than 1 fits in 17 digits,
   nor its inverse, and the result is exact only when q is a power of
   ten. */
static int q_power(mpq_t q, long n) {
  int exact;
  unsigned long an = n < 0 ? -n : n;
  if (an <= 64) {
    mpz_pow_ui(mpq_numref(q), mpq_numref(q), an);
    mpz_pow_ui(mpq_denref(q), mpq_denref(q), an);
    if (n < 0) mpq_inv(q, q);
    exact = representable(q);
  } else {
    mpz_t a, b;
    mpz_inits(a, b, NULL);
    long j = (long)mpz_remove(a, mpq_numref(q), pow10z[1])
           - (long)mpz_remove(b, mpq_denref(q), pow10z[1]);
    exact = !mpz_cmp_ui(a, 1) && !mpz_cmp_ui(b, 1)
            && j * n >= -BIAS && j * n <= 128;
    if (exact) { /* 10^(j n) */
      long e = j * n;
      mpq_set_ui(q, 1, 1);
      if (e >= 0) mpz_set(mpq_numref(q), pow10z[e]);
      else mpz_set(mpq_denref(q), pow10z[-e]);
    }
    mpz_clears(a, b, NULL);
  }
  return exact;
}

/* (1 + x)^n, from exp(n log1p(x)), but for the exact results, which
   q_power tells. */
static int o_compound(mpfr_t y, da x, int32_t n) {
  uint64_t r = x.r;
  if (n == 0 || mag(r) == 0) {
    mpfr_set_ui(y, 1, MPFR_RNDN);
    return 0;
  }
  if (is_nan(r) || r > (SIGN | DA_R(1, 0))) { /* NaN below -1 */
    mpfr_set_nan(y);
    return 0;
  }
  if (r == (SIGN | DA_R(1, 0)) || r == INF) {
    if ((n > 0) == (r == INF)) mpfr_set_inf(y, 1);
    else mpfr_set_zero(y, 1);
    return 0;
  }
  mpq_t q;
  mpq_init(q);
  q_of(q, mag(r));
  if (r & SIGN) mpq_neg(q, q);
  mpz_add(mpq_numref(q), mpq_numref(q), mpq_denref(q));
  int exact = q_power(q, n);
  if (exact) mpfr_set_q(y, q, MPFR_RNDN);
  else {
    fr_of(y, x);
    mpfr_log1p(y, y, MPFR_RNDN);
    mpfr_mul_si(y, y, n, MPFR_RNDN);
    mpfr_exp(y, y, MPFR_RNDN);
  }
  mpq_clear(q);
  return !exact;
}

/* x^y as 10^(y log10 x), whose NaNs, zeros and infinities are those
   that MPFR gives the product and its power of ten: the logarithm is
   -inf for a zero of either sign, NaN for a negative x, and the
   product of a zero and an infinity is NaN. For finite operands, x
   positive and y nonzero, y is n / d in lowest terms, and x^y is
   rational only when x is the power d of a rational, of which it is
   then the power n, exact as q_power tells; 1 is the only such power
   for a d or an n too large for a long. */
static int o_powr(mpfr_t r, da x, da y) {
  mpfr_t t;
  mpfr_init2(t, PREC);
  fr_of(r, x);
  fr_of(t, y);
  mpfr_log10(r, r, MPFR_RNDN);
  mpfr_mul(r, r, t, MPFR_RNDN);
  mpfr_exp10(r, r, MPFR_RNDN);
  mpfr_clear(t);
  if (x.r - 1 >= INF - 1 || mag(y.r) - 1 >= INF - 1) return 0;
  mpq_t qx, qy;
  mpq_inits(qx, qy, NULL);
  q_of(qx, x.r);
  q_of(qy, mag(y.r));
  if (y.r & SIGN) mpq_neg(qy, qy);
  int exact = !mpq_cmp_ui(qx, 1, 1);
  if (!exact && mpz_fits_ulong_p(mpq_denref(qy))
      && mpz_fits_slong_p(mpq_numref(qy))) {
    unsigned long d = mpz_get_ui(mpq_denref(qy));
    exact = mpz_root(mpq_numref(qx), mpq_numref(qx), d)
            && mpz_root(mpq_denref(qx), mpq_denref(qx), d)
            && q_power(qx, mpz_get_si(mpq_numref(qy)));
    if (exact) mpfr_set_q(r, qx, MPFR_RNDN);
  }
  mpq_clears(qx, qy, NULL);
  return !exact;
}

/* x radians in degrees, x times 180 / pi, irrational for a finite x
   other than zero, which keeps its sign: fr_of drops it. */
static int o_degrees(mpfr_t y, da x) {
  mpfr_t pi;
  mpfr_init2(pi, PREC);
  mpfr_const_pi(pi, MPFR_RNDN);
  fr_of(y, x);
  int inexact = mpfr_regular_p(y) != 0;
  mpfr_mul_ui(y, y, 180, MPFR_RNDN);
  mpfr_div(y, y, pi, MPFR_RNDN);
  if (mpfr_zero_p(y)) mpfr_setsign(y, y, x.r >> 63, MPFR_RNDN);
  mpfr_clear(pi);
  return inexact;
}

/* y = x, to the precision of y, with the sign of a zero, which fr_of
   drops */
static void fr_signed(mpfr_t y, da x) {
  fr_of(y, x);
  if (mpfr_zero_p(y)) mpfr_setsign(y, y, x.r >> 63, MPFR_RNDN);
}

/* The n-th root of x, MPFR's root of |n|, inverted when n is
   negative, whose zeros, infinities and NaNs are IEEE 754's, but for
   the exact results: x is then the power |n| of a rational, as
   mpz_root tells, which is the root, or its inverse, exact as
   q_power tells. */
static int o_rootn(mpfr_t y, da x, int32_t n) {
  unsigned long an = n < 0 ? -(unsigned long)n : (unsigned long)n;
  fr_signed(y, x);
  mpfr_rootn_ui(y, y, an, MPFR_RNDN);
  if (n < 0) mpfr_ui_div(y, 1, y, MPFR_RNDN);
  if (mag(x.r) - 1 >= INF - 1 || mpfr_nan_p(y)) return 0;
  mpq_t q;
  mpq_init(q);
  q_of(q, mag(x.r));
  int exact = mpz_root(mpq_numref(q), mpq_numref(q), an)
              && mpz_root(mpq_denref(q), mpq_denref(q), an)
              && q_power(q, n < 0 ? -1 : 1);
  if (exact) {
    if (x.r & SIGN) mpq_neg(q, q);
    mpfr_set_q(y, q, MPFR_RNDN);
  }
  mpq_clear(q);
  return !exact;
}

/* (1 + x)^(1/n) - 1, from expm1(log1p(x) / n), but for the limits
   that the library documents and for the exact results: 1 + x is
   then the power |n| of a rational, as mpz_root tells, which is
   1 + the result, or its inverse, and the result must be a DEC alpha
   value. */
static int o_rootnm1(mpfr_t y, da x, int32_t n) {
  uint64_t r = x.r;
  if (is_nan(r) || r > (SIGN | DA_R(1, 0)) || (!n && !mag(r))) {
    mpfr_set_nan(y); /* NaN, below -1, and a zero with n = 0 */
    return 0;
  }
  if (!mag(r)) { /* the zero of the sign of x / n */
    mpfr_set_zero(y, (r >> 63) ^ (n < 0) ? -1 : 1);
    return 0;
  }
  if (!n || r == (SIGN | DA_R(1, 0)) || r == INF) {
    if (!(r >> 63) == (n >= 0)) mpfr_set_inf(y, 1);
    else mpfr_set_si(y, -1, MPFR_RNDN);
    return 0;
  }
  unsigned long an = n < 0 ? -(unsigned long)n : (unsigned long)n;
  mpq_t q;
  mpq_init(q);
  q_of(q, mag(r));
  if (r & SIGN) mpq_neg(q, q);
  mpz_add(mpq_numref(q), mpq_numref(q), mpq_denref(q));
  int exact = mpz_root(mpq_numref(q), mpq_numref(q), an)
              && mpz_root(mpq_denref(q), mpq_denref(q), an);
  if (exact) {
    if (n < 0) mpq_inv(q, q);
    mpz_sub(mpq_numref(q), mpq_numref(q), mpq_denref(q));
    int neg = mpq_sgn(q) < 0;
    mpq_abs(q, q);
    exact = representable(q);
    if (neg) mpq_neg(q, q);
  }
  if (exact) mpfr_set_q(y, q, MPFR_RNDN);
  else {
    fr_of(y, x);
    mpfr_log1p(y, y, MPFR_RNDN);
    mpfr_div_si(y, y, n, MPFR_RNDN);
    mpfr_expm1(y, y, MPFR_RNDN);
  }
  mpq_clear(q);
  return !exact;
}

/* y radians in degrees, y times 180 / pi */
static void in_degrees(mpfr_t y) {
  mpfr_t pi;
  mpfr_init2(pi, PREC);
  mpfr_const_pi(pi, MPFR_RNDN);
  mpfr_mul_ui(y, y, 180, MPFR_RNDN);
  mpfr_div(y, y, pi, MPFR_RNDN);
  mpfr_clear(pi);
}

/* x degrees in radians, x times pi / 180, irrational for a finite x
   other than zero, which keeps its sign */
static int o_radians(mpfr_t y, da x) {
  mpfr_t pi;
  mpfr_init2(pi, PREC);
  mpfr_const_pi(pi, MPFR_RNDN);
  fr_signed(y, x);
  int inexact = mpfr_regular_p(y) != 0;
  mpfr_mul(y, y, pi, MPFR_RNDN);
  mpfr_div_ui(y, y, 180, MPFR_RNDN);
  mpfr_clear(pi);
  return inexact;
}

/* x times ln 10, irrational for a finite x other than zero, which
   keeps its sign */
static int o_ln(mpfr_t y, da x) {
  mpfr_t ln10;
  mpfr_init2(ln10, PREC);
  mpfr_set_ui(ln10, 10, MPFR_RNDN);
  mpfr_log(ln10, ln10, MPFR_RNDN);
  fr_signed(y, x);
  int inexact = mpfr_regular_p(y) != 0;
  mpfr_mul(y, y, ln10, MPFR_RNDN);
  mpfr_clear(ln10);
  return inexact;
}

/* f of x radians, f being mpfr_sin, mpfr_cos or mpfr_tan, which
   have the signs of zero and the NaN of the infinities of IEEE 754:
   by Lindemann's theorem, irrational unless x is 0. t holds x
   exactly when it is an integer, below 2^430. */
static int o_rad(mpfr_t y, da x,
                 int (*f)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t)) {
  mpfr_t t;
  mpfr_init2(t, 512);
  fr_signed(t, x);
  int inexact = mpfr_regular_p(t) != 0;
  f(y, t, MPFR_RNDN);
  mpfr_clear(t);
  return inexact;
}
static int o_sin(mpfr_t y, da x) { return o_rad(y, x, mpfr_sin); }
static int o_cos(mpfr_t y, da x) { return o_rad(y, x, mpfr_cos); }
static int o_tan(mpfr_t y, da x) { return o_rad(y, x, mpfr_tan); }

/* the arcsine and the arccosine in degrees, or in radians when rad
   is set, and the NaN of the arguments beyond ±1, which is exact. By
   Niven's theorem, the results in degrees are rational for x 0, ±0.5
   and ±1 only, and by the Lindemann-Weierstrass theorem, those in
   radians only when they are 0. */
static int o_arcsine(mpfr_t y, da x, int cosine, int rad) {
  fr_signed(y, x);
  int exact = !mpfr_number_p(y) || mpfr_zero_p(y)
              || mpfr_cmpabs_ui(y, 1) >= 0 || mpfr_cmp_d(y, 0.5) == 0
              || mpfr_cmp_d(y, -0.5) == 0;
  if (cosine) mpfr_acos(y, y, MPFR_RNDN);
  else mpfr_asin(y, y, MPFR_RNDN);
  if (rad) return mpfr_regular_p(y) != 0;
  in_degrees(y);
  return !exact;
}
static int o_asin(mpfr_t y, da x) { return o_arcsine(y, x, 0, 0); }
static int o_acos(mpfr_t y, da x) { return o_arcsine(y, x, 1, 0); }
static int o_asin_rad(mpfr_t y, da x) { return o_arcsine(y, x, 0, 1); }
static int o_acos_rad(mpfr_t y, da x) { return o_arcsine(y, x, 1, 1); }

/* the arctangent in radians, irrational unless it is 0, with the
   sign of x on a zero and on the limits at the infinities */
static int o_atan_rad(mpfr_t y, da x) {
  fr_signed(y, x);
  mpfr_atan(y, y, MPFR_RNDN);
  return mpfr_regular_p(y) != 0;
}

/* the angle of (x, y) in degrees, or in radians when rad is set,
   from mpfr_atan2, which has the zeros, the limits at the infinities
   and the signs of IEEE 754: by Niven's theorem, rational in degrees
   only when x or y is zero or infinite, or when |x| = |y|, and in
   radians only when it is 0 */
static int o_atan2(mpfr_t r, da y, da x, int rad) {
  mpfr_t b;
  mpfr_init2(b, PREC);
  fr_signed(r, y);
  fr_signed(b, x);
  int exact = !mpfr_regular_p(r) || !mpfr_regular_p(b)
              || mpfr_cmpabs(r, b) == 0;
  mpfr_atan2(r, r, b, MPFR_RNDN);
  mpfr_clear(b);
  if (rad) return mpfr_regular_p(r) != 0;
  in_degrees(r);
  return !exact;
}

/* ---- random arguments ---- */

/* v 10^-15, rounded when v has more than 17 digits */
static da femto(uint64_t v) {
  return da_of_uint64_and_exp(v, -15);
}

/* an argument for any function */
static da any(void) {
  static const uint64_t s[] = {0, 1, LO - 1, LO, INF - 1, INF, NAN_R};
  switch (below(4)) {
  case 0: return (da){rnd()}; /* any representation, 1 NaN in 256 */
  case 1: return either_sign((da){below(LO)}); /* 0 or subnormal */
  case 2: return either_sign((da){s[below(7)]});
  default: { /* 1 to 3 digits */
    int e = exp_rand() - BIAS;
    return either_sign(da_of_uint64_and_exp(below(1000), e));
  }
  }
}

static da arg_trig(void) {
  switch (below(5)) {
  case 0: return any();
  case 1: { /* a multiple of 15 degrees, where the exact results are */
    int e = (int)below(3);
    return either_sign(da_of_uint64_and_exp(15 * below(1 << 26), e));
  }
  case 2: { /* next to a multiple of 45 degrees: the folds, the poles */
    uint64_t v = 45 * E15 * (1 + below(255));
    return either_sign(femto(v + below(2001) - 1000));
  }
  case 3: /* below 4.0032 degrees, down to 4e-45 */
    return either_sign(normal_rand(between(BIAS - 60, BIAS - 16)));
  default: /* within a turn */
    return either_sign(femto(below(360 * E15)));
  }
}

/* the 20 normal x of 0.07 or more closest to a multiple of 90
   degrees, m 10^e as significand and exponent */
static const struct { uint64_t m; int e; } closest[20] = {
  {UINT64_C(34313236956574075), 80}, {UINT64_C(34313236956574075), 81},
  {UINT64_C(6862647391314815), 81}, {UINT64_C(27440869351310767), -11},
  {UINT64_C(13725294782629630), 81}, {UINT64_C(18926990017863219), 21},
  {UINT64_C(36485106647049996), 9}, {UINT64_C(4117588434788889), 82},
  {UINT64_C(20587942173944445), 81}, {UINT64_C(32986722862692829), -15},
  {UINT64_C(29829666307839354), 38}, {UINT64_C(33425447116770550), 15},
  {UINT64_C(27450589565259260), 81}, {UINT64_C(14271970803927375), 59},
  {UINT64_C(37743321609863981), 6}, {UINT64_C(30364522590948633), -5},
  {UINT64_C(7467999876468729), 95}, {UINT64_C(31768144230532775), 88},
  {UINT64_C(35078707807392946), 11},
  {UINT64_C(35346127895796455), 104},
};

/* the da nearest to k pi/2 for k from 1 to 2^57, or one of its
   neighbours: the reduced angle is below 4.0032 degrees there,
   case N, down to the unit in the last place of x */
static da near_pi2(void) {
  char buf[40];
  mpfr_t y;
  mpfr_init2(y, 256);
  mpfr_const_pi(y, MPFR_RNDN);
  mpfr_mul_ui(y, y, 1 + rnd_shr(between(7, 63)), MPFR_RNDN);
  mpfr_div_2ui(y, y, 1, MPFR_RNDN);
  mpfr_snprintf(buf, sizeof buf, "%.17Rg", y);
  mpfr_clear(y);
  da x = strtoda(buf, NULL);
  return (da){x.r + (coin() ? 0 : below(2001) - 1000)};
}

/* an argument for da_sin, da_cos and da_tan: below 0.07, case S, the
   zeros, the subnormals and the special values, the top of a decade,
   where the tangent passes it, the exponent of 0.07, and any other;
   from 0.07 on, cases T and N, any value, those next to a multiple of
   pi/2 and the closest approaches with their neighbours */
static da arg_rad(void) {
  static const uint64_t s[] = {0, 1, LO - 1, LO, INF, NAN_R,
                               NAN_R + 5};
  switch (below(9)) {
  case 0: return either_sign((da){s[below(7)]});
  case 1: return either_sign((da){below(LO)});
  case 2:
    return either_sign(enc(HI - below(1 << 20), between(0, BIAS - 18)));
  case 3: /* 4.0032e-2 to 7e-2 */
    return either_sign(enc(7 * E15 - 1 - below(7 * E15 - LO),
                           BIAS - 17));
  case 4: return either_sign(normal_rand(between(0, BIAS - 18)));
  case 5: /* 0.07 to 1e5, where the folds are */
    return either_sign(normal_rand(between(BIAS - 17, BIAS - 12)));
  case 6: return either_sign(normal_rand(exp_rand()));
  case 7: return either_sign(near_pi2());
  default: {
    int k = (int)below(20);
    da x = enc(closest[k].m, closest[k].e + BIAS);
    return either_sign((da){x.r + below(201) - 100});
  }
  }
}

static da arg_exp10(void) {
  switch (below(5)) {
  case 0: return any();
  case 1: /* an integer, where the result is exact or out of range */
    return either_sign(da_of_uint64(below(150)));
  case 2: /* below 0.04, down to 4e-27 */
    return either_sign(normal_rand(between(BIAS - 42, BIAS - 18)));
  case 3: { /* next to the thresholds of overflow and of underflow */
    da t = strtoda(coin() ? "128.6024072520796" : "-142.301029995664",
                   NULL);
    return (da){t.r + below(1001) - 500};
  }
  default: /* where the result is finite and not 0, or about */
    return either_sign(femto(below(144 * E15)));
  }
}

static da arg_exp(void) {
  switch (below(4)) {
  case 0: return any();
  case 1: /* below 4, down to 4e-21, where the result rounds to 1 */
    return either_sign(normal_rand(between(BIAS - 36, BIAS - 16)));
  case 2: { /* next to the thresholds of overflow and of underflow,
               and to 5e-17, where the result starts to round to 1 */
    static const char *const t[] = {"296.11798586178794",
                                    "-327.66023038571444", "5e-17",
                                    "-5e-17"};
    const char *s = t[below(4)];
    return (da){strtoda(s, NULL).r + below(1001) - 500};
  }
  default: /* where the result is finite and not 0, or about */
    return either_sign(femto(below(330 * E15)));
  }
}

static da arg_exp10m1(void) {
  switch (below(7)) {
  case 0: return any();
  case 1: /* an integer, where the result is exact up to 16 */
    return either_sign(da_of_uint64(below(20)));
  case 2: /* next to 0, down to the subnormals */
    return either_sign((da){below(enc(LO, BIAS - 16).r)});
  case 3: { /* next to the ends of the interval around 0, to -17, to
               -16.30103, where -1 + 10^x starts to round to -1, and
               to the threshold of overflow */
    static const char *const t[] = {"0.03125", "-0.03125", "-17",
                                    "-16.30102999566398",
                                    "128.6024072520796"};
    const char *s = t[below(5)];
    return (da){strtoda(s, NULL).r + below(1001) - 500};
  }
  case 4: /* within 1 of 0 */
    return either_sign(femto(below(E16 / 10)));
  case 5: /* from -17 to 17 */
    return either_sign(femto(below(17 * E15)));
  default: /* where the result is finite, or about */
    return coin() ? femto(below(129 * E15))
                  : (da){femto(below(18 * E15)).r | SIGN};
  }
}

static da arg_expm1(void) {
  switch (below(7)) {
  case 0: return any();
  case 1: /* next to 0, down to the subnormals */
    return either_sign((da){below(enc(LO, BIAS - 16).r)});
  case 2: /* below 0.4, down to 4e-19: the result is x below 4e-18 */
    return either_sign(normal_rand(between(BIAS - 34, BIAS - 17)));
  case 3: { /* next to 4.0032e-18, from where the result is not x,
               to the ends of the interval around 0, to -39, to
               -37.5345, where -1 + e^x starts to round to -1, and to
               the threshold of overflow */
    static const char *const t[] = {"4.003199668773775e-18",
                                    "-4.003199668773775e-18", "0.0625",
                                    "-0.0625", "-39",
                                    "-37.53450866846468",
                                    "296.11798586178794"};
    const char *s = t[below(7)];
    return (da){strtoda(s, NULL).r + below(1001) - 500};
  }
  case 4: /* within 1 of 0 */
    return either_sign(femto(below(E16 / 10)));
  case 5: /* from -39 to 39 */
    return either_sign(femto(below(39 * E15)));
  default: /* where the result is finite, or about */
    return coin() ? femto(below(297 * E15))
                  : (da){femto(below(40 * E15)).r | SIGN};
  }
}

static da arg_log10(void) {
  switch (below(5)) {
  case 0: return any();
  case 1: { /* a power of ten or next to one */
    da t = enc(E16, exp_rand());
    return (da){t.r + below(5) - 2};
  }
  case 2: /* a subnormal power of ten */
    return (da){mpz_get_ui(pow10z[below(16)])};
  case 3: { /* next to 1, by 1e-16 to 0.45 */
    uint64_t k = rnd_shr(between(12, 63));
    return enc(coin() ? E16 + k : E16 - k, BIAS - 16);
  }
  default: return (da){below(INF + 1)}; /* positive */
  }
}

static da arg_log10p1(void) {
  switch (below(6)) {
  case 0: return any();
  case 1: { /* 10^j - 1, where the result is exact, or next to it */
    da t = da_sub(da_of_uint64_and_exp(1, between(-16, 16)),
                  (da){DA_R(1, 0)});
    return (da){t.r + below(5) - 2};
  }
  case 2: /* next to 0, down to the subnormals */
    return either_sign((da){below(enc(LO, BIAS - 16).r)});
  case 3: { /* next to the ends of the zone around 1 */
    da t = strtoda(coin() ? "0.125899906842624" : "-0.0992800745259008",
                   NULL);
    return (da){t.r + below(2001) - 1000};
  }
  case 4: /* next to -1, from -0.9999999999999999 to -0.4 */
    return (da){enc(E16 - 1 - below(6 * E15), BIAS - 16).r | SIGN};
  default: return (da){below(INF + 1)}; /* positive */
  }
}

/* t, within a few units of the representation, either sign: a
   threshold 0.40032, 4.0032 or 40.032 of the rounding of a natural
   logarithm, or next to it */
static da ln_threshold(void) {
  da t = enc(LO, BIAS - 16 + between(0, 2));
  return either_sign((da){t.r + below(2001) - 1000});
}

static da arg_log(void) {
  switch (below(3)) {
  case 0: { /* a result next to a threshold of its rounding */
    da t = da_exp(ln_threshold());
    return (da){t.r + below(5) - 2};
  }
  default: return arg_log10();
  }
}

static da arg_log1p(void) {
  switch (below(4)) {
  case 0: { /* a result next to a threshold of its rounding */
    da t = da_expm1(ln_threshold());
    return (da){t.r + below(5) - 2};
  }
  case 1: /* next to 4.0032e-18, below which x is the result */
    return either_sign((da){enc(LO, 109).r + below(2001) - 1000});
  default: return arg_log10p1();
  }
}

/* an x and an n for compound */
static void arg_compound(da *x, int32_t *n) {
  switch (below(6)) {
  case 0: /* anything */
    *x = any();
    *n = (int32_t)rnd();
    return;
  case 1: /* a rate up to 20 %, with 6 decimals, for up to 1200
             periods, or the discount over as many */
    *x = da_of_uint64_and_exp(below(200001), -6);
    *n = between(-1200, 1200);
    return;
  case 2: { /* a short decimal, where most exact results are */
    int e = -between(0, 4);
    *x = either_sign(da_of_uint64_and_exp(below(1000), e));
    *n = between(-60, 60);
    return;
  }
  case 3: { /* a result next to overflow, to underflow, or to 1e16 */
    *x = arg_log10p1();
    mpfr_t l;
    mpfr_init2(l, 64);
    o_log10p1(l, *x);
    static const double ys[] = {128.6024, -142.301, 16, -16};
    double m = ys[below(4)] / mpfr_get_d(l, MPFR_RNDN);
    mpfr_clear(l);
    if (!(fabs(m) < 2e9)) m = 1;
    *n = (int32_t)m + between(-2, 2);
    return;
  }
  case 4: { /* x next to 0, n anything */
    *x = either_sign((da){below(enc(LO, BIAS - 16).r)});
    int s = between(0, 31);
    *n = (int32_t)rnd() >> s;
    return;
  }
  default:
    *x = arg_log10p1();
    *n = between(-100, 100);
  }
}

static da arg_degrees(void) {
  switch (below(4)) {
  case 0: return any();
  case 1: /* 0 or subnormal */
    return either_sign((da){below(LO)});
  case 2: { /* a result next to the top of a decade, where the error
               of the constant weighs the most, or to the largest
               value */
    da t = enc(UINT64_C(6986901483484879), exp_rand());
    return either_sign((da){t.r - (rnd() >> 24)});
  }
  default: return either_sign(normal_rand(exp_rand()));
  }
}

static da arg_radians(void) {
  switch (below(4)) {
  case 0: return any();
  case 1: /* a subnormal or zero result, or one of the smallest
             normal ones */
    return either_sign((da){below(enc(LO, 2).r)});
  case 2: { /* a result next to the top of a decade, where the error
               of the constant weighs the most */
    da t = enc(UINT64_C(22936644556890634), exp_rand());
    return either_sign((da){t.r - (rnd() >> 24)});
  }
  default: return either_sign(normal_rand(exp_rand()));
  }
}

static da arg_ln(void) {
  switch (below(4)) {
  case 0: return any();
  case 1: /* 0 or subnormal */
    return either_sign((da){below(LO)});
  case 2: { /* a result next to the top of a decade, where the error
               of the constant weighs the most, or to the largest
               value */
    da t = enc(UINT64_C(17385675261053757), exp_rand());
    return either_sign((da){t.r - (rnd() >> 24)});
  }
  default: return either_sign(normal_rand(exp_rand()));
  }
}

/* the representation of the value of the numeral s plus k */
static da near(const char *s, int k) {
  return (da){strtoda(s, NULL).r + (uint64_t)(int64_t)k};
}

static da arg_arcsine(void) {
  /* 1/sqrt(2), where s and x swap, and the x of t = 9/128 for the
     arcsine and for the arccosine, where the table takes over */
  static const char *const t[] = {"1", "0.5", "0.7071067811865476",
                                  "0.07013933466922019",
                                  "0.997537204184465"};
  switch (below(6)) {
  case 0: return any();
  case 1: /* from -1 to 1 */
    return either_sign(da_of_uint64_and_exp(below(E16 + 1), -16));
  case 2: { /* next to those */
    const char *s = t[below(5)];
    return either_sign(near(s, between(-1000, 1000)));
  }
  case 3: /* next to 1, by 1e-16 to 0.5 */
    return either_sign(enc(E16 - rnd_shr(between(10, 63)), BIAS - 16));
  case 4: /* below 0.4, down to the subnormals */
    return either_sign((da){below(enc(LO, BIAS - 16).r)});
  default: /* where the results are exact */
    return either_sign(near(t[below(2)], 0));
  }
}

/* an argument for da_atan: any, the zeros and the subnormals, any
   size, from 1e-4 to 1e4, next to 9/128 and its inverse, where the
   table takes over, and to 1, and next to the tangents of 0.040032
   and 0.40032, the bottoms of decades of the result */
static da arg_atan(void) {
  static const char *const t[] = {"0.0703125", "14.222222222222222",
                                  "1", "0.04005339497365992",
                                  "0.42326380919295493"};
  switch (below(5)) {
  case 0: return any();
  case 1: return either_sign((da){below(LO)});
  case 2: return either_sign(normal_rand(exp_rand()));
  case 3: return either_sign(normal_rand(between(BIAS - 20, BIAS - 12)));
  default:
    return either_sign(near(t[below(5)], between(-1000, 1000)));
  }
}

/* the da nearest to v */
static da da_of_double(double v) {
  char buf[40];
  snprintf(buf, sizeof buf, "%.17g", v);
  return strtoda(buf, NULL);
}

/* an x and an n for rootn */
static void arg_rootn(da *x, int32_t *n) {
  *x = either_sign(normal_rand(exp_rand()));
  *n = between(-12, 12);
  switch (below(7)) {
  case 0: /* anything */
    *x = any();
    *n = (int32_t)rnd() >> between(0, 31);
    return;
  case 1: /* any x, small n */
    return;
  case 2: /* n = -1, where the logarithm weighs the most, with the
             overflows and underflows */
    *n = -1;
    return;
  case 3: { /* a power n of a short decimal, or next to it: most exact
               results are there */
    int d = between(1, 9), k = between(0, 3);
    uint64_t g = 1 + below(40), p = 1;
    for (int i = 0; i < d && p < HI; i++) p *= g;
    *x = da_of_uint64_and_exp(p, -k * d);
    if (!below(8)) *x = (da){x->r + below(3) - 1};
    if (d & 1) *x = either_sign(*x);
    *n = coin() ? d : -d;
    return;
  }
  case 4: /* x next to 1, any n */
    *x = enc(E16 + below(2 * E15) - E15, BIAS - 16);
    *n = (int32_t)rnd() >> between(0, 31);
    return;
  case 5: /* a subnormal x */
    *x = either_sign((da){below(LO)});
    return;
  case 6: { /* a result next to the top of a decade, where the error
               of the logarithm weighs the most for a small n */
    *n = coin() ? -1 : between(-3, 3);
    if (!*n) *n = 2;
    char buf[64];
    mpfr_t r;
    mpfr_init2(r, PREC);
    fr_of(r, enc(HI - rnd_shr(34), between(20, 250)));
    mpfr_pow_si(r, r, *n, MPFR_RNDN);
    mpfr_snprintf(buf, sizeof buf, "%.25Rg", r);
    mpfr_clear(r);
    *x = strtoda(buf, NULL);
    return;
  }
  default: /* any x, any n */
    *n = (int32_t)rnd() >> between(0, 31);
  }
}

/* the da nearest to (1 + r)^n - 1 */
static da rate_power(da r, int32_t n) {
  char buf[64];
  mpfr_t t;
  mpfr_init2(t, 1024);
  fr_of(t, r);
  mpfr_add_ui(t, t, 1, MPFR_RNDN);
  mpfr_pow_si(t, t, n, MPFR_RNDN);
  mpfr_sub_ui(t, t, 1, MPFR_RNDN);
  mpfr_snprintf(buf, sizeof buf, "%.25Rg", t);
  mpfr_clear(t);
  return strtoda(buf, NULL);
}

/* an x and an n for rootnm1 */
static void arg_rootnm1(da *x, int32_t *n) {
  *n = between(-12, 12);
  switch (below(9)) {
  case 0: /* anything */
    *x = any();
    *n = (int32_t)rnd() >> between(0, 31);
    return;
  case 1: /* a rate up to 20 %, with 6 decimals, over up to 1200
             periods */
    *x = either_sign(da_of_uint64_and_exp(below(200001), -6));
    *n = between(-1200, 1200);
    return;
  case 2: /* x next to 0, down to the subnormals, any n */
    *x = either_sign((da){below(enc(LO, BIAS - 15).r)});
    *n = (int32_t)rnd() >> between(0, 31);
    return;
  case 3: /* a large x, a small n */
    *x = normal_rand(between(BIAS - 2, 254));
    return;
  case 4: /* x next to -1 */
    *x = (da){enc(E16 - 1 - rnd_shr(between(11, 63)), BIAS - 16).r
              | SIGN};
    return;
  case 5: { /* a result next to the top of a decade, where a relative
               error weighs the most */
    int e = between(BIAS - 40, BIAS + 30);
    da r = enc(HI - rnd_shr(34), e);
    if (e < BIAS - 16) r = either_sign(r);
    *x = rate_power(r, *n);
    return;
  }
  case 6: { /* u next to 1/32 or -1/32, where the kernel of ten to
               the x takes over */
    da r = near(coin() ? "0.07460782832131749" : "-0.06942795907030102",
                between(-100000, 100000));
    da t = rate_power(r, *n);
    *x = (da){t.r + below(5) - 2};
    return;
  }
  case 7: { /* the power of a short decimal, or of an integer, less
               1, or next to it: most exact results are there */
    int k = between(0, 16);
    da r = da_of_uint64_and_exp(1 + below(coin() ? 1000 : 10), -k);
    if (k) r = either_sign(r);
    if (!below(4)) r = da_of_uint64_and_exp(1 + below(1 << 20), 0);
    da t = rate_power(r, *n);
    *x = !below(8) ? (da){t.r + below(3) - 1} : t;
    return;
  }
  default: /* any x above -1, a moderate n */
    *x = arg_log10p1();
    *n = between(-100, 100);
  }
}

/* a pair for powr */
static void arg_powr(da *x, da *y) {
  /* y log10 x next to the thresholds of overflow and of underflow,
     to 16 and -16, around which the result is exact for some, to
     where the result leaves 1, and anywhere between */
  static const double ts[] = {128.6024, -142.301, 16, -16, 1e-17,
                              -1e-17};
  /* the inverses of the roots that are short decimals */
  static const int ds[] = {1, 2, 4, 5, 8, 10, 16, 20, 25};
  int c = (int)below(8);
  *x = (da){below(INF + 1)}; /* positive */
  *y = either_sign(femto(below(E16)));
  switch (c) {
  case 0: /* anything */
    *x = any();
    *y = any();
    return;
  case 1: /* any positive x, and y within 10 of 0 */
    return;
  case 2: /* x within a few decades of 1 */
    *x = normal_rand(BIAS + between(-20, -12));
    return;
  case 3: case 4: { /* y for a given y log10 x, x being anywhere or
                       next to 1, by 1e-16 to 0.45 */
    if (c == 4) {
      uint64_t k = rnd_shr(between(12, 63));
      *x = enc(coin() ? E16 + k : E16 - k, BIAS - 16);
    }
    mpfr_t l;
    mpfr_init2(l, 64);
    o_log10(l, *x);
    double t = coin() ? ts[below(6)]
                      : (double)between(-142000, 128000) / 1000;
    *y = da_of_double(t / mpfr_get_d(l, MPFR_RNDN));
    mpfr_clear(l);
    *y = (da){y->r + below(5) - 2};
    return;
  }
  case 5: { /* the power d of a short decimal and a multiple of 1/d,
               or about: most exact results are there */
    int d = ds[below(9)], k = between(0, 3);
    uint64_t g = 1 + below(40), p = 1;
    for (int i = 0; i < d && p < HI; i++) p *= g;
    *x = da_of_uint64_and_exp(p, -k * d);
    *y = da_of_uint64_and_exp(below(25) * (10000 / d), -4);
    if (!below(8)) *y = (da){y->r + below(3) - 1};
    *y = either_sign(*y);
    return;
  }
  case 6: /* y next to 4003.2, where it changes of scale, and x next
             to 1 */
    *x = enc(E16 + below(2 * E15) - E15, BIAS - 16);
    *y = either_sign((da){enc(LO, BIAS - 12).r + below(2001) - 1000});
    return;
  default: { /* zeros, infinities, 1 and NaN */
    static const uint64_t v[] = {0, SIGN, INF, SIGN | INF, NAN_R};
    if (coin()) *x = (da){v[below(5)]};
    else *y = (da){v[below(5)]};
    if (coin()) *x = coin() ? (da){DA_R(1, 0)} : (da){v[below(5)]};
  }
  }
}

/* a pair for atan2 */
static void arg_atan2(da *y, da *x) {
  /* ratios: 1, the start of the table, the tangents of the bottoms
     of the decades 4.0032 and 40.032, of the points of the table and
     where its estimated index changes */
  static const char *const r[] = {
    "1", "0.0703125", "0.06998292998518323", "0.8400517212957063",
    "0.06998292998443885", "0.14957232417338134", "0.23105936832127544",
    "0.3155674191243948", "0.4043835540164027", "0.49904363365697807",
    "0.6014498232931555", "0.714041120746263", "0.8400517212944427",
    "0.983919241674671", "0.08536585365853659", "0.18292682926829268",
    "0.2804878048780488", "0.3780487804878049", "0.47560975609756095",
    "0.573170731707317", "0.6707317073170732", "0.7682926829268293",
    "0.8658536585365854"};
  int e = between(20, 240);
  *x = either_sign(normal_rand(e));
  switch (below(7)) {
  case 0: /* anything */
    *y = any();
    *x = any();
    break;
  case 1: /* exponents a few decades apart, the table and next to it */
    *y = normal_rand(e + between(-3, 3));
    break;
  case 2: /* next to the ratios above */
    *y = near(r[below(23)], 0);
    *y = (da){da_mul(*x, *y).r + below(2001) - 1000};
    break;
  case 3: /* exponents far apart: a result next to 0, 90 or 180,
             subnormal or zero */
    *y = normal_rand(e - between(3, 20));
    if (coin()) *y = normal_rand(between(0, e - 3));
    break;
  case 4: /* a subnormal operand */
    *y = (da){below(LO)};
    if (coin()) *x = normal_rand(between(0, 40));
    break;
  case 5: { /* a uniform angle */
    da_pair p = da_sincosd(femto(below(360 * E15)));
    *y = da_mul_int64(p.sin, 1, e - BIAS);
    *x = da_mul_int64(p.cos, 1, e - BIAS);
    break;
  }
  default: /* a zero or an infinity */
    *y = (da){coin() ? 0 : INF};
  }
  *y = either_sign(*y);
  if (coin()) {
    da t = *y;
    *y = *x;
    *x = t;
  }
}

/* ---- the functions of hyperbolic.c ---- */

/* f of x, from MPFR's f, for the functions of hyperbolic.c: exact for
   a zero, an infinity or NaN, and for acosh(1), atanh(±1) and the NaNs
   outside the domains, the values of the functions being
   transcendental elsewhere by the Lindemann-Weierstrass theorem. An
   infinite result from another x is an overflow, even of MPFR, which
   is inexact. A zero result has the sign of x, which fr_of drops. */
static int o_hyp(mpfr_t y, da x,
                 int (*f)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t)) {
  fr_of(y, x);
  int exact = !mpfr_regular_p(y), unit = mpfr_cmpabs_ui(y, 1) == 0;
  f(y, y, MPFR_RNDN);
  exact |= mpfr_zero_p(y) || mpfr_nan_p(y) || mpfr_inf_p(y) && unit;
  if (mpfr_zero_p(y)) mpfr_setsign(y, y, x.r >> 63, MPFR_RNDN);
  return !exact;
}

static int o_sinh(mpfr_t y, da x) { return o_hyp(y, x, mpfr_sinh); }
static int o_cosh(mpfr_t y, da x) { return o_hyp(y, x, mpfr_cosh); }
static int o_tanh(mpfr_t y, da x) { return o_hyp(y, x, mpfr_tanh); }
static int o_asinh(mpfr_t y, da x) { return o_hyp(y, x, mpfr_asinh); }
static int o_acosh(mpfr_t y, da x) { return o_hyp(y, x, mpfr_acosh); }
static int o_atanh(mpfr_t y, da x) { return o_hyp(y, x, mpfr_atanh); }

/* An argument whose result under f, of inverse g, is next to
   4.0032 × 10^k for k from lo to hi, a bottom of a decade: there the
   result and the intermediate values of hyperbolic.c can be in
   different decades, where the largest errors are. */
static da near_bottom(int (*g)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t),
                      int lo, int hi) {
  char buf[40];
  mpfr_t y;
  mpfr_init2(y, 64);
  fr_of(y, enc(LO, BIAS - 15 + between(lo, hi)));
  g(y, y, MPFR_RNDN);
  mpfr_snprintf(buf, sizeof buf, "%.17Rg", y);
  mpfr_clear(y);
  return (da){strtoda(buf, NULL).r + below(2001) - 1000};
}

/* the arguments next to the thresholds of hyperbolic.c, and to those
   of the overflow of da_exp and of the results */
static da arg_sinh_cosh_tanh(void) {
  static const char *const t[] = {"0.3", "0.9", "18.8",
                                  "296.11798586178794",
                                  "296.8111330423479"};
  switch (below(6)) {
  case 0: return any();
  case 1: /* from 4e-33 to 40 */
    return either_sign(normal_rand(between(BIAS - 48, BIAS - 15)));
  case 2: /* within 20 of 0 */
    return either_sign(femto(below(20 * E15)));
  case 3:
    return either_sign(near(t[below(5)], between(-500, 500)));
  case 4: /* a bottom of a decade, or next to it */
    return either_sign((da){enc(LO, between(BIAS - 20, BIAS - 15)).r
                            + below(2001) - 1000});
  default: /* within 300 of 0, past the overflow */
    return either_sign(femto(below(300 * E15)));
  }
}

static da arg_sinh(void) {
  return coin() ? arg_sinh_cosh_tanh()
                : either_sign(near_bottom(mpfr_asinh, -10, 2));
}

static da arg_cosh(void) {
  return coin() ? arg_sinh_cosh_tanh()
                : either_sign(near_bottom(mpfr_acosh, 0, 2));
}

static da arg_tanh(void) {
  return coin() ? arg_sinh_cosh_tanh()
                : either_sign(near_bottom(mpfr_atanh, -10, -1));
}

static da arg_asinh(void) {
  switch (below(5)) {
  case 0: return any();
  case 1: /* from 4e-33 to 4e21 */
    return either_sign(normal_rand(between(BIAS - 48, BIAS + 5)));
  case 2: /* next to the thresholds */
    return either_sign(near(coin() ? "0.9" : "1e17",
                            between(-500, 500)));
  case 3: /* within 20 of 0 */
    return either_sign(femto(below(20 * E15)));
  default: return either_sign(near_bottom(mpfr_sinh, -10, 1));
  }
}

static const char *const t_acosh[] = {"1", "100000000000000001",
                                       "0"};

static da arg_acosh(void) {
  static const da one = {DA_R(1, 0)};
  switch (below(6)) {
  case 0: return any();
  case 1: /* from 1 + 4e-33 to 41 */
    return da_add(one, normal_rand(between(BIAS - 48, BIAS - 15)));
  case 2: /* from 0.4 to 4e21 */
    return normal_rand(between(BIAS - 16, BIAS + 5));
  case 3: /* next to 1, to the threshold, and to 0 */
    return near(t_acosh[below(3)], between(-500, 500));
  case 4: /* within 20 of 0 */
    return femto(below(20 * E15));
  default: return near_bottom(mpfr_cosh, -10, 1);
  }
}

static da arg_atanh(void) {
  switch (below(6)) {
  case 0: return any();
  case 1: /* from 4e-33 to 0.4 */
    return either_sign(normal_rand(between(BIAS - 48, BIAS - 17)));
  case 2: /* from 0.4 to 1 - 1e-16 */
    return either_sign(enc(E16 - 1 - below(6 * E15), BIAS - 16));
  case 3: /* within 1 of 0 */
    return either_sign(femto(below(E15)));
  case 4: /* next to ±1 */
    return either_sign(near("1", between(-500, 500)));
  default: return either_sign(near_bottom(mpfr_tanh, -10, -1));
  }
}

/* ---- the tests ---- */

/* whether direct_deg.c, direct_rad.c, inv_trig.c,
   log.c and dec-alpha.c, whose da_mul_q64 rounds for
   da_degrees_of_radians and da_radians_of_degrees, were built with
   the inexact flag: main probes the library. */
static int inexact_deg, inexact_radians, inexact_inv, inexact_log,
  inexact_arith;

/* The functions, sin, cos and tan first, in the order of the bits of
   sincosd, which is their oracle: section_trig calls it. */
enum { SIN, COS, TAN };
static const struct fn {
  const char *name;
  da (*f)(da);
  int (*oracle)(mpfr_t, da);
  da (*arg)(void);
  double bound; /* the one dec-alpha.h documents */
  const int *raises; /* none: the flag is not checked */
} fns[] = {
  {"sin", da_sind, NULL, arg_trig, 0.504, &inexact_deg},
  {"cos", da_cosd, NULL, arg_trig, 0.504, &inexact_deg},
  {"tan", da_tand, NULL, arg_trig, 0.519, &inexact_deg},
  {"sin_rad", da_sin, o_sin, arg_rad, 0.508, &inexact_radians},
  {"cos_rad", da_cos, o_cos, arg_rad, 0.508, &inexact_radians},
  {"tan_rad", da_tan, o_tan, arg_rad, 0.516, &inexact_radians},
  {"exp10", da_exp10, o_exp10, arg_exp10, 0.501, &inexact_log},
  {"exp", da_exp, o_exp, arg_exp, 0.501, &inexact_log},
  {"exp10m1", da_exp10m1, o_exp10m1, arg_exp10m1, 0.503, &inexact_log},
  {"expm1", da_expm1, o_expm1, arg_expm1, 0.502, &inexact_log},
  {"log10", da_log10, o_log10, arg_log10, 0.501, &inexact_log},
  {"log10p1", da_log10p1, o_log10p1, arg_log10p1, 0.501, &inexact_log},
  {"degrees", da_degrees_of_radians, o_degrees, arg_degrees, 0.501,
   &inexact_arith},
  {"radians", da_radians_of_degrees, o_radians, arg_radians, 0.501,
   &inexact_arith},
  {"ln", da_ln_of_log10, o_ln, arg_ln, 0.501, &inexact_arith},
  {"log", da_log, o_log, arg_log, 0.501, &inexact_log},
  {"log1p", da_log1p, o_log1p, arg_log1p, 0.501, &inexact_log},
  {"asin", da_asind, o_asin, arg_arcsine, 0.507, &inexact_inv},
  {"acos", da_acosd, o_acos, arg_arcsine, 0.507, &inexact_inv},
  {"asin_rad", da_asin, o_asin_rad, arg_arcsine, 0.507, &inexact_inv},
  {"acos_rad", da_acos, o_acos_rad, arg_arcsine, 0.507, &inexact_inv},
  {"atan_rad", da_atan, o_atan_rad, arg_atan, 0.505, &inexact_inv},
};

/* The functions of hyperbolic.c, with the bounds hyperbolic.h gives,
   the largest errors found, rounded up. Their inexact flag is that of
   the operations of the library they call, which are in the files
   built with it or not together, log.c among them. */
static const struct fn hyp[] = {
  {"sinh", da_sinh, o_sinh, arg_sinh, 3.3, &inexact_log},
  {"cosh", da_cosh, o_cosh, arg_cosh, 1.6, &inexact_log},
  {"tanh", da_tanh, o_tanh, arg_tanh, 2.6, &inexact_log},
  {"asinh", da_asinh, o_asinh, arg_asinh, 1.9, &inexact_log},
  {"acosh", da_acosh, o_acosh, arg_acosh, 6.0, &inexact_log},
  {"atanh", da_atanh, o_atanh, arg_atanh, 1.8, &inexact_log},
};

/* the n of the call of da_compound or da_rootn being checked, the x
   of the call of da_atan2d or da_atan2, whose y is the argument of
   check, and the y of the call of da_powr */
static int32_t call_n;
static da atan2_x, powr_y;

/* the largest error of a section and the argument that produced it,
   in ULPs and relative in u */
struct worst { double err; da at; double rel; da rel_at; };

/* Checks got, returned for x with the inexact flag left at flag, as
   the result of f, whose exact value y and inexactness the oracle has
   given: a NaN must be returned as it is, unless the exact result is
   a number, as da_compound(NaN, 0) is 1, a NaN from another argument
   must be DA_R_NAN, and any other result must have the sign of the
   exact one and be within the bound. */
static void check(const struct fn *f, da x, da got, int flag,
                  const mpfr_t y, int inexact, struct worst *w) {
  const char *why = 0;
  double err = 0;
  checks++;
  if (is_nan(x.r) && mpfr_nan_p(y)) {
    if (got.r != x.r) why = "a NaN argument must be returned";
  } else {
    if (mpfr_nan_p(y)) {
      if (got.r != NAN_R) why = "the result must be DA_R_NAN";
    } else if (is_nan(got.r)) why = "NaN for a number";
    else if (got.r >> 63 != !!mpfr_signbit(y)) why = "wrong sign";
    else {
      err = ulps(mag(got.r), y);
      if (err > w->err) w->err = err, w->at = x;
      if (err > f->bound) why = "error above the bound";
      double rel = rel_u(mag(got.r), y);
      if (rel > w->rel) w->rel = rel, w->rel_at = x;
    }
  }
  /* no f->raises: a flag that tells nothing, and any will do */
  int want_flag = f->raises ? *f->raises & inexact : flag;
  if (!why && flag != want_flag) why = "wrong inexact flag";
  if (unlikely(why)) {
    failure(f->name, why);
    show("x", x);
    if (f->f == NULL && (f->name[0] == 'c' || f->name[0] == 'r'))
      printf("      n = %" PRId32 "\n", call_n);
    if (f->f == NULL && f->name[0] == 'a') show("and x", atan2_x);
    if (f->f == NULL && f->name[0] == 'p') show("y", powr_y);
    show("got", got);
    mpfr_printf("  exact = %.25Rg, error %.5f, bound %.3f\n", y, err,
                f->bound);
    printf("  inexact flag %d, want %d\n", flag, want_flag);
    stop();
  }
}

static void report(const char *name, long n, double bound,
                   struct worst w) {
  printf("%-9s %7ld checks, bound %.3f\n", name, n, bound);
  printf("          worst    %8.5f ULP at 0x%016" PRIx64 " = ", w.err,
         w.at.r);
  da_print(w.at);
  puts("");
}

/* the line of the largest relative error, which the caller ends */
static void report_rel(struct worst w) {
  printf("          relative %8.5f u   at 0x%016" PRIx64 " = ", w.rel,
         w.rel_at.r);
  da_print(w.rel_at);
}

/* the function of the medium range of f, if it has one */
static da (*medrange(const struct fn *f))(da) {
  return f->f == da_sin   ? da_sin_medrange
         : f->f == da_cos ? da_cos_medrange
         : f->f == da_tan ? da_tan_medrange
                          : NULL;
}

/* med at x returns got, the result of f, with its flag, below 400.32,
   and from there on NaN without the flag, or x for a NaN */
static void check_med(const struct fn *f, da (*med)(da), da x,
                      da got, int flag) {
  static const da lim = {DA_R(DA_DECADE_LO, -13)};
  checks++;
  da_inexact = 0;
  da m = med(x);
  int below = mag(x.r) < lim.r;
  da want = below ? got : is_nan(x.r) ? x : (da){NAN_R};
  if (likely(m.r == want.r && da_inexact == (below & flag))) return;
  failure(f->name, "the medium range differs");
  show("x", x);
  show("got", m);
  show("want", want);
  printf("  inexact flag %d, want %d\n", da_inexact, below & flag);
  stop();
}

/* n random arguments for the function f, and for its function of the
   medium range the same arguments */
static void section(const struct fn *f, long n) {
  struct worst w = {0};
  mpfr_t y;
  mpfr_init2(y, PREC);
  da (*med)(da) = medrange(f);
  for (long i = 0; i < n; i++) {
    da x = f->arg();
    da_inexact = 0;
    da got = f->f(x);
    int flag = da_inexact;
    check(f, x, got, flag, y, f->oracle(y, x), &w);
    if (med) check_med(f, med, x, got, flag);
  }
  mpfr_clear(y);
  report(f->name, n, f->bound, w);
  report_rel(w);
  puts("");
}

/* n random angles for da_sind, da_cosd, da_tand and da_sincosd at once,
   against one call of sincosd, the exact tangent being the quotient of
   the exact sine and cosine, whose zeros and infinities then have the
   signs the library documents. The first three are checked and
   reported as above, each with its own worst case, and the pair must
   be the sine and the cosine, with the flag raised when either raises
   it. */
static void section_trig(long n) {
  struct worst w[3] = {0};
  mpfr_t y[3];
  mpfr_inits2(PREC, y[SIN], y[COS], y[TAN], (mpfr_ptr)0);
  for (long i = 0; i < n; i++) {
    da x = arg_trig(), got[3];
    int flag[3];
    for (int op = SIN; op <= TAN; op++) {
      da_inexact = 0;
      got[op] = fns[op].f(x);
      flag[op] = da_inexact;
    }
    da_inexact = 0;
    da_pair pair = da_sincosd(x);
    int pair_flag = da_inexact;
    int irrational = sincosd(y[SIN], y[COS], x);
    mpfr_div(y[TAN], y[SIN], y[COS], MPFR_RNDN);
    for (int op = SIN; op <= TAN; op++)
      check(&fns[op], x, got[op], flag[op], y[op],
            irrational >> op & 1, &w[op]);
    checks++;
    if (likely(pair.sin.r == got[SIN].r && pair.cos.r == got[COS].r
               && pair_flag == (flag[SIN] | flag[COS])))
      continue;
    failure("sincos", "the pair must be da_sind and da_cosd, with the "
            "flag of either");
    show("x", x);
    show("sin", pair.sin);
    show("want", got[SIN]);
    show("cos", pair.cos);
    show("want", got[COS]);
    printf("  inexact flag %d, want %d\n", pair_flag,
           flag[SIN] | flag[COS]);
    stop();
  }
  mpfr_clears(y[SIN], y[COS], y[TAN], (mpfr_ptr)0);
  for (int op = SIN; op <= TAN; op++) {
    report(fns[op].name, n, fns[op].bound, w[op]);
    report_rel(w[op]);
    puts("");
  }
}

/* the functions of an x and an n */
static const struct fn_n {
  struct fn fn; /* name, bound and flag */
  da (*f)(da, int32_t);
  int (*oracle)(mpfr_t, da, int32_t);
  void (*arg)(da *, int32_t *);
} compound = {{"compound", NULL, NULL, NULL, 0.509, &inexact_log},
              da_compound, o_compound, arg_compound},
  rootn = {{"rootn", NULL, NULL, NULL, 0.501, &inexact_log},
           da_rootn, o_rootn, arg_rootn},
  rootnm1 = {{"rootnm1", NULL, NULL, NULL, 0.503, &inexact_log},
             da_rootnm1, o_rootnm1, arg_rootnm1};

/* n random arguments for f, checked and reported as above, with the
   n of the largest error */
static void section_n(const struct fn_n *f, long count) {
  struct worst w = {0};
  int32_t wn = 0, rn = 0;
  mpfr_t y;
  mpfr_init2(y, PREC);
  for (long i = 0; i < count; i++) {
    da x;
    f->arg(&x, &call_n);
    da_inexact = 0;
    da got = f->f(x, call_n);
    int flag = da_inexact;
    double before = w.err, rel_before = w.rel;
    check(&f->fn, x, got, flag, y, f->oracle(y, x, call_n), &w);
    if (w.err > before) wn = call_n;
    if (w.rel > rel_before) rn = call_n;
  }
  mpfr_clear(y);
  report(f->fn.name, count, f->fn.bound, w);
  printf("          with n = %" PRId32 "\n", wn);
  report_rel(w);
  printf("\n          with n = %" PRId32 "\n", rn);
}

/* the functions of a y and an x, da_atan2d and da_atan2 */
static const struct fn_yx {
  struct fn fn; /* name, bound and flag */
  da (*f)(da, da);
  int rad; /* for the oracle */
} atan2d = {{"atan2", NULL, NULL, NULL, 0.505, &inexact_inv},
            da_atan2d, 0},
  atan2_rad = {{"atan2_rad", NULL, NULL, NULL, 0.505, &inexact_inv},
               da_atan2, 1};

/* n random pairs for f, checked and reported as above, with the x of
   the largest error. A NaN argument checks as the first NaN of the
   two, which must be returned. */
static void section_atan2(const struct fn_yx *f, long count) {
  struct worst w = {0};
  da wx = (da){0}, rwx = (da){0};
  mpfr_t r;
  mpfr_init2(r, PREC);
  for (long i = 0; i < count; i++) {
    da y;
    arg_atan2(&y, &atan2_x);
    da_inexact = 0;
    da got = f->f(y, atan2_x);
    int flag = da_inexact;
    double before = w.err, rel_before = w.rel;
    int inexact = o_atan2(r, y, atan2_x, f->rad);
    check(&f->fn, is_nan(y.r) || !is_nan(atan2_x.r) ? y : atan2_x, got,
          flag, r, inexact, &w);
    if (w.err > before) wx = atan2_x;
    if (w.rel > rel_before) rwx = atan2_x;
  }
  mpfr_clear(r);
  report(f->fn.name, count, f->fn.bound, w);
  printf("          with x = ");
  da_print(wx);
  printf(" = 0x%016" PRIx64 "\n", wx.r);
  report_rel(w);
  printf("\n          with x = ");
  da_print(rwx);
  printf(" = 0x%016" PRIx64 "\n", rwx.r);
}

/* n random pairs for da_powr, checked and reported as above, with
   the y of the largest error. A NaN argument checks as the first NaN
   of the two, which must be returned. */
static void section_powr(long count) {
  static const struct fn f = {"powr", NULL, NULL, NULL, 0.505,
                              &inexact_log};
  struct worst w = {0};
  da wy = (da){0}, rwy = (da){0};
  mpfr_t r;
  mpfr_init2(r, PREC);
  for (long i = 0; i < count; i++) {
    da x;
    arg_powr(&x, &powr_y);
    da_inexact = 0;
    da got = da_powr(x, powr_y);
    int flag = da_inexact;
    double before = w.err, rel_before = w.rel;
    int inexact = o_powr(r, x, powr_y);
    check(&f, is_nan(x.r) || !is_nan(powr_y.r) ? x : powr_y, got,
          flag, r, inexact, &w);
    if (w.err > before) wy = powr_y;
    if (w.rel > rel_before) rwy = powr_y;
  }
  mpfr_clear(r);
  report(f.name, count, f.bound, w);
  printf("          with y = ");
  da_print(wy);
  printf(" = 0x%016" PRIx64 "\n", wy.r);
  report_rel(w);
  printf("\n          with y = ");
  da_print(rwy);
  printf(" = 0x%016" PRIx64 "\n", rwy.r);
}

/* ---- the functions that go through long double ----

   The two conversions of compatibility.c, da_erf and da_tgamma
   compute in binary_fp, long double or double, with POW, ERF, TGAMMA
   and SIN, powl, erfl, tgammal and sinl of <math.h> or pow, erf,
   tgamma and sin. C bounds the error of none of these four, and a
   long double has 53, 64 or 113 bits: the results are those of one
   C library on one processor, and so would be the errors measured
   here. So compatibility.c, compiled with DA_TEST_MATH, calls
   pow_mpfr, erf_mpfr, tgamma_mpfr and sin_mpfr in their place,
   which this program defines, correctly rounded by MPFR.
   The results then depend on the significand of binary_fp alone,
   and so do the bounds of compatibility.h, which assume four
   such functions: these sections check them, for 53 bits too in
   test-math-random-double, built with DA_BINARY_FP_DOUBLE. Nothing
   here tells what the functions of compatibility.c make of an
   actual <math.h>. fma, ilogb, llrint and ldexp stay the library's:
   IEC 60559 leaves them no error to have, and MPFR's would only be
   slower, for fewer arguments checked in the same time. */

/* The significand and the epsilon of binary_fp, and MPFR's
   conversions of one, the nearest. */
#define FP_MANT_DIG                                                 \
  _Generic((binary_fp)0, double: DBL_MANT_DIG,                      \
           long double: LDBL_MANT_DIG)
#define FP_EPSILON                                                  \
  _Generic((binary_fp)0, double: DBL_EPSILON,                       \
           long double: LDBL_EPSILON)
static void fp_set(mpfr_t t, binary_fp x) {
  _Generic(x, double: mpfr_set_d, long double: mpfr_set_ld)(
      t, x, MPFR_RNDN);
}
static binary_fp fp_get(mpfr_t t) {
  return _Generic((binary_fp)0, double: mpfr_get_d,
                  long double: mpfr_get_ld)(t, MPFR_RNDN);
}

/* f(x), rounded to the significand of a binary_fp, whose exponents
   all the results here fit, or overflow to an infinity. */
static binary_fp fp_fn(int (*f)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t),
                       binary_fp x) {
  mpfr_t t;
  mpfr_init2(t, FP_MANT_DIG);
  fp_set(t, x);
  f(t, t, MPFR_RNDN);
  x = fp_get(t);
  mpfr_clear(t);
  return x;
}

binary_fp erf_mpfr(binary_fp x) { return fp_fn(mpfr_erf, x); }
binary_fp tgamma_mpfr(binary_fp x) { return fp_fn(mpfr_gamma, x); }
binary_fp sin_mpfr(binary_fp x) { return fp_fn(mpfr_sin, x); }

binary_fp pow_mpfr(binary_fp x, binary_fp y) {
  mpfr_t t, u;
  mpfr_inits2(FP_MANT_DIG, t, u, (mpfr_ptr)0);
  fp_set(t, x);
  fp_set(u, y);
  mpfr_pow(t, t, u, MPFR_RNDN);
  x = fp_get(t);
  mpfr_clears(t, u, (mpfr_ptr)0);
  return x;
}

/* What a rounding to the significand of a binary_fp costs at most
   in ULPs of a da, 2^-FP_MANT_DIG of a result of up to HI + 1/2
   ULPs, 4.0032e16, and the bound of compatibility.h for n of
   them. */
#define LD_ROUNDING (4.0032e16 * (FP_EPSILON / 2))
#define LD_BOUND(n) (0.55 + (n) * LD_ROUNDING)

/* The largest errors found of da_of_long_double_approx, da_erf and
   da_tgamma, in ULPs of a da, in 12 runs of 500000 arguments of each
   section, and the arguments that produce them, for a significand
   of 64 bits and of 53: each section checks its own first, and
   reports it unless it finds worse. No significand else was
   searched, and its sections begin with the arguments 1.

     of_ld    0.55014  -0xa.3a89c9536852266p+144
     erf      0.55265  3.3016579414095677E-94
     tgamma   0.55515  -69.13317664869882

     of_ld    7.38551  -0x1.50eafd85aa836p+367
     erf     18.03955  -3.4163649943070902E-89
     tgamma  23.28431  -2.5128902412952766E-07

   Errors with MPFR in the place of <math.h>, as all of these
   sections: they are here for the bounds to be checked where they
   are nearest, and tell nothing of a build of compatibility.c. */
static const struct known {
  int mant_dig;
  binary_fp of_ld;
  const char *erf, *tgamma;
} knowns[] = {
  {64, -0xa.3a89c9536852266p+144L, "3.3016579414095677E-94",
   "-69.13317664869882"},
  {53, -0x1.50eafd85aa836p+367L, "-3.4163649943070902E-89",
   "-2.5128902412952766E-07"},
  {0, 1, "1", "1"},
};

/* the row of the significand of binary_fp, or the last */
static const struct known *known(void) {
  const struct known *k = knowns;
  while (k->mant_dig && k->mant_dig != FP_MANT_DIG) k++;
  return k;
}

/* n random da for long_double_of_da_approx, each m 10^e for
   int64_and_exp_of_da. Where a long double holds m and 10^|e|, which
   MPFR tells, the product or the division is the only rounding, and
   the result must be the long double nearest x; each of the two that
   it does not hold allows one long double further. Zeros and
   infinities keep their signs, a NaN gives a NaN, and
   da_of_long_double_approx must give x back from a significand of
   64 bits or more, and DA_R_NAN for a NaN from any. The count of
   long doubles is the check; the worst is reported as the others
   are, in ULPs of a long double, which ties far less often. */
static void section_to_ld(long n) {
  mpfr_t y, r, t;
  mpz_t z;
  double worst = 0;
  da at = {0};
  mpfr_init2(y, PREC);
  mpfr_inits2(FP_MANT_DIG, r, t, (mpfr_ptr)0);
  mpz_init(z);
  for (long i = 0; i < n; i++) {
    da x = coin() ? any() : either_sign(normal_rand(exp_rand()));
    binary_fp l = long_double_of_da_approx(x);
    da back = da_of_long_double_approx(l);
    da_int64_and_exp p = int64_and_exp_of_da(x);
    const char *why = 0;
    int steps = 0, may = 0;
    checks++;
    if (is_nan(x.r)) {
      if (l == l) why = "a number for a NaN";
      else if (back.r != NAN_R) why = "a NaN must come back DA_R_NAN";
    } else if (l != l) why = "NaN for a number";
    else if (!signbit(l) != !(x.r >> 63)) why = "wrong sign";
    else {
      if (!is_inf(x.r)) {
        set_u64(z, (uint64_t)(p.m < 0 ? -p.m : p.m));
        may = mpfr_set_z(t, z, MPFR_RNDN) != 0;
        may += mpfr_ui_pow_ui(t, 10, (unsigned)abs(p.e),
                              MPFR_RNDN) != 0;
      }
      fr_of(y, x);
      mpfr_set(r, y, MPFR_RNDN);
      fp_set(t, l);
      while (steps < 4 && !mpfr_equal_p(r, t)) {
        mpfr_nexttoward(r, t);
        steps++;
      }
      if (l != 0 && !is_inf(x.r)) {
        /* |l - x| in ULPs of a long double of the magnitude of x */
        mpfr_t d;
        mpfr_init2(d, PREC);
        mpfr_sub(d, t, y, MPFR_RNDN);
        mpfr_mul_2si(d, d, FP_MANT_DIG - mpfr_get_exp(y), MPFR_RNDN);
        double err = fabs(mpfr_get_d(d, MPFR_RNDN));
        mpfr_clear(d);
        if (err > worst) worst = err, at = x;
      }
      if (steps > may) why = "too far from the nearest binary_fp";
      else if (FP_MANT_DIG >= 64 && back.r != x.r)
        why = "the da does not come back";
    }
    if (unlikely(why)) {
      failure("to_ld", why);
      show("x", x);
      printf("    got = %La, %d from the nearest, %d allowed\n",
             (long double)l, steps, may);
      show("back", back);
      stop();
    }
  }
  mpfr_clears(y, r, t, (mpfr_ptr)0);
  mpz_clear(z);
  printf("%-9s %7ld checks\n", "to_ld", n);
  printf("          worst    %8.5f ULP at 0x%016" PRIx64 " = ", worst,
         at.r);
  da_print(at);
  puts("");
}

/* A long double for da_of_long_double_approx: a zero, an infinity, a
   NaN or one of the two thresholds; any significand with an exponent
   from 2^-482 to 2^434, the range of da and some more; or the long
   double nearest the midpoint of two da, or one of its two
   neighbours on either side. y is a scratch variable of PREC bits. */
static binary_fp arg_of_ld(mpfr_t y) {
  static const binary_fp s[] = {0, INFINITY, NAN, 0x1p-475, 0x1p429};
  binary_fp v;
  switch (below(8)) {
  case 0: v = s[below(5)]; break;
  case 1: case 2: case 3: {
    v = (binary_fp)(rnd() | SIGN);
    v = _Generic(v, double: ldexp, long double: ldexpl)(
        v, between(-545, 370));
    break;
  }
  default: {
    mpfr_t r;
    da x = (da){below(INF - 1)};
    mpfr_init2(r, FP_MANT_DIG);
    fr_of(y, (da){x.r + 1});
    mpfr_set(r, y, MPFR_RNDN); /* the next da, where y gets x */
    fr_of(y, x);
    mpfr_add(y, y, r, MPFR_RNDN);
    mpfr_div_2ui(y, y, 1, MPFR_RNDN);
    mpfr_set(r, y, MPFR_RNDN);
    for (int k = between(-2, 2); k; k -= k > 0 ? 1 : -1)
      if (k > 0) mpfr_nextabove(r); else mpfr_nextbelow(r);
    v = fp_get(r);
    mpfr_clear(r);
  }
  }
  return coin() ? -v : v;
}

/* known()->of_ld, then n - 1 random long doubles for
   da_of_long_double_approx: a NaN gives DA_R_NAN, and any other the
   da of its sign within the bound, which is that of the two
   roundings of the function. */
static void section_of_ld(long n) {
  const double bound = LD_BOUND(2);
  double worst = 0;
  binary_fp at = 0;
  mpfr_t y;
  mpfr_init2(y, PREC);
  for (long i = 0; i < n; i++) {
    binary_fp v = i ? arg_of_ld(y) : known()->of_ld;
    da got = da_of_long_double_approx(v);
    const char *why = 0;
    double err = 0;
    checks++;
    if (v != v) {
      if (got.r != NAN_R) why = "the result must be DA_R_NAN";
    } else if (is_nan(got.r)) why = "NaN for a number";
    else if (got.r >> 63 != !!signbit(v)) why = "wrong sign";
    else {
      fp_set(y, v);
      err = ulps(mag(got.r), y);
      if (err > worst) worst = err, at = v;
      if (err > bound) why = "error above the bound";
    }
    if (unlikely(why)) {
      failure("of_ld", why);
      printf("      x = %La\n", (long double)v);
      show("got", got);
      printf("  error %.5f, bound %.3f\n", err, bound);
      stop();
    }
  }
  mpfr_clear(y);
  printf("%-9s %7ld checks, bound %.3f\n", "of_ld", n, bound);
  printf("          worst    %8.5f ULP at %La\n", worst, (long double)at);
}

/* erf and Gamma of x. erf(±0) is ±0 and Gamma(±0) ±inf, of the
   sign of x, which fr_of drops, and Gamma of -inf and of a negative
   integer is NaN, in MPFR as in C. What they return, the inexactness
   of the other oracles, has no flag to be compared with. */
static int o_erf(mpfr_t y, da x) { return o_hyp(y, x, mpfr_erf); }
static int o_tgamma(mpfr_t y, da x) {
  fr_of(y, x);
  if (mpfr_zero_p(y)) mpfr_setsign(y, y, x.r >> 63, MPFR_RNDN);
  mpfr_gamma(y, y, MPFR_RNDN);
  return 1;
}

/* an argument for da_erf: known()->erf the first time; then any; a
   normal one below 0.04, which da_erf turns into a long double with
   10^|e| rounded from 4e-12 down; and one from there to 40, erf(x)
   rounding to 1 from 5.9 on */
static da arg_erf(void) {
  static int later;
  if (!later) return later = 1, strtoda(known()->erf, NULL);
  switch (below(4)) {
  case 0: return any();
  case 1: return either_sign(normal_rand(between(0, BIAS - 18)));
  default:
    return either_sign(normal_rand(between(BIAS - 17, BIAS - 15)));
  }
}

/* an argument for da_tgamma: known()->tgamma the first time; then
   any; a normal one below 0.04, where Gamma is 1/x; an integer up to
   100 in magnitude, a pole when negative, or one of the 1000 da on
   either side of it, where Gamma is steepest; next to 86.08, where
   it overflows; and one within ±100, the result being 0 from about
   -93.5 down */
static da arg_tgamma(void) {
  static int later;
  if (!later) return later = 1, strtoda(known()->tgamma, NULL);
  switch (below(6)) {
  case 0: return any();
  case 1: return either_sign(normal_rand(between(0, BIAS - 18)));
  case 2: {
    da x = da_of_uint64(1 + below(100));
    return either_sign(
        (da){x.r + (coin() ? 0 : below(2001) - 1000)});
  }
  case 3: {
    da t = strtoda("86.0789808474186", NULL);
    return (da){t.r + below(1001) - 500};
  }
  default: return either_sign(femto(below(100 * E15)));
  }
}

/* da_erf and da_tgamma, with the bounds of compatibility.h, for 6
   and 15 roundings of a long double. Their inexact flag tells
   nothing, as the header says, and is not looked at. */
static const struct fn ld[] = {
  {"erf", da_erf, o_erf, arg_erf, LD_BOUND(6), NULL},
  {"tgamma", da_tgamma, o_tgamma, arg_tgamma, LD_BOUND(15), NULL},
};

int main(int argc, char **argv) {
  long n = setup(argc, argv, 2000);
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  /* a probe of each file: the sines, the arctangent and the
     logarithm of 2 */
  da two = da_of_uint64(2);
  da_inexact = 0;
  da_sind(two);
  inexact_deg = da_inexact;
  da_inexact = 0;
  da_sin(da_of_uint64_and_exp(1, -2));
  inexact_radians = da_inexact;
  da_inexact = 0;
  da_atan(two);
  inexact_inv = da_inexact;
  da_inexact = 0;
  da_log10(two);
  inexact_log = da_inexact;
  da_inexact = 0;
  da_div(two, da_of_uint64(3));
  inexact_arith = da_inexact;
  printf("seed %" PRIu64 ", inexact flag %s in direct_deg.c, %s in "
         "direct_rad.c, %s in inv_trig.c, %s in log.c, %s in "
         "dec-alpha.c\n", seed,
         inexact_deg ? "on" : "off", inexact_radians ? "on" : "off",
         inexact_inv ? "on" : "off", inexact_log ? "on" : "off",
         inexact_arith ? "on" : "off");
  /* the rest of the library, unless binary_fp is double instead of
     long double, the only difference with the build without
     DA_BINARY_FP_DOUBLE */
  if (_Generic((binary_fp)0, long double: 1, default: 0)) {
    section_trig(n);
    for (size_t i = TAN + 1; i < sizeof fns / sizeof *fns; i++)
      section(&fns[i], n);
    section_n(&compound, n);
    section_n(&rootn, n);
    section_n(&rootnm1, n);
    section_powr(n);
    section_atan2(&atan2d, n);
    section_atan2(&atan2_rad, n);
    for (size_t i = 0; i < sizeof hyp / sizeof *hyp; i++)
      section(&hyp[i], n);
  }
  section_to_ld(n);
  section_of_ld(n);
  for (size_t i = 0; i < sizeof ld / sizeof *ld; i++)
    section(&ld[i], n);
  printf("math: %ld checks, all passed\n", checks);
  return 0;
}
