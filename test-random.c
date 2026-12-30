/* Random tests for dec-alpha.c and compatibility.c, with GMP
   rationals as the oracle. Every result of the library is compared
   with the correct rounding of the exact rational result, which the
   function nearest() computes from the format's definition alone,
   without any arithmetic of its own; pow, with C's rules applied to
   da_powr, whose accuracy test-math-random checks. Operands are drawn
   at random, uniformly or constructed around the hard cases: ties,
   decade boundaries, cancellation, subnormals, overflow. The printing
   functions are compared with glibc's printf instead. The inexact flag
   is compared with the oracle's when the library was built with it,
   and checked to stay clear otherwise. The first failure stops the
   test. The fixed tests, with expected results written by hand, are
   in test-fixed.c.

   Build: cc -std=c11 -O2 test-random.c libdec-alpha.a -lgmp -lm
          or with libdec-alpha-inexact.a
   Usage: ./test-random [seed] [count]
          (defaults: the time in seconds since 1970, and 2000) */

#include <limits.h>
#include <math.h>
#include <string.h>
#include "test-random.h"
#include "compatibility.h"

/* internal to the library, declared in internal.h, whose other names
   would clash with those of the oracle */
da da_of_uint64_and_biased_exp(uint64_t i, int exp, uint64_t sign);

static long ties; /* exact midpoints met by nearest() */
/* the oracle's inexact flag, raised by nearest() as the library raises
   da_inexact, and compared with it by check() after a rounding
   operation */
static int o_inexact;

/* The sign of s - key(r), where key(r) is z(r), or z(r)^2 in square
   mode. */
static int key_cmp(uint64_t r, const mpq_t s, int square, mpz_t z) {
  z_of(z, r);
  if (square) mpz_mul(z, z, z);
  return mpq_cmp_z(s, z);
}

/* The oracle: the representation of the non-negative value nearest to q,
   ties to even, or INF when q rounds beyond the largest finite value. In
   square mode, nearest to sqrt(q) instead. Works by binary search over the
   representations, relying only on the encoding being monotone (which
   test_roundtrip checks). The even representation among two neighbours is
   the even integer: LO is odd and each decade holds 2^55 significands, so
   the parity of a representation is that of its significand. */
static uint64_t nearest(const mpq_t q, int square) {
  mpq_t s;
  mpz_t z, zm;
  mpq_init(s);
  mpz_inits(z, zm, NULL);
  /* s is q at the scale of z: q * 10^142, or q * 10^284 in square mode */
  mpq_set_z(s, pow10z[square ? 2 * BIAS : BIAS]);
  mpq_mul(s, s, q);
  uint64_t lo = 0, hi = INF, res;
  if (key_cmp(INF, s, square, z) >= 0) {
    res = INF;
    o_inexact = 1;
  }
  else {
    while (hi - lo > 1) {
      uint64_t mid = lo + (hi - lo) / 2;
      if (key_cmp(mid, s, square, z) >= 0) lo = mid; else hi = mid;
    }
    /* key(lo) <= s < key(hi): the result is exact, and lo, when key(lo)
       is s. Otherwise compare with the midpoint m = (v(lo)+v(hi))/2: 2s
       against z(lo)+z(hi), or in square mode 4s against (z(lo)+z(hi))^2,
       which is four times the square of the midpoint. */
    o_inexact |= key_cmp(lo, s, square, z) != 0;
    z_of(z, lo);
    z_of(zm, hi);
    mpz_add(zm, zm, z);
    if (square) {
      mpz_mul(zm, zm, zm);
      mpq_mul_2exp(s, s, 2);
    }
    else
      mpq_mul_2exp(s, s, 1);
    int c = mpq_cmp_z(s, zm);
    if (c == 0) ties++;
    res = c < 0 || c == 0 && lo % 2 == 0 ? lo : hi;
  }
  mpq_clear(s);
  mpz_clears(z, zm, NULL);
  return res;
}

/* nearest to m * 10^(e-142) */
static da mk(uint64_t m, int e) {
  mpz_t z;
  mpq_t q;
  mpz_init(z);
  mpq_init(q);
  set_u64(z, m);
  set_q(q, z, e - BIAS);
  da d = (da){nearest(q, 0)};
  mpz_clear(z);
  mpq_clear(q);
  return d;
}

/* ---- oracles for the operations, following the README ---- */

static da o_add(da dx, da dy) {
  uint64_t x = dx.r, y = dy.r;
  if (is_nan(x)) return dx;
  if (is_nan(y)) return dy;
  if (is_inf(x) && is_inf(y)) return x == y ? dx : (da){DA_R_NAN};
  if (is_inf(x)) return dx;
  if (is_inf(y)) return dy;
  mpq_t qx, qy;
  mpq_inits(qx, qy, NULL);
  q_of(qx, mag(x));
  if (x & SIGN) mpq_neg(qx, qx);
  q_of(qy, mag(y));
  if (y & SIGN) mpq_neg(qy, qy);
  mpq_add(qx, qx, qy);
  /* an exact zero is +0 unless both operands are -0; a nonzero sum cannot
     round to zero, all values being multiples of the smallest subnormal */
  int neg = mpq_sgn(qx) ? mpq_sgn(qx) < 0 : x == SIGN && y == SIGN;
  mpq_abs(qx, qx);
  da d = signed_da(nearest(qx, 0), neg);
  mpq_clears(qx, qy, NULL);
  return d;
}

static da o_mul(da dx, da dy) {
  uint64_t x = dx.r, y = dy.r;
  if (is_nan(x)) return dx;
  if (is_nan(y)) return dy;
  int neg = ((x ^ y) & SIGN) != 0;
  if (is_inf(x) || is_inf(y)) {
    if (mag(x) == 0 || mag(y) == 0) return (da){DA_R_NAN};
    return signed_da(INF, neg);
  }
  mpq_t qx, qy;
  mpq_inits(qx, qy, NULL);
  q_of(qx, mag(x));
  q_of(qy, mag(y));
  mpq_mul(qx, qx, qy);
  da d = signed_da(nearest(qx, 0), neg);
  mpq_clears(qx, qy, NULL);
  return d;
}

static da o_div(da dx, da dy) {
  uint64_t x = dx.r, y = dy.r;
  if (is_nan(x)) return dx;
  if (is_nan(y)) return dy;
  int neg = ((x ^ y) & SIGN) != 0;
  uint64_t mx = mag(x), my = mag(y);
  if (mx == INF && my == INF || mx == 0 && my == 0) return (da){DA_R_NAN};
  if (mx == INF || my == 0) return signed_da(INF, neg);
  if (my == INF || mx == 0) return signed_da(0, neg);
  mpq_t qx, qy;
  mpq_inits(qx, qy, NULL);
  q_of(qx, mx);
  q_of(qy, my);
  mpq_div(qx, qx, qy);
  da d = signed_da(nearest(qx, 0), neg);
  mpq_clears(qx, qy, NULL);
  return d;
}

/* x × y / z: the first NaN, then the infinite and zero operands, which
   push the result up or down, NaN when both ways, and else the
   quotient of the exact rationals */
static da o_muldiv(da dx, da dy, da dz) {
  uint64_t x = dx.r, y = dy.r, z = dz.r;
  if (is_nan(x)) return dx;
  if (is_nan(y)) return dy;
  if (is_nan(z)) return dz;
  int neg = ((x ^ y ^ z) & SIGN) != 0;
  uint64_t mx = mag(x), my = mag(y), mz = mag(z);
  int up = mx == INF || my == INF || mz == 0;
  int down = mx == 0 || my == 0 || mz == INF;
  if (up && down) return (da){DA_R_NAN};
  if (up || down) return signed_da(up ? INF : 0, neg);
  mpq_t qx, qy;
  mpq_inits(qx, qy, NULL);
  q_of(qx, mx);
  q_of(qy, my);
  mpq_mul(qx, qx, qy);
  q_of(qy, mz);
  mpq_div(qx, qx, qy);
  da d = signed_da(nearest(qx, 0), neg);
  mpq_clears(qx, qy, NULL);
  return d;
}

static da o_sqrt(da dx) {
  uint64_t x = dx.r;
  if (is_nan(x) || mag(x) == 0 || x == INF) return dx;
  if (x & SIGN) return (da){DA_R_NAN};
  mpq_t q;
  mpq_init(q);
  q_of(q, x);
  da d = (da){nearest(q, 1)};
  mpq_clear(q);
  return d;
}

/* x - n y for the integer n nearest x / y, ties to even. The result is
   exact, which nearest() confirms by leaving the flag clear, and a zero
   has the sign of x. */
static da o_remainder(da dx, da dy) {
  uint64_t x = dx.r, y = dy.r;
  if (is_nan(x)) return dx;
  if (is_nan(y)) return dy;
  if (is_inf(x) || mag(y) == 0) return (da){DA_R_NAN};
  if (is_inf(y)) return dx;
  mpq_t qx, qy, t;
  mpz_t n, r;
  mpq_inits(qx, qy, t, NULL);
  mpz_inits(n, r, NULL);
  q_of(qx, mag(x));
  if (x & SIGN) mpq_neg(qx, qx);
  q_of(qy, mag(y));
  mpq_div(t, qx, qy);
  /* n = floor(x / y), then up when the fraction r / den exceeds a
     half, or equals it and n is odd */
  mpz_fdiv_qr(n, r, mpq_numref(t), mpq_denref(t));
  mpz_mul_2exp(r, r, 1);
  int c = mpz_cmp(r, mpq_denref(t));
  if (c == 0) ties++;
  if (c > 0 || c == 0 && mpz_odd_p(n)) mpz_add_ui(n, n, 1);
  mpq_set_z(t, n);
  mpq_mul(t, t, qy);
  mpq_sub(qx, qx, t);
  int neg = mpq_sgn(qx) ? mpq_sgn(qx) < 0 : (x & SIGN) != 0;
  mpq_abs(qx, qx);
  da d = signed_da(nearest(qx, 0), neg);
  mpq_clears(qx, qy, t, NULL);
  mpz_clears(n, r, NULL);
  return d;
}

/* x * y + z from the exact rational, with the sign rules of addition:
   the first NaN operand if any, and a special z alone is the result,
   the product not rounding. */
static da o_fma(da dx, da dy, da dz) {
  uint64_t x = dx.r, y = dy.r, z = dz.r;
  if (mag(x) > INF) return dx;
  if (mag(y) > INF) return dy;
  if (mag(z) > INF) return dz;
  if (mag(x) == INF || mag(y) == INF) return o_add(o_mul(dx, dy), dz);
  if (mag(z) == INF) return dz;
  mpq_t q, t;
  mpq_inits(q, t, NULL);
  q_of(q, mag(x));
  q_of(t, mag(y));
  mpq_mul(q, q, t);
  if ((x ^ y) & SIGN) mpq_neg(q, q);
  q_of(t, mag(z));
  if (z & SIGN) mpq_neg(t, t);
  mpq_add(q, q, t);
  int neg = mpq_sgn(q) ? mpq_sgn(q) < 0 : ((x ^ y) & z & SIGN) != 0;
  mpq_abs(q, q);
  da d = signed_da(nearest(q, 0), neg);
  mpq_clears(q, t, NULL);
  return d;
}

/* x * y * 10^z from the exact rational, y being of magnitude my,
   negative when yneg, and a positive zero when my is 0 */
static da o_mul_magnitude(da dx, uint64_t my, int yneg, int e) {
  uint64_t x = dx.r;
  if (is_nan(x)) return dx;
  int neg = ((x & SIGN) != 0) != yneg;
  if (is_inf(x)) return my ? signed_da(INF, neg) : (da){DA_R_NAN};
  /* beyond these, a nonzero result is infinite or zero whatever x and y
     are, as it already is at them */
  if (e > 400) e = 400;
  if (e < -400) e = -400;
  mpz_t n;
  mpq_t q, t;
  mpz_init(n);
  mpq_inits(q, t, NULL);
  q_of(q, mag(x));
  set_u64(n, my);
  set_q(t, n, e);
  mpq_mul(q, q, t);
  da d = signed_da(nearest(q, 0), neg);
  mpz_clear(n);
  mpq_clears(q, t, NULL);
  return d;
}

static da o_mul_int64(da dx, int64_t y, int e) {
  return o_mul_magnitude(dx, y < 0 ? -(uint64_t)y : (uint64_t)y, y < 0,
                         e);
}

static da o_mul_uint64(da dx, uint64_t y, int e) {
  return o_mul_magnitude(dx, y, 0, e);
}

/* whether mode rounds a value of sign neg away from zero when it is
   directed */
static int o_away(int mode, int neg) {
  return mode == DA_AWAY_FROM_ZERO
         || mode == (neg ? DA_TOWARD_NEGATIVE : DA_TOWARD_POSITIVE);
}

/* n = |x| / 10^e rounded to an integer in the direction of mode, x being
   finite and e between -300 and 300 */
static void o_round_int(mpz_t n, da dx, int e, int mode) {
  uint64_t x = dx.r;
  mpq_t q;
  mpz_t r;
  mpq_init(q);
  mpz_init(r);
  q_of(q, mag(x));
  if (e >= 0) mpz_mul(mpq_denref(q), mpq_denref(q), pow10z[e]);
  else mpz_mul(mpq_numref(q), mpq_numref(q), pow10z[-e]);
  mpq_canonicalize(q); // q is now |x| / 10^e
  mpz_fdiv_qr(n, r, mpq_numref(q), mpq_denref(q));
  o_inexact |= mpz_sgn(r) != 0;
  mpz_mul_2exp(r, r, 1);
  int c = mpz_cmp(r, mpq_denref(q));
  if (c == 0) ties++;
  int up;
  switch (mode) {
  case DA_TIES_TO_EVEN: up = c > 0 || c == 0 && mpz_odd_p(n); break;
  case DA_TIES_TO_AWAY: up = c >= 0; break;
  default: up = o_away(mode, (x & SIGN) != 0) && mpz_sgn(r) != 0;
  }
  if (up) mpz_add_ui(n, n, 1);
  mpq_clear(q);
  mpz_clear(r);
}

/* the multiple of 10^e next to x in the direction of mode, then rounded */
static da o_quantize(da dx, int e, int mode) {
  uint64_t x = dx.r;
  int neg = (x & SIGN) != 0;
  if (mag(x) >= INF) return dx;
  /* beyond these, every value is a multiple of 10^e, or below 10^e / 2,
     and 10^e is beyond the largest finite value */
  if (e < -300) return dx;
  if (e > 300) {
    o_inexact |= mag(x) != 0;
    return (da){mag(x) && o_away(mode, neg) ? x & SIGN | INF : x & SIGN};
  }
  mpq_t q;
  mpz_t n;
  mpq_init(q);
  mpz_init(n);
  o_round_int(n, dx, e, mode);
  set_q(q, n, e);
  da d = signed_da(nearest(q, 0), neg);
  mpq_clear(q);
  mpz_clear(n);
  return d;
}

_Static_assert(LONG_MAX == INT64_MAX, "GMP's long is int64_t");

/* x / 10^e rounded to an integer in the direction of mode, saturated to
   the range of int64_t, NaN giving -INT64_MAX */
static int64_t o_int64_of_da(da dx, int e, int mode) {
  uint64_t x = dx.r;
  int neg = (x & SIGN) != 0;
  int64_t sat = neg ? INT64_MIN : INT64_MAX;
  o_inexact |= mag(x) > 0 && (mag(x) >= INF || e < -300 || e > 300);
  if (mag(x) > INF) return -INT64_MAX;
  if (mag(x) == INF) return sat;
  if (mag(x) == 0) return 0;
  /* beyond these, |x| / 10^e is at least 10^158, or below 1/2 */
  if (e < -300) return sat;
  if (e > 300) return o_away(mode, neg) ? (neg ? -1 : 1) : 0;
  mpz_t n;
  mpz_init(n);
  o_round_int(n, dx, e, mode);
  if (neg) mpz_neg(n, n);
  int64_t i = sat;
  if (mpz_fits_slong_p(n)) i = mpz_get_si(n);
  else o_inexact = 1;
  mpz_clear(n);
  return i;
}

/* ---- reporting ---- */

/* whether the library was built with DA_INEXACT and with
   DA_INEXACT_PRINTF: main probes it. If so, the flag must be raised
   exactly when the oracle raises its own, and otherwise it must never
   be touched. */
static int inexact_arith, inexact_printf;
static int flagged; /* set by ROUNDING for check() to compare the flags */

/* got, the result of op on x and on y and z when they are not null,
   must be want, with the inexact flag of the oracle in a rounding
   operation */
static void check(const char *op, da x, const da *y, const da *z,
                  da got, da want) {
  checks++;
  int want_flag = inexact_arith && o_inexact;
  int flag_ok = !flagged || da_inexact == want_flag;
  if (likely(got.r == want.r && flag_ok)) return;
  failure(op, got.r != want.r ? "wrong result" : "wrong inexact flag");
  show("x", x);
  if (y) show("y", *y);
  if (z) show("z", *z);
  show("got", got);
  show("want", want);
  if (!flag_ok)
    printf("  inexact flag %d, want %d\n", da_inexact, want_flag);
  stop();
}

static void check1(const char *op, da x, da got, da want) {
  check(op, x, NULL, NULL, got, want);
}

static void check2(const char *op, da x, da y, da got, da want) {
  check(op, x, &y, NULL, got, want);
}

static void check3(const char *op, da x, da y, da z, da got, da want) {
  check(op, x, &y, &z, got, want);
}

/* The check of an operation that rounds: both inexact flags are cleared
   before the library and the oracle run, in whichever order the
   arguments are evaluated, and check() compares them. */
#define ROUNDING(check_call) \
  (da_inexact = o_inexact = 0, flagged = 1, check_call, flagged = 0)

/* ---- random inputs ---- */

/* a magnitude (no sign bit), finite, infinite or NaN */
static uint64_t mag_rand(void) {
  int c = (int)below(8), e = exp_rand(); /* cases 3, 5, default */
  switch (c) {
  case 0: return rnd() >> 1; /* anything, NaNs included */
  case 1: return below(INF + 1); /* uniform in representation */
  case 2: return below(LO); /* zero or subnormal */
  case 3: return enc(sd_edge(), e).r;
  case 4: return normal_rand(between(120, 165)).r; /* 1e-22 .. 1e23 */
  case 5: return mk(1 + below(999), e).r; /* 1 to 3 digits */
  case 6: {
    static const uint64_t s[] = {0, 1, 2, LO - 1, LO, INF - 1, INF, NAN_R};
    return coin() ? s[below(8)] : INF + 1 + below(1000);
  }
  default: return enc(sd_shaped(), e).r;
  }
}

static da da_rand(void) { return either_sign((da){mag_rand()}); }
static da finite_rand(void) {
  uint64_t m;
  do m = mag_rand(); while (m >= INF);
  return either_sign((da){m});
}
static da special_rand(void) {
  static const uint64_t s[] = {0, SIGN, INF, INF | SIGN, NAN_R};
  return coin() ? (da){s[below(5)]}
                : either_sign((da){INF + 1 + below(1 << 20)});
}

/* ---- the tests ---- */

/* The oracle must send each finite value back to its representation. This
   checks the decoding against the binary search, and the encoding's
   monotonicity, on which everything else relies. */
static void test_roundtrip(long n) {
  mpq_t q;
  mpq_init(q);
  for (long i = 0; i < n; i++) {
    uint64_t r = below(INF + 1);
    if (coin()) r = mag_rand() % (INF + 1);
    q_of(q, r);
    check1("oracle roundtrip", (da){r}, (da){nearest(q, 0)}, (da){r});
  }
  mpq_clear(q);
}

static void test_of_uint64(long n) {
  for (long i = 0; i < n; i++) {
    uint64_t v;
    switch (i % 5) {
    case 0: v = rnd(); break;
    case 1: v = coin() ? below(1000000) : rnd_shr((int)below(64)); break;
    case 2:
      v = 10 * (LO + below(UINT64_C(20000000000000000) - LO)) + 5;
      break;
    case 3:
      v = HI + between(1, 9);
      v *= mpz_get_ui(pow10z[below(3)]);
      break;
    default: v = sd_edge(); v *= mpz_get_ui(pow10z[below(4)]); break;
    }
    int e = i % 3 == 0 ? exp_rand() : between(0, 2) * 127;
    ROUNDING(check2("of_uint64_and_biased_exp", (da){v},
                    (da){(uint64_t)e},
                    da_of_uint64_and_biased_exp(v, e, 0), mk(v, e)));
    /* the exponents of the representation, past both of its ends, and
       up to +-2^29, the oracle stopping at +-400, where the result is
       as far out of range as beyond */
    int f = i % 7 == 0 ? (coin() ? e_any() : between(-1, 1) * E_MAX)
          : i % 7 == 1 ? between(-180, -130)
          : i % 7 == 2 ? between(100, 135) : e - BIAS;
    int fo = f < -400 ? -400 : f > 400 ? 400 : f;
    ROUNDING(check2("of_uint64_and_exp", (da){v},
                    (da){(uint64_t)(int64_t)f},
                    da_of_uint64_and_exp(v, f), mk(v, fo + BIAS)));
    if (i % 4 == 0)
      ROUNDING(check1("of_uint64", (da){v}, da_of_uint64(v),
                      mk(v, BIAS)));
    /* the same values with a sign, and the ends of int64_t */
    static const int64_t ends[] = {0, 1, -1, INT64_MIN, INT64_MAX};
    int64_t w = (int64_t)(v > INT64_MAX ? v >> 1 : v);
    if (coin()) w = -w;
    if (i % 32 == 1) w = ends[below(5)];
    uint64_t a = w < 0 ? -(uint64_t)w : (uint64_t)w;
    ROUNDING(check2("of_int64_and_exp", (da){(uint64_t)w},
                    (da){(uint64_t)(int64_t)f},
                    da_of_int64_and_exp(w, f),
                    signed_da(mk(a, fo + BIAS).r, w < 0)));
    if (i % 4 == 1)
      ROUNDING(check1("of_int64", (da){(uint64_t)w}, da_of_int64(w),
                      signed_da(mk(a, BIAS).r, w < 0)));
  }
}

/* int64_and_exp_of_da gives the significand and the exponent of the
   representation, signed, which da_of_int64_and_exp turns back into
   x, -0 giving +0, and da_ilogb the k with 10^k <= |x| < 10^(k+1).
   Neither raises the inexact flag, but da_ilogb does on its three
   special results. One x in four is a power of ten or a neighbour. */
static void test_int64_and_exp(long n) {
  mpz_t z, w;
  mpz_inits(z, w, NULL);
  for (long i = 0; i < n; i++) {
    da x = da_rand();
    if (i % 4 == 0) {
      x = mk(1, between(0, 270));
      x = either_sign((da){x.r + between(-1, 1)});
    }
    uint64_t r = mag(x.r);
    da_inexact = 0;
    da_int64_and_exp p = int64_and_exp_of_da(x);
    int flag = da_inexact;
    da_inexact = 0;
    int k = da_ilogb(x), k_flag = da_inexact;
    da_inexact = 0;
    da back = da_of_int64_and_exp(p.m, p.e);
    int back_flag = da_inexact;
    uint64_t am = p.m < 0 ? -(uint64_t)p.m : (uint64_t)p.m;
    int ok = !flag && (p.m < 0) == (r != 0 && x.r >> 63);
    int want_k;
    if (r >= INF) {
      ok &= p.e == 113 && am == r - INF + LO;
      want_k = r == INF ? INT_MAX : -INT_MAX;
      ok &= back.r == (INF | x.r & SIGN)
            && back_flag == inexact_arith;
    }
    else {
      /* the value, and the one representation of it */
      ok &= p.e >= -BIAS && p.e <= 112 && am <= HI
            && (p.e == -BIAS || am >= LO);
      z_of(z, r);
      if (ok) {
        set_u64(w, am);
        mpz_mul(w, w, pow10z[p.e + BIAS]);
        ok &= mpz_cmp(z, w) == 0;
      }
      ok &= back.r == (r ? x.r : 0) && !back_flag;
      want_k = INT_MIN;
      for (int j = 0; r && j <= 270; j++)
        if (mpz_cmp(z, pow10z[j]) >= 0) want_k = j - BIAS;
    }
    ok &= k == want_k
          && k_flag == (inexact_arith && (r == 0 || r >= INF));
    checks++;
    if (unlikely(!ok)) {
      failure("int64_and_exp_of_da, da_of_int64_and_exp or da_ilogb",
              "wrong result or inexact flag");
      show("x", x);
      printf("  m %" PRId64 ", e %d, inexact flag %d\n"
             "  ilogb %d, want %d, inexact flag %d\n",
             p.m, p.e, flag, k, want_k, k_flag);
      show("back", back);
      printf("  inexact flag %d\n", back_flag);
      stop();
    }
  }
  mpz_clears(z, w, NULL);
}

static void test_add(long n) {
  for (long i = 0; i < n; i++) {
    da x, y;
    int e;
    switch (i % 7) {
    case 0: x = da_rand(); y = da_rand(); break;
    case 1: /* exact or near cancellation */
      x = finite_rand();
      y = signed_da(mag(x.r) + below(3) - (mag(x.r) > 0), !(x.r & SIGN));
      break;
    case 2: /* y is half a unit of x, or less: ties and near-ties */
      e = between(1, 254);
      x = either_sign(normal_rand(e));
      e -= coin() ? 1 : between(1, 4);
      y = either_sign(mk(coin() ? 5 : between(1, 9), e));
      break;
    case 3: /* around a decade boundary */
      e = between(1, 254);
      x = either_sign(enc(coin() ? HI : LO, e));
      e -= coin();
      y = either_sign(mk(between(1, 9), e));
      break;
    case 4: /* exponent gaps around the cutoff */
      e = between(20, 254);
      x = either_sign(enc(coin() ? sd_edge() : sd_rand(), e));
      e -= between(14, 19);
      y = either_sign(enc(coin() ? sd_edge() : sd_rand(), e));
      break;
    case 5: /* subnormals and the lowest decades */
      x = either_sign((da){below(LO)});
      y = either_sign(coin() ? (da){below(LO)}
                             : normal_rand(between(0, 2)));
      break;
    default: x = special_rand(); y = da_rand(); break;
    }
    ROUNDING(check2("add", x, y, da_add(x, y), o_add(x, y)));
    ROUNDING(check2("add", y, x, da_add(y, x), o_add(y, x)));
    /* x - y is x + -y, but for a NaN y, returned unchanged */
    ROUNDING(check2("sub", x, y, da_sub(x, y),
                    o_add(x, is_nan(y.r) ? y : da_neg(y))));
  }
}

static void test_mul(long n) {
  for (long i = 0; i < n; i++) {
    da x, y;
    int e1, e2;
    switch (i % 7) {
    case 0: x = da_rand(); y = da_rand(); break;
    case 1: /* (2t+1) * 5 = 10t + 5, the midpoint between t and t+1, of
               biased exponent e1 + e2 - BIAS + 1 */
      exps(&e1, &e2, 1, BIAS - 1, BIAS + 253);
      x = either_sign(
        enc(2 * (LO + below(UINT64_C(20000000000000000) - LO)) + 1, e1));
      y = either_sign(mk(5, e2));
      break;
    case 2: /* decade boundaries: HI * m, LO * m, 2 * 20015998343868873 */
      exps(&e1, &e2, 1, BIAS - 1, BIAS + 253);
      x = either_sign(enc(sd_edge(), e1));
      y = either_sign(mk(between(1, 99), e2));
      break;
    case 3: /* subnormal results */
      exps(&e1, &e2, 1, 100, 145);
      x = either_sign(enc(coin() ? sd_edge() : sd_rand(), e1));
      y = either_sign(enc(coin() ? sd_edge() : sd_rand(), e2));
      break;
    case 4: /* near overflow */
      exps(&e1, &e2, 1, 372, 384);
      x = either_sign(enc(coin() ? sd_edge() : sd_rand(), e1));
      y = either_sign(enc(coin() ? sd_edge() : sd_rand(), e2));
      break;
    case 5: /* a subnormal operand */
      x = either_sign((da){below(LO)});
      y = either_sign(normal_rand(between(200, 254)));
      break;
    default: x = special_rand(); y = da_rand(); break;
    }
    ROUNDING(check2("mul", x, y, da_mul(x, y), o_mul(x, y)));
    ROUNDING(check2("mul", y, x, da_mul(y, x), o_mul(y, x)));
  }
}

static void test_div(long n) {
  for (long i = 0; i < n; i++) {
    da x, y;
    int e1, e2;
    switch (i % 7) {
    case 0: x = da_rand(); y = da_rand(); break;
    case 1: { /* (2t+1) 2^(k-1) / 2^k = t + 1/2, a midpoint, of biased
                 exponent BIAS + e1 - e2 */
      int k = between(1, 3);
      uint64_t t =
        LO + below(UINT64_C(40000000000000000) / (2 << (k - 1)) - LO);
      exps(&e1, &e2, -1, -BIAS, 254 - BIAS);
      x = either_sign(enc((2 * t + 1) << (k - 1), e1));
      y = either_sign(mk(UINT64_C(1) << k, e2));
      break;
    }
    case 2: /* decade boundaries, including 20015998343868873 / 5 */
      exps(&e1, &e2, -1, -BIAS, 254 - BIAS);
      x = either_sign(enc(sd_edge(), e1));
      y = either_sign(mk(between(1, 99), e2));
      break;
    case 3: /* subnormal divisor or dividend */
      x = either_sign((da){1 + below(LO - 1)});
      e1 = exp_rand();
      y = either_sign(enc(coin() ? sd_edge() : sd_rand(), e1));
      break;
    case 4: /* results near the underflow and overflow thresholds */
      if (coin()) exps(&e1, &e2, -1, -17 - 127, 2 - 127);
      else exps(&e1, &e2, -1, 252 - 127, 256 - 127);
      x = either_sign(enc(coin() ? sd_edge() : sd_rand(), e1));
      y = either_sign(enc(coin() ? sd_edge() : sd_rand(), e2));
      break;
    case 5: /* exact quotients: m * y / y */
      y = finite_rand();
      x = o_mul(y, mk(between(1, 999), BIAS));
      break;
    default: x = special_rand(); y = da_rand(); break;
    }
    ROUNDING(check2("div", x, y, da_div(x, y), o_div(x, y)));
    ROUNDING(check2("div", y, x, da_div(y, x), o_div(y, x)));
  }
}

static int clamp_exp(int e) { return e < 0 ? 0 : e > 254 ? 254 : e; }

/* a subnormal: of a few digits, any, or a power of ten times 1 to 3 */
static da subnormal_rand(void) {
  switch (below(3)) {
  case 0: return (da){1 + below(999)};
  case 1: return (da){1 + below(LO - 1)};
  default: {
    uint64_t m = 1 + below(3);
    return (da){m * mpz_get_ui(pow10z[below(16)])};
  }
  }
}

static void test_muldiv(long n) {
  for (long i = 0; i < n; i++) {
    da x, y, z;
    int e1 = exp_rand(), e2 = exp_rand(), e3, t;
    switch (i % 9) {
    case 0: x = da_rand(); y = da_rand(); z = da_rand(); break;
    case 1:
      x = finite_rand(); y = finite_rand(); z = finite_rand();
      break;
    case 2: /* the result in range, or near its ends */
      t = coin() ? between(0, 254)
                 : coin() ? between(-20, 3) : between(250, 258);
      e3 = clamp_exp(e1 + e2 - t);
      e2 = clamp_exp(t + e3 - e1);
      x = either_sign(enc(coin() ? sd_edge() : sd_shaped(), e1));
      y = either_sign(enc(coin() ? sd_edge() : sd_rand(), e2));
      z = either_sign(enc(coin() ? sd_edge() : sd_rand(), e3));
      break;
    case 3: /* x × y far out of range, the quotient maybe not */
      t = coin();
      x = either_sign(normal_rand(t ? between(200, 254)
                                    : between(0, 60)));
      y = either_sign(normal_rand(t ? between(200, 254)
                                    : between(0, 60)));
      z = either_sign(normal_rand(t ? between(140, 254)
                                    : between(0, 130)));
      break;
    case 4: /* subnormals in any of the places */
      t = between(1, 7);
      x = t & 1 ? subnormal_rand() : normal_rand(e1);
      y = t & 2 ? subnormal_rand() : normal_rand(e2);
      z = t & 4 ? subnormal_rand() : normal_rand(between(0, 40));
      x = either_sign(x);
      y = either_sign(y);
      z = either_sign(z);
      break;
    case 5: { /* (2t+1) × k / 2k = t + 1/2, a midpoint in a decade */
      uint64_t k = 1 + below(999);
      x = either_sign(
        enc(2 * (LO + below(UINT64_C(20000000000000000) - LO)) + 1, e1));
      y = either_sign(mk(k, between(100, 180)));
      z = either_sign(mk(2 * k, between(100, 180)));
      break;
    }
    case 6: { /* the same among subnormals */
      uint64_t k = 1 + below(999);
      e2 = between(120, 150);
      x = either_sign((da){2 * below(LO / 2 - 1) + 1});
      y = either_sign(mk(k, e2));
      z = either_sign(mk(2 * k, e2));
      break;
    }
    case 7: /* decade boundaries and small integers */
      e1 = between(1, 253);
      e2 = between(140, 144);
      e3 = between(140, 144);
      x = either_sign(enc(sd_edge(), e1));
      y = either_sign(mk(between(1, 99), e2));
      z = either_sign(mk(between(1, 99), e3));
      break;
    default: /* a zero, an infinity or a NaN in one place at least */
      x = da_rand(); y = da_rand(); z = da_rand();
      t = (int)below(3);
      if (t == 0) x = special_rand();
      else if (t == 1) y = special_rand();
      else z = special_rand();
      break;
    }
    ROUNDING(check3("muldiv", x, y, z, da_muldiv(x, y, z),
                    o_muldiv(x, y, z)));
    ROUNDING(check3("muldiv", y, x, z, da_muldiv(y, x, z),
                    o_muldiv(y, x, z)));
  }
}

static void test_sqrt(long n) {
  mpz_t z;
  mpq_t q;
  mpz_init(z);
  mpq_init(q);
  for (long i = 0; i < n; i++) {
    da x;
    switch (i % 6) {
    case 0: x = da_rand(); break;
    case 1: { /* exact squares, in a decade or subnormal */
      uint64_t a = coin() ? (uint64_t)between(63271633, 200079975)
                          : below(63271633);
      x = mk(a * a, exp_rand());
      break;
    }
    case 2: case 3: { /* the value nearest to the square of a midpoint
      (t+1/2) * 10^k, and its neighbours, at both exponent parities */
      uint64_t t = i % 6 == 2 ? sd_rand() : sd_edge();
      set_u64(z, 2 * t + 1);
      mpz_mul(z, z, z);
      int e = 2 * between(0, 126);
      set_q(q, z, e + coin() - BIAS);
      mpq_div_2exp(q, q, 2);
      x = (da){nearest(q, 0) + below(3) - 1};
      break;
    }
    case 4:
      x = (da){coin() ? below(LO) : normal_rand(between(0, 3)).r};
      break;
    default: x = coin() ? special_rand() : signed_da(mag_rand(), 1); break;
    }
    ROUNDING(check1("sqrt", x, da_sqrt(x), o_sqrt(x)));
  }
  mpz_clear(z);
  mpq_clear(q);
}

/* a and b (representations, a < b <= INF) are adjacent if the midpoint of
   their values, nudged by less than any gap, rounds to each of them */
static void check_adjacent(const char *op, da x, uint64_t a, uint64_t b) {
  mpq_t qa, qb, tiny;
  mpz_t one;
  mpq_inits(qa, qb, tiny, NULL);
  mpz_init_set_ui(one, 1);
  set_q(tiny, one, -300);
  q_of(qa, a);
  q_of(qb, b);
  mpq_add(qa, qa, qb);
  mpq_div_2exp(qa, qa, 1);
  mpq_sub(qb, qa, tiny);
  check1(op, x, (da){nearest(qb, 0)}, (da){a});
  mpq_add(qb, qa, tiny);
  check1(op, x, (da){nearest(qb, 0)}, (da){b});
  mpq_clears(qa, qb, tiny, NULL);
  mpz_clear(one);
}

static void test_succ_pred(long n) {
  for (long i = 0; i < n; i++) {
    uint64_t r = i % 2 ? mag_rand() : below(INF + 1);
    da x = {r}, nx = da_neg(x), s = da_succ(x), p = da_pred(x);
    check1("neg", x, nx, (da){r ^ SIGN});
    if (r > INF) { /* NaN */
      check1("succ", x, s, x);
      check1("pred", x, p, x);
    }
    else if (r == INF) {
      check1("succ", x, s, x);
      check_adjacent("pred", x, p.r, INF);
    }
    else {
      check_adjacent("succ", x, r, s.r);
      /* as nextDown(+0) in IEEE 754, pred(+0) is the smallest negative
         subnormal, -0 not being less than +0 */
      if (r == 0) check1("pred", x, p, (da){SIGN | 1});
      else check_adjacent("pred", x, p.r, r);
    }
    /* the negative side mirrors the positive one */
    check1("succ", nx, da_succ(nx), da_neg(p));
    check1("pred", nx, da_pred(nx), da_neg(s));
  }
}

/* The oracle for strtoda: an independent parse of the same syntax with
   every digit kept, the value being digits * 10^(exp - fraction
   digits). */
static da o_strtoda(const char *str) {
  const char *s = str;
  char c = *s;
  int neg = c == '-';
  if (c == '-' || c == '+') s++;
  char digits[400] = "0";
  int nd = 0, frac = 0;
  long scale = 0;
  for (; c = *s; s++) {
    if (c == '.') { frac = 1; continue; }
    if (c < '0' || c > '9') break;
    if (nd || c != '0') digits[nd++] = c;
    scale -= frac;
  }
  if (nd) digits[nd] = 0;
  if (c == 'e' || c == 'E') scale += strtol(s + 1, NULL, 10);
  mpz_t z;
  mpq_t q;
  mpz_init_set_str(z, digits, 10);
  mpq_init(q);
  if (scale > 400) scale = 400;
  if (scale < -400) scale = -400;
  set_q(q, z, (int)scale);
  da d = signed_da(nearest(q, 0), neg);
  mpz_clear(z);
  mpq_clear(q);
  return d;
}

static void test_strtoda(long n) {
  char buf[160];
  for (long i = 0; i < n; i++) {
    random_numeral(buf);
    char *end;
    da_inexact = o_inexact = 0;
    da got = strtoda(buf, &end);
    da want = o_strtoda(buf);
    int want_flag = inexact_arith && o_inexact;
    checks++;
    if (unlikely(got.r != want.r || *end || da_inexact != want_flag)) {
      failure("strtoda", got.r != want.r ? "wrong result"
                         : *end ? "numeral not consumed to the end"
                                : "wrong inexact flag");
      printf("  numeral \"%s\", consumed %d\n", buf, (int)(end - buf));
      show("got", got);
      show("want", want);
      printf("  inexact flag %d, want %d\n", da_inexact, want_flag);
      stop();
    }
  }
}

/* The total order, stated directly: a sign difference decides, positive
   values follow their magnitude and negative ones reverse it. */
static int o_total_order(da x, da y) {
  int nx = x.r >> 63, ny = y.r >> 63;
  if (nx != ny) return nx ? -1 : 1;
  uint64_t mx = mag(x.r), my = mag(y.r);
  return nx ? (mx < my) - (mx > my) : (mx > my) - (mx < my);
}

static int o_compare(da x, da y) {
  if (is_nan(x.r) || is_nan(y.r)) return DA_UNORDERED;
  mpq_t qx, qy;
  mpq_inits(qx, qy, NULL);
  q_of(qx, mag(x.r));
  if (x.r & SIGN) mpq_neg(qx, qx);
  q_of(qy, mag(y.r));
  if (y.r & SIGN) mpq_neg(qy, qy);
  int c = mpq_cmp(qx, qy);
  mpq_clears(qx, qy, NULL);
  return (c > 0) - (c < 0);
}

static da o_min(da x, da y) {
  if (is_nan(x.r)) return x;
  if (is_nan(y.r)) return y;
  return o_total_order(x, y) <= 0 ? x : y;
}

static da o_max(da x, da y) {
  if (is_nan(x.r)) return x;
  if (is_nan(y.r)) return y;
  return o_total_order(x, y) >= 0 ? x : y;
}

static void test_compare(long n) {
  for (long i = 0; i < n; i++) {
    da x = da_rand(), y;
    switch (i % 5) {
    case 0: y = da_rand(); break;
    case 1: y = x; break;
    case 2: y = da_neg(x); break;
    case 3: y = coin() ? da_succ(x) : da_pred(x); break;
    default: y = special_rand(); break;
    }
    if (i % 7 == 0) x = special_rand();
    check2("compare", x, y, (da){da_compare(x, y)}, (da){o_compare(x, y)});
    check2("total_order", x, y, (da){da_total_order(x, y)},
           (da){o_total_order(x, y)});
    check2("min", x, y, da_min(x, y), o_min(x, y));
    check2("max", x, y, da_max(x, y), o_max(x, y));
  }
}

static void test_fma(long n) {
  for (long i = 0; i < n; i++) {
    da x, y, z;
    int e1, e2;
    switch (i % 8) {
    case 0: x = da_rand(); y = da_rand(); z = da_rand(); break;
    case 1: /* the rounding error of a product: z cancels most of x * y */
      x = finite_rand();
      y = finite_rand();
      z = da_neg(da_mul(x, y));
      if (coin()) z = coin() ? da_succ(z) : da_pred(z);
      break;
    case 2: /* a product on a midpoint, z deciding the tie or absent */
      exps(&e1, &e2, 1, BIAS - 1, BIAS + 253);
      x = either_sign(
        enc(2 * (LO + below(UINT64_C(20000000000000000) - LO)) + 1, e1));
      y = either_sign(mk(5, e2));
      z = coin() ? either_sign((da){coin() ? 1 : mag_rand() % (INF + 1)})
                 : (da){coin() ? 0 : SIGN};
      break;
    case 3: { /* z large, the product at half a unit of z or nearby */
      int e = between(17, 254);
      z = either_sign(enc(coin() ? sd_edge() : sd_rand(), e));
      x = either_sign(mk(5, e - 1 - below(3)));
      y = either_sign(mk(1 + below(3) * 4, BIAS)); /* 1, 5 or 9 */
      if (coin()) x = coin() ? da_succ(x) : da_pred(x);
      break;
    }
    case 4: /* small products and subnormal results */
      x = either_sign((da){below(LO)});
      y = either_sign(normal_rand(between(100, 200)));
      z = either_sign(coin() ? (da){below(LO)}
                             : normal_rand(between(0, 20)));
      break;
    case 5: /* overflow region */
      exps(&e1, &e2, 1, 372, 384);
      x = either_sign(normal_rand(e1));
      y = either_sign(normal_rand(e2));
      z = either_sign(normal_rand(between(240, 254)));
      break;
    case 6: /* wide exponent gaps in both directions */
      x = either_sign(normal_rand(exp_rand()));
      y = either_sign(normal_rand(exp_rand()));
      z = either_sign(normal_rand(exp_rand()));
      break;
    default:
      x = special_rand(); y = da_rand(); z = da_rand();
      if (coin()) { da t = x; x = z; z = t; }
      break;
    }
    ROUNDING(check3("fma", x, y, z, da_fma(x, y, z), o_fma(x, y, z)));
    ROUNDING(check3("fma", y, x, z, da_fma(y, x, z), o_fma(y, x, z)));
  }
}

/* the operands of the i-th test of remainder, and of fmod */
static void remainder_operands(long i, da *px, da *py) {
  da x, y;
  int e1, e2;
  switch (i % 7) {
  case 0: x = da_rand(); y = da_rand(); break;
  case 1: /* exponents close, either above */
    exps(&e1, &e2, -1, -2, 2);
    x = either_sign(enc(coin() ? sd_edge() : sd_rand(), e1));
    y = either_sign(enc(coin() ? sd_shaped() : sd_rand(), e2));
    break;
  case 2: { /* gaps up to the whole range, one loop step or many */
    int lo = coin() ? 0 : 15;
    exps(&e1, &e2, -1, lo, coin() ? 40 : 254);
    x = either_sign(normal_rand(e1));
    y = either_sign(coin() ? mk(1 + below(999), e2)
                           : enc(sd_shaped(), e2));
    break;
  }
  case 3: { /* ties at a gap of k: odd 10^k / 2^(k+1) is a half */
    int k = between(0, 54), e = between(0, 254 - 17 - k);
    x = either_sign(mk((rnd() >> 11) | 1, e + k));
    y = either_sign(mk(UINT64_C(2) << k, e));
    break;
  }
  case 4: /* a subnormal divisor or both subnormal */
    y = either_sign((da){1 + below(LO - 1)});
    x = coin() ? finite_rand() : either_sign((da){below(LO)});
    break;
  case 5: /* amounts: cents by 5, 25 or 100 cents, or by 3 or 7 */
    x = either_sign(mk(below(UINT64_C(1) << 40), BIAS - 2));
    y = either_sign(mk((uint64_t[]){5, 25, 100, 3, 7}[below(5)],
                       BIAS - 2));
    break;
  default: /* exact multiples, and special values */
    y = finite_rand();
    x = coin() ? o_mul(y, mk(between(1, 99999), BIAS))
               : special_rand();
    break;
  }
  *px = x;
  *py = y;
}

static void test_remainder(long n) {
  for (long i = 0; i < n; i++) {
    da x, y;
    remainder_operands(i, &x, &y);
    ROUNDING(check2("remainder", x, y, da_remainder(x, y),
                    o_remainder(x, y)));
    ROUNDING(check2("remainder", y, x, da_remainder(y, x),
                    o_remainder(y, x)));
  }
}

static void test_mul_int64(long n) {
  for (long i = 0; i < n; i++) {
    da x;
    int64_t y = y_rand();
    int z, e = exp_rand();
    switch (i % 8) {
    case 0: x = da_rand(); z = between(-60, 60); break;
    case 1: { /* (2t+1) * 5 = 10t + 5, a midpoint, in every decade */
      int k = (int)below(19);
      x = either_sign(
        enc(2 * (LO + below(UINT64_C(20000000000000000) - LO)) + 1, e));
      y = (int64_t)(5 * mpz_get_ui(pow10z[k])) * (coin() ? 1 : -1);
      z = between(-20, 260) - e - k;
      break;
    }
    case 2: /* decade boundaries: HI * m, LO * m, 2 * 20015998343868873 */
      x = either_sign(enc(sd_edge(), e));
      y = between(-99, 99);
      y *= (int64_t)mpz_get_ui(pow10z[below(17)]);
      z = between(-3, 3);
      break;
    case 3: /* subnormal results and underflow */
      x = either_sign(enc(coin() ? sd_edge() : sd_rand(), e));
      z = between(-20, 4) - e - digits(y);
      break;
    case 4: /* near overflow */
      x = either_sign(enc(coin() ? sd_edge() : sd_rand(), e));
      z = 254 + between(-3, 3) - e - digits(y);
      break;
    case 5: /* a subnormal operand */
      x = either_sign((da){below(LO)});
      z = between(-20, 160);
      break;
    case 6: /* the product by a small integer */
      x = finite_rand();
      y = between(-1000, 1000);
      z = 0;
      break;
    default: { /* special values and the ends of the ranges */
      static const int64_t ys[] = {0, 1, -1, INT64_MIN, INT64_MAX};
      x = coin() ? special_rand() : da_rand();
      if (coin()) y = ys[below(5)];
      z = coin() ? e_any() : between(-1, 1) * E_MAX;
      break;
    }
    }
    ROUNDING(check3("mul_int64", x, (da){(uint64_t)y},
                    (da){(uint64_t)(int64_t)z}, da_mul_int64(x, y, z),
                    o_mul_int64(x, y, z)));
  }
}

/* the same for da_mul_uint64, with y up to 2^64 - 1: products in
   decade 20, from y above 10^19, take da_round_wide's two divisions */
static void test_mul_uint64(long n) {
  for (long i = 0; i < n; i++) {
    da x;
    uint64_t y = rnd_shr((int)below(64));
    int z, e = exp_rand();
    switch (i % 8) {
    case 0: x = da_rand(); z = between(-60, 60); break;
    case 1: { /* (2t+1) * 5 = 10t + 5, a midpoint, in every decade */
      int k = (int)below(19);
      x = either_sign(
        enc(2 * (LO + below(UINT64_C(20000000000000000) - LO)) + 1, e));
      y = 5 * mpz_get_ui(pow10z[k]);
      z = between(-20, 260) - e - k;
      break;
    }
    case 2: /* decade 20: y above 10^19, x near the top of a decade */
      x = either_sign(enc(coin() ? sd_edge() : HI - below(HI / 2), e));
      y = UINT64_MAX
          - below(UINT64_MAX - UINT64_C(10000000000000000000));
      z = coin() ? between(-3, 3) : between(-40, 4) - e - 20;
      break;
    case 3: /* subnormal results and underflow */
      x = either_sign(enc(coin() ? sd_edge() : sd_rand(), e));
      z = between(-20, 4) - e - udigits(y);
      break;
    case 4: /* near overflow */
      x = either_sign(enc(coin() ? sd_edge() : sd_rand(), e));
      z = 254 + between(-3, 3) - e - udigits(y);
      break;
    case 5: /* a subnormal operand */
      x = either_sign((da){below(LO)});
      z = between(-20, 160);
      break;
    case 6: /* edges of decades: HI * m, LO * m, 10^19 m */
      x = either_sign(enc(sd_edge(), e));
      y = 1 + below(18);
      y *= mpz_get_ui(pow10z[below(19)]);
      z = between(-3, 3);
      break;
    default: { /* special values and the ends of the ranges */
      static const uint64_t ys[] = {0, 1, UINT64_C(1) << 63, UINT64_MAX,
                                    UINT64_C(10000000000000000000)};
      x = coin() ? special_rand() : da_rand();
      if (coin()) y = ys[below(5)];
      z = coin() ? e_any() : between(-1, 1) * E_MAX;
      break;
    }
    }
    ROUNDING(check3("mul_uint64", x, (da){y},
                    (da){(uint64_t)(int64_t)z}, da_mul_uint64(x, y, z),
                    o_mul_uint64(x, y, z)));
  }
}

/* x K' 10^e for the constant of p, ties away from zero, which
   nearest() has rounded to even. The flag is raised for every finite
   nonzero x, as the library does. */
static da o_mul_prepared(da dx, int e, prepared p) {
  uint64_t x = dx.r;
  if (is_nan(x) || is_inf(x) || mag(x) == 0) return dx;
  mpz_t n;
  mpq_t q, t;
  mpz_init(n);
  mpq_inits(q, t, NULL);
  if (e > 400) e = 400;
  if (e < -400) e = -400;
  set_u64(n, p.c);
  mpz_mul_ui(n, n, p.w);
  set_q(t, n, e);
  mpq_div_2exp(t, t, 64 + p.s);
  q_of(q, mag(x));
  mpq_mul(q, q, t);
  long before = ties;
  uint64_t r = nearest(q, 0);
  if (ties > before) {
    q_of(t, r);
    if (mpq_cmp(t, q) < 0) r++;
  }
  o_inexact = 1;
  mpz_clear(n);
  mpq_clears(q, t, NULL);
  return signed_da(r, (x & SIGN) != 0);
}

/* da_mul_prepared for constants at random: any x, those of
   prepared_operand, and results next to the ends of the range. A
   failure shows c and ts as y and z. */
static void test_mul_prepared(long n) {
  for (long i = 0; i < n; i++) {
    prepared p = prepared_rand();
    int b = exp_rand(), e;
    da x = prepared_operand(p, b);
    switch (i % 4) {
    case 0: x = da_rand(); e = between(-60, 60); break;
    case 1: e = between(-20, 4) - expo(x); break;
    case 2: e = between(250, 258) - expo(x); break;
    default: e = i % 32 == 3 ? between(-(1 << 23), (1 << 23) - 1)
                             : between(0, 254) - expo(x);
    }
    int ew = e * 256 + (int)p.w;
    ROUNDING(check3("mul_prepared", x, (da){p.c}, (da){p.ts},
                    da_mul_prepared(x, ew, p.c, p.ts),
                    o_mul_prepared(x, e, p)));
  }
}

/* 2x against x * 2 from the exact rational: any x, 2 sd around
   DECADE_HI, its gap and the gap's midpoint, and at exp 254, where
   past the midpoint 2x overflows */
static void test_twice(long n) {
  for (long i = 0; i < n; i++) {
    uint64_t sd = (HI + 4) / 2 + between(-4, 4);
    da x;
    switch (i % 4) {
    case 0: case 1: x = da_rand(); break;
    case 2: x = either_sign(enc(sd, exp_rand())); break;
    default:
      x = either_sign(enc(coin() ? sd : sd_rand(), 254));
      break;
    }
    ROUNDING(check1("twice", x, da_twice(x), o_mul_int64(x, 2, 0)));
  }
}

/* x / 2 against x * 5 / 10 from the exact rational: any x, sd around
   2 DECADE_LO, where the result changes decades through the gap, at
   any exp, and x at exp 0, whose half stays there, subnormal or not */
static void test_half(long n) {
  for (long i = 0; i < n; i++) {
    uint64_t sd = 2 * LO + between(-4, 4);
    da x;
    switch (i % 4) {
    case 0: case 1: x = da_rand(); break;
    case 2:
      x = either_sign(enc(sd, coin() ? exp_rand() : (int)below(3)));
      break;
    default:
      x = either_sign(coin() ? (da){below(HI + 1)} : (da){below(9)});
      break;
    }
    ROUNDING(check1("half", x, da_half(x), o_mul_int64(x, 5, -1)));
  }
}

/* x × w / 40 and x × w / 360 against the exact rational; the second
   operand shown is w */
static void test_parts(long n) {
  for (long i = 0; i < n; i++) {
    parts p = parts_rand(da_rand(), finite_rand());
    ROUNDING(check2(p.up ? "up_40ths" : "down_360ths", p.x,
                    (da){(uint64_t)p.w},
                    p.up ? da_up_40ths(p.x, p.w)
                         : da_down_360ths(p.x, p.w),
                    o_muldiv(p.x, da_of_uint64((uint64_t)p.w),
                             da_of_uint64(p.up ? 40 : 360))));
  }
}

/* x × 10^k against the exact rational: k small, near the edges of
   overflow, underflow and the subnormals as expo(x) gives them, or
   anywhere in its range; the second operand shown is k */
static void test_scale(long n) {
  for (long i = 0; i < n; i++) {
    da x = coin() ? da_rand() : finite_rand();
    int up = coin(), b = expo(x), k;
    switch (below(3)) {
    case 0: k = between(0, 20); break;
    case 1: k = up ? 255 - b + between(-20, 20) : b + between(-20, 20);
      break;
    default: k = between(0, 255);
    }
    k = up ? (k < 0 ? 0 : k > 254 ? 254 : k)
           : -(k < 0 ? 0 : k > 255 ? 255 : k);
    ROUNDING(check2(up ? "scaleup" : "scaledown", x,
                    (da){(uint64_t)(int64_t)k},
                    up ? da_scaleup(x, k) : da_scaledown(x, k),
                    o_mul_int64(x, 1, k)));
  }
}

/* ---- the accumulator ---- */

/* q = the signed value of a finite x */
static void q_signed(mpq_t q, da x) {
  q_of(q, mag(x.r));
  if (x.r & SIGN) mpq_neg(q, q);
}

/* the da nearest to the signed q, a zero having the sign neg */
static da o_nearest(const mpq_t q, int neg) {
  mpq_t a;
  mpq_init(a);
  mpq_abs(a, q);
  da d = signed_da(nearest(a, 0), mpq_sgn(q) ? mpq_sgn(q) < 0 : neg);
  mpq_clear(a);
  return d;
}

/* a key that orders the non-NaN representations as their values */
static int64_t key(da x) {
  return x.r & SIGN ? -(int64_t)mag(x.r) : (int64_t)x.r;
}

static da acc_fma(da x, da y, da z) {
  da_acc a;
  da_acc_mul(&a, x, y);
  da_acc_add_da(&a, z);
  return da_of_acc(&a);
}

/* √(x y + z), NaN when negative, ±0 with the sign rule of a sum */
static da acc_fma_sqrt(da x, da y, da z) {
  da_acc a;
  da_acc_mul(&a, x, y);
  da_acc_add_da(&a, z);
  return da_acc_sqrt(&a);
}

static da o_fma_sqrt(da x, da y, da z) {
  mpq_t q, t;
  mpq_inits(q, t, NULL);
  q_signed(q, x);
  q_signed(t, y);
  mpq_mul(q, q, t);
  q_signed(t, z);
  mpq_add(q, q, t);
  int sg = mpq_sgn(q);
  da d = sg < 0 ? (da){DA_R_NAN}
       : sg == 0 ? (da){(x.r ^ y.r) & z.r & SIGN}
       : (da){nearest(q, 1)};
  mpq_clears(q, t, NULL);
  return d;
}

static da o_hypot(da x, da y, const da *z) {
  mpq_t q, t;
  mpq_inits(q, t, NULL);
  q_of(q, mag(x.r));
  mpq_mul(q, q, q);
  q_of(t, mag(y.r));
  mpq_mul(t, t, t);
  mpq_add(q, q, t);
  if (z) {
    q_of(t, mag(z->r));
    mpq_mul(t, t, t);
    mpq_add(q, q, t);
  }
  da d = mpq_sgn(q) ? (da){nearest(q, 1)} : (da){0};
  mpq_clears(q, t, NULL);
  return d;
}

/* the exponent field of a finite x, 0 for the subnormals */
static int field(da x) {
  return mag(x.r) < LO ? 0 : (int)((mag(x.r) - LO) >> EXP_SHIFT);
}

/* a finite operand of a sum, with the exponent field e or subnormal */
static da term(int e) {
  if (e < 0) e = 0;
  if (e > 254) e = 254;
  switch (below(4)) {
  case 0: return either_sign(enc(sd_shaped(), e));
  case 1: return either_sign(mk(1 + below(999), e));
  case 2: return either_sign((da){below(LO)});
  default: return either_sign(normal_rand(e));
  }
}

/* x × y + z through the accumulator, with the results of da_fma, which
   rounds once too, and its inexact flag; its square root, and the
   hypotenuses of two and three values, all correctly rounded */
static void test_acc_fma(long n) {
  for (long i = 0; i < n; i++) {
    da x, y, z;
    int e1, e2;
    switch (i % 6) {
    case 0: x = da_rand(); y = da_rand(); z = da_rand(); break;
    case 1: /* the rounding error of a product */
      x = finite_rand();
      y = finite_rand();
      z = da_neg(da_mul(x, y));
      if (coin()) z = coin() ? da_succ(z) : da_pred(z);
      break;
    case 2: /* wide exponent gaps in both directions */
      x = either_sign(normal_rand(exp_rand()));
      y = either_sign(normal_rand(exp_rand()));
      z = either_sign(normal_rand(exp_rand()));
      break;
    case 3: /* z large, the product at half a unit of z or nearby */
      e1 = between(17, 254);
      z = either_sign(enc(coin() ? sd_edge() : sd_rand(), e1));
      x = either_sign(mk(5, e1 - 1 - (int)below(3)));
      y = either_sign(mk(1 + below(3) * 4, BIAS));
      if (coin()) x = coin() ? da_succ(x) : da_pred(x);
      break;
    case 4: /* small products and subnormal results */
      x = either_sign((da){below(LO)});
      y = either_sign(normal_rand(between(100, 200)));
      z = either_sign(coin() ? (da){below(LO)}
                             : normal_rand(between(0, 20)));
      break;
    default: /* overflow region */
      exps(&e1, &e2, 1, 372, 384);
      x = either_sign(normal_rand(e1));
      y = either_sign(normal_rand(e2));
      z = either_sign(normal_rand(between(240, 254)));
      break;
    }
    /* the NaN of inf × 0 is in the accumulator before a NaN z */
    da p = o_mul(x, y);
    ROUNDING(check3("acc fma", x, y, z, acc_fma(x, y, z),
                    mag(p.r) > INF ? p : o_fma(x, y, z)));
    if (mag(x.r) < INF && mag(y.r) < INF && mag(z.r) < INF)
      ROUNDING(check3("acc fma sqrt", x, y, z, acc_fma_sqrt(x, y, z),
                      o_fma_sqrt(x, y, z)));
    /* y and z near x or anywhere: near, the exponents tie or differ
       by little, and the largest square need not be the last */
    x = finite_rand();
    y = coin() ? finite_rand() : term(field(x) + between(-20, 20));
    z = coin() ? finite_rand() : term(field(x) + between(-3, 3));
    ROUNDING(check2("hypot", x, y, da_hypot(x, y),
                    o_hypot(x, y, NULL)));
    ROUNDING(check3("hypot3", x, y, z, da_hypot3(x, y, z),
                    o_hypot(x, y, &z)));
  }
}

/* da_acc_set_da: any x back from da_of_acc, -0 and NaN payloads
   included, with the flag down, and as the first operand of an
   addition and of a square root, which give the results of da_add
   and da_sqrt: one addition of two da has one fraction at most */
static void test_acc_set(long n) {
  for (long i = 0; i < n; i++) {
    da x = i % 8 ? da_rand() : either_sign((da){0}), y;
    switch (i % 3) {
    case 0: y = da_rand(); break;
    case 1: /* cancellations */
      y = da_neg(x);
      if (coin()) y = coin() ? da_succ(y) : da_pred(y);
      break;
    default: /* exponents near that of x */
      y = mag(x.r) < INF ? term(field(x) + between(-20, 20))
                         : da_rand();
      break;
    }
    da_acc a;
    da_acc_set_da(&a, x);
    ROUNDING(check1("acc set", x, da_of_acc(&a), x));
    ROUNDING(check1("acc set sqrt", x, da_acc_sqrt(&a), o_sqrt(x)));
    da_acc_add_da(&a, y);
    ROUNDING(check2("acc set add", x, y, da_of_acc(&a), o_add(x, y)));
  }
}

/* da_acc_mul_int64 rounded once by da_of_acc: the result of
   da_mul_int64, against its oracle, flag included, for any x and y
   and every e of the requires clause */
static void test_acc_mul_int64(long n) {
  static const int64_t ys[] = {0, 1, -1, INT64_MIN, INT64_MAX};
  for (long i = 0; i < n; i++) {
    da x = i % 8 ? da_rand() : special_rand();
    int64_t y = coin() ? y_rand() : ys[below(5)];
    int e = coin() ? between(-142, 142) : between(-1, 1) * 142;
    da_acc a;
    da_acc_mul_int64(&a, x, y, e);
    ROUNDING(check3("acc mul_int64", x, (da){(uint64_t)y},
                    (da){(uint64_t)(int64_t)e}, da_of_acc(&a),
                    o_mul_int64(x, y, e)));
  }
}

#define TERMS 40

/* Sums and dot products of TERMS terms at most, with exponents
   within a spread from 0 to the whole range, cancellations provoked by
   the negation of the partial sum rounded, and infinities and NaNs.
   The accumulator holds the exact sum within one unit of m per
   addition, a unit being below 1.2e-37 of the largest magnitude it
   held: the result is the nearest da to a value within that bound of
   the exact sum, whose nearest da it is when the inexact flag, in the
   build that raises it, stays down. A sum of accumulators adds the
   second half to the first, and doublings add one to itself. */
static void test_acc_sum(long n) {
  /* the last one is the whole range, from -20 to 274 */
  static const int spreads[] = {0, 2, 6, 20, 60, 294};
  mpq_t sum, q, t, big, tol;
  mpq_inits(sum, q, t, big, tol, NULL);
  for (long i = 0; i < n; i++) {
    int nt = 1 + (int)below(TERMS), spread = spreads[below(6)];
    int e0 = between(-20, 274 - spread), half = (int)below(nt + 1);
    int specials = below(8) == 0;
    int doublings = coin() ? 0 : (int)below(140);
    da_acc a = {0}, b = {0}, p;
    /* the special value of the oracle in each range, if any */
    da state[2] = {{0}, {0}};
    int special[2] = {0, 0};
    mpq_set_ui(sum, 0, 1);
    mpq_set_ui(big, 0, 1);
    for (int k = 0; k < nt; k++) {
      da_acc *r = k < half ? &a : &b;
      int product = coin();
      da x, y = {0};
      if (specials && below(4) == 0) {
        x = special_rand();
        product = 0;
      }
      else if (k > 0 && below(6) == 0) {
        /* cancel the partial sum of this range, rounded */
        x = da_neg(da_of_acc(r));
        if (mag(x.r) >= INF) x = term(e0);
        product = 0;
      }
      else if (product) {
        int ex = e0 + (int)below(spread + 1);
        int ey = between(0, 254);
        x = term(ey);
        y = term(ex + BIAS - ey);
      }
      else
        x = term(e0 + (int)below(spread + 1));
      if (product) {
        da_acc_mul(&p, x, y);
        da_acc_add(r, &p);
      }
      else
        da_acc_add_da(r, x);
      /* the oracle: the specials as the library adds them, finite
         values going into the exact sum */
      if (mag(x.r) >= INF || product && mag(y.r) >= INF) {
        da v = product ? o_mul(x, y) : x;
        int h = k >= half;
        state[h] = special[h] ? o_add(state[h], v) : v;
        special[h] = 1;
        continue;
      }
      q_signed(q, x);
      if (product) {
        q_signed(t, y);
        mpq_mul(q, q, t);
      }
      mpq_add(sum, sum, q);
      mpq_abs(t, q);
      if (mpq_cmp(t, big) > 0) mpq_set(big, t);
      mpq_abs(t, sum);
      if (mpq_cmp(t, big) > 0) mpq_set(big, t);
    }
    /* the first range takes the second, and the specials are those of
       da_add on the special values of the two */
    da_acc_add(&a, &b);
    da st = special[0] && special[1] ? o_add(state[0], state[1])
          : special[0] ? state[0] : state[1];
    for (int k = 0; k < doublings && (special[0] | special[1]); k++)
      st = o_add(st, st);
    for (int k = 0; k < doublings; k++) da_acc_add(&a, &a);
    mpq_set_ui(t, 1, 1);
    mpz_mul_2exp(mpq_numref(t), mpq_numref(t), (mp_bitcnt_t)doublings);
    mpq_mul(sum, sum, t);
    mpq_mul(big, big, t);
    da_inexact = o_inexact = 0;
    da got = da_of_acc(&a);
    int flag = da_inexact;
    checks++;
    if (special[0] | special[1]) {
      if (likely(got.r == st.r)) continue;
      failure("acc sum", "wrong special");
      show("got", got);
      show("want", st);
      printf("  seed index %ld\n", i);
      stop();
    }
    /* the bound: (nt + doublings + 2) units of 1.2e-37 big */
    mpq_set_ui(tol, 12 * (unsigned long)(nt + doublings + 2), 100);
    mpq_mul(tol, tol, big);
    mpz_mul(mpq_denref(tol), mpq_denref(tol), pow10z[36]);
    mpq_canonicalize(tol);
    mpq_sub(q, sum, tol);
    da lo = o_nearest(q, 0);
    mpq_add(q, sum, tol);
    da hi = o_nearest(q, 0);
    /* an exact zero sum is +0, the accumulators starting at +0 */
    o_inexact = 0;
    da want = o_nearest(sum, 0);
    int exact = !o_inexact;
    if (likely(key(lo) <= key(got) && key(got) <= key(hi)
               && (!inexact_arith || flag
                   || got.r == want.r && exact)))
      continue;
    failure("acc sum", "outside the bound or wrong flag");
    show("got", got);
    show("want", want);
    show("lo", lo);
    show("hi", hi);
    printf("  terms %d, spread %d, e0 %d, doublings %d, flag %d, "
           "exact %d\n", nt, spread, e0, doublings, flag, exact);
    stop();
  }
  mpq_clears(sum, q, t, big, tol, NULL);
}

/* The accumulator as acc.c lays it out, white-box: the sign, the
   exponent field f = E + 284, the sticky bit s and m. */
typedef struct { int neg, f, s; mpz_t m; } acc_parts;
static mpz_t q_num_tmp;

static void acc_decode(acc_parts *p, const da_acc *a) {
  p->neg = a->ex >> 63;
  p->f = (int)((uint32_t)a->ex >> 1);
  p->s = (int)(a->ex & 1);
  mpz_import(p->m, 2, -1, sizeof a->m[0], 0, 0, a->m);
}

/* whether two fractions meet in the addition of a to r, by the rules
   of acc.c: the coarser operand is scaled up by 10^k, k <= d being
   the largest with 10^k <= 2^(127-w) for its bit width w, unless it is
   inexact, and the finer one is divided by the rest of the gap d. r
   is the coarser one when the units are equal, whose sign is put in
   *neg. */
static int acc_meet(const acc_parts *r, const acc_parts *a, int *neg) {
  int fr = r->f, fa = a->f;
  if (mpz_sgn(r->m) == 0 && !r->s) fr = fa;
  if (mpz_sgn(a->m) == 0 && !a->s) fa = fr;
  const acc_parts *c = fr >= fa ? r : a, *f = fr >= fa ? a : r;
  *neg = c->neg;
  int d = fr >= fa ? fr - fa : fa - fr, t = f->s, k = 0;
  if (d > 0 && !c->s) {
    mpz_t room;
    mpz_init(room);
    int w = (int)mpz_sizeinbase(c->m, 2);
    if (w <= 127) {
      mpz_ui_pow_ui(room, 2, (unsigned long)(127 - w));
      while (k < d && mpz_cmp(pow10z[k + 1], room) <= 0) k++;
    }
    mpz_clear(room);
  }
  if (d - k > 0 && !mpz_divisible_p(f->m, pow10z[d - k])) t = 1;
  return c->s & t;
}

/* After each operation, (m, s) holds the exact value v: v = m units of
   10^(f-284) when s is 0, and m < |v| < m + 1 when s is 1, as long as
   no two fractions have met. Past that, v is within E of that
   interval, E being the sum of those of the operands, which doubles it
   when r is added to itself, plus one unit at each meeting, the unit
   being then never finer than at the meeting. A meeting leaves m odd
   when the result has the sign of the coarser operand, and even
   otherwise, unless a sum of the same signs carries, which raises f
   by one: the coarser operand, inexact, was not scaled. */
static void test_acc_bracket(long n) {
  mpq_t v, w, q, lo, hi, err, erra;
  mpq_inits(v, w, q, lo, hi, err, erra, NULL);
  acc_parts pr, pa;
  mpz_inits(pr.m, pa.m, NULL);
  for (long i = 0; i < n; i++) {
    int e0 = between(30, 250), spread = coin() ? 0 : (int)below(60);
    da_acc r = {0};
    mpq_set_ui(v, 0, 1);
    mpq_set_ui(err, 0, 1);
    for (int step = 0; step < 30; step++) {
      da_acc a = {0};
      da x = term(e0 + (int)below(spread + 1)), y, z;
      int op = (int)below(7);
      mpq_set_ui(erra, 0, 1);
      switch (op) {
      case 0: /* a da */
        da_acc_add_da(&a, x);
        q_signed(w, x);
        break;
      case 1: case 2: /* a product, or one made inexact by a finer z */
        y = term(BIAS - (int)below(20));
        da_acc_mul(&a, x, y);
        q_signed(w, x);
        q_signed(q, y);
        mpq_mul(w, w, q);
        if (op == 2) {
          z = term(field(x) - 20 - (int)below(60));
          da_acc_add_da(&a, z);
          q_signed(q, z);
          mpq_add(w, w, q);
        }
        break;
      case 5: /* a da finer than the unit of r, dividing it or not */
        x = term(e0 - 20 - (int)below(60));
        da_acc_add_da(&a, x);
        q_signed(w, x);
        break;
      case 3: /* r itself */
        a = r;
        mpq_set(w, v);
        mpq_set(erra, err);
        break;
      default: /* the partial sum rounded, negated: a cancellation */
        y = da_neg(da_of_acc(&r));
        if (mag(y.r) < INF) x = y; /* r stays finite */
        da_acc_add_da(&a, x);
        q_signed(w, x);
        break;
      }
      acc_decode(&pr, &r);
      acc_decode(&pa, &a);
      int cneg, meet = acc_meet(&pr, &pa, &cneg);
      int same = pr.neg == pa.neg;
      int f0 = pr.f > pa.f ? pr.f : pa.f;
      da_acc_add(&r, &a);
      mpq_add(v, v, w);
      acc_decode(&pr, &r);
      /* the unit q, and the values that (m, s) stands for, within err:
         [m, m + 1] units, open when err is 0 */
      mpz_set_ui(q_num_tmp, 1);
      set_q(q, q_num_tmp, pr.f - 284);
      mpq_add(err, err, erra);
      if (meet) mpq_add(err, err, q);
      int exact = mpq_sgn(err) == 0;
      mpq_set_z(lo, pr.m);
      mpq_set_z(hi, pr.m);
      if (pr.s) mpz_add_ui(mpq_numref(hi), mpq_numref(hi), 1);
      mpq_mul(lo, lo, q);
      mpq_mul(hi, hi, q);
      if (pr.neg) {
        mpq_swap(lo, hi);
        mpq_neg(lo, lo);
        mpq_neg(hi, hi);
      }
      mpq_sub(lo, lo, err);
      mpq_add(hi, hi, err);
      int ok = !pr.s ? exact && mpq_equal(lo, v)
             : exact ? mpq_cmp(lo, v) < 0 && mpq_cmp(v, hi) < 0
             : mpq_cmp(lo, v) <= 0 && mpq_cmp(v, hi) <= 0;
      int odd = !meet || same && pr.f != f0
                || mpz_odd_p(pr.m) == (pr.neg == cneg);
      checks++;
      if (likely(ok && odd)) continue;
      failure("acc bracket", ok ? "parity of m after a meeting"
                                : "value outside (m, s)");
      printf("  op %d, step %d, meet %d, s %d, f %d, neg %d\n", op,
             step, meet, pr.s, pr.f, pr.neg);
      gmp_printf("  m %Zd\n  v %Qd\n", pr.m, v);
      stop();
    }
  }
  mpz_clears(pr.m, pa.m, NULL);
  mpq_clears(v, w, q, lo, hi, err, erra, NULL);
}

static void show_acc(const char *what, const da_acc *a) {
  printf("  %s m 0x%016" PRIx64 "%016" PRIx64 ", ex 0x%016" PRIx64 "\n",
         what, a->m[1], a->m[0], a->ex);
}

/* c (x y + z w) through the accumulator, c being a half or 5, or its
   square root: both correctly rounded, with the flag, the sum of two
   products having one fraction at most, and 36.9 digits or more when
   it is inexact, of which the scaling takes 0.3 */
static void acc_scaled(da x, da y, da z, da w, int half, int root) {
  da_acc a, b;
  mpq_t q, t, u;
  mpq_inits(q, t, u, NULL);
  da_inexact = o_inexact = 0;
  da_acc_mul(&a, x, y);
  da_acc_mul(&b, z, w);
  da_acc_add(&a, &b);
  if (half) da_acc_half(&a); else da_acc_times5(&a);
  da got = root ? da_acc_sqrt(&a) : da_of_acc(&a);
  q_signed(q, x);
  q_signed(t, y);
  mpq_mul(q, q, t);
  q_signed(t, z);
  q_signed(u, w);
  mpq_mul(t, t, u);
  mpq_add(q, q, t);
  mpq_set_ui(t, half ? 1 : 5, half ? 2 : 1);
  mpq_mul(q, q, t);
  /* a zero sum is -0 only when both products are */
  int neg = ((x.r ^ y.r) & (z.r ^ w.r) & SIGN) != 0;
  da want = !root ? o_nearest(q, neg)
          : mpq_sgn(q) < 0 ? (da){DA_R_NAN}
          : mpq_sgn(q) == 0 ? signed_da(0, neg) : (da){nearest(q, 1)};
  mpq_clears(q, t, u, NULL);
  checks++;
  if (likely(got.r == want.r
             && da_inexact == (inexact_arith && o_inexact)))
    return;
  failure(half ? "acc half" : "acc times5",
          got.r != want.r ? "wrong result" : "wrong inexact flag");
  show("x", x);
  show("y", y);
  show("z", z);
  show("w", w);
  show("got", got);
  show("want", want);
  printf("  root %d, inexact flag %d, oracle's %d\n", root, da_inexact,
         o_inexact);
  stop();
}

/* da_acc_half and da_acc_times5 on any accumulator, white-box. With N
   = 5 m, the value of an exact m scaled, in units of 10^(f+d-284), d
   being -1 for the half and 0 otherwise, the result has its unit at f
   + d or one above, U = 1 or 10 of these, and U m' is N when s' is 0,
   U m' < N < U (m' + 1) otherwise; for an inexact m, s' is set and (U
   m', U (m' + 1)) holds (N, N + 5), the image of (m, m + 1). An exact
   m gets the sticky bit only when no accumulator holds the value, m
   being odd, and 5 m of more than 128 bits or f + d below 0; the
   finer unit is that of an odd, exact m only. Where the result needs f
   + d + 1 = 2^30, it is an infinity of the same sign, with the flag
   in the build that raises it, but for an exact zero, unchanged, as
   are the infinities and the NaNs, m included. These leave one result
   possible. Then sums of two products, scaled and rounded at either
   exit: products that cancel, squares, and exponents apart by 25 at
   most; the root is not taken of a product of two subnormals, whose
   unit, the lowest, the half cannot go below. */
static void test_acc_scale(long n) {
  mpz_t N, a, b, lim;
  acc_parts p, q;
  mpz_inits(N, a, b, lim, p.m, q.m, NULL);
  mpz_ui_pow_ui(lim, 2, 128);
  for (long i = 0; i < n; i++) {
    da_acc r0, r;
    acc_rand(&r0);
    int half = coin(), d = -half, ok;
    r = r0;
    da_inexact = 0;
    if (half) da_acc_half(&r); else da_acc_times5(&r);
    int flag = da_inexact;
    acc_decode(&p, &r0);
    acc_decode(&q, &r);
    int zero = mpz_sgn(p.m) == 0 && !p.s;
    int odd = mpz_odd_p(p.m) && !p.s;
    mpz_mul_ui(N, p.m, 5);
    int held = odd && mpz_cmp(N, lim) < 0 && p.f + d >= 0;
    int top = p.f + d + 1 == 1 << 30;
    if (mag(r0.ex) >= INF)
      ok = !memcmp(&r, &r0, sizeof r) && !flag;
    else if (mag(r.ex) >= INF)
      ok = r.ex == (r0.ex & SIGN | INF) && r.m[0] == r0.m[0]
           && r.m[1] == r0.m[1] && top && !zero && !held
           && flag == inexact_arith;
    else {
      int coarse = q.f == p.f + d + 1;
      mpz_mul_ui(a, q.m, coarse ? 10 : 1);
      mpz_add_ui(b, q.m, 1);
      mpz_mul_ui(b, b, coarse ? 10 : 1);
      ok = !flag && q.neg == p.neg && q.f < 1 << 30
           && (coarse || q.f == p.f + d && (odd || zero && top));
      if (p.s) {
        mpz_add_ui(N, N, 5);
        ok = ok && q.s && mpz_cmp(b, N) >= 0;
        mpz_sub_ui(N, N, 5);
        ok = ok && mpz_cmp(a, N) <= 0;
      }
      else if (q.s)
        ok = ok && odd && !held && mpz_cmp(a, N) < 0
             && mpz_cmp(N, b) < 0;
      else
        ok = ok && mpz_cmp(a, N) == 0;
    }
    checks++;
    if (unlikely(!ok)) {
      failure(half ? "acc half" : "acc times5", "wrong accumulator");
      show_acc("from", &r0);
      show_acc("got ", &r);
      printf("  inexact flag %d\n", flag);
      stop();
    }
    int e1 = between(0, 254), e2 = between(0, 254);
    int e3 = between(0, 254), root = i % 3 == 0;
    da x = term(e1), y = term(e2), z = term(e3), w;
    switch (i % 4) {
    case 0: /* products that cancel, within the rounding of w */
      w = da_neg(da_div(da_mul(x, y), z));
      if (mag(w.r) < INF) break;
      /* fall through */
    default: w = term(e1 + e2 - e3 + between(-25, 25)); break;
    case 1: /* squares */
      y = x;
      w = z;
      break;
    }
    if (root && mag(y.r) < LO)
      y = either_sign(normal_rand(between(1, 254)));
    if (root && mag(w.r) < LO)
      w = either_sign(normal_rand(between(1, 254)));
    acc_scaled(x, y, z, w, half, root);
  }
  mpz_clears(N, a, b, lim, p.m, q.m, NULL);
}

static const int modes[] = {
  DA_TIES_TO_EVEN, DA_TIES_TO_AWAY, DA_TOWARD_ZERO,
  DA_TOWARD_POSITIVE, DA_TOWARD_NEGATIVE, DA_AWAY_FROM_ZERO,
};

/* the arguments of the i-th check of da_quantize or int64_of_da */
static da quantize_args(long i, int *e, int *mode) {
  da x = i % 5 ? finite_rand() : da_rand();
  switch (i % 5) {
  case 0: *e = between(-160, 140); break;
  case 4: { /* a tie: the dropped digits of x are 5 followed by zeros */
    int d = between(1, 16), ex = exp_rand();
    uint64_t p = mpz_get_ui(pow10z[d]), sd = sd_rand() / p * p + p / 2;
    x = either_sign(enc(sd < LO ? sd + p : sd, ex));
    *e = ex - BIAS + d;
    break;
  }
  case 1: /* around the unit of x, up to the edges of int64_t */
    *e = (int)(mag(x.r) < LO ? 0 : ((mag(x.r) - LO) >> EXP_SHIFT)) - BIAS
         + between(-4, 20);
    break;
  case 2:
    *e = coin() ? between(-2, 2) : e_any();
    break;
  default: *e = coin() ? E_MAX : -E_MAX; break;
  }
  *mode = modes[i / 5 % 6];
  return x;
}

static void test_quantize(long n) {
  for (long i = 0; i < n; i++) {
    int e, mode;
    da x = quantize_args(i, &e, &mode);
    char op[20];
    snprintf(op, sizeof op, "quantize mode %d", mode);
    ROUNDING(check2(op, x, (da){(uint64_t)(int64_t)e},
                    da_quantize(x, e, mode), o_quantize(x, e, mode)));
  }
}

static void test_int64_of_da(long n) {
  for (long i = 0; i < n; i++) {
    int e, mode;
    da x = quantize_args(i, &e, &mode);
    da_inexact = o_inexact = 0;
    int64_t got = int64_of_da(x, e, mode);
    int64_t want = o_int64_of_da(x, e, mode);
    int want_flag = inexact_arith && o_inexact;
    checks++;
    if (unlikely(got != want || da_inexact != want_flag)) {
      failure("int64_of_da", got != want ? "wrong result"
                                         : "wrong inexact flag");
      show("x", x);
      printf("  e %d, mode %d\n  got %" PRId64 ", want %" PRId64
             "\n  inexact flag %d, want %d\n", e, mode, got, want,
             da_inexact, want_flag);
      stop();
    }
  }
}

/* ---- main ---- */

/* da_to_string fits its bound, reports its length, is read back exactly by
   strtoda, and agrees with da_snprintf's .17G on finite values. None of
   this raises the inexact flag. */
static void test_to_string(long n) {
  for (long i = 0; i < n; i++) {
    da x = da_rand();
    char s[DA_STRING_SIZE], t[DA_STRING_SIZE];
    da_inexact = 0;
    int len = da_to_string(s, x);
    char *end;
    da back = strtoda(s, &end);
    int nan = (x.r & ~SIGN) > INF;
    uint64_t want = nan ? NAN_R | (x.r & SIGN) : x.r;
    checks++;
    int bad_len = len != (int)strlen(s) || len >= DA_STRING_SIZE;
    if (unlikely(bad_len || *end || back.r != want || da_inexact)) {
      failure("to_string", bad_len ? "wrong length"
                           : *end || back.r != want
                           ? "does not read back as the value"
                           : "inexact flag raised");
      show("x", x);
      printf("  string \"%s\", length %d\n", s, len);
      stop();
    }
    if ((x.r & ~SIGN) >= INF) continue;
    da_snprintf(t, sizeof t, ".17G", x);
    checks++;
    if (unlikely(strcmp(s, t) || da_inexact)) {
      failure("to_string", da_inexact ? "inexact flag raised"
                                      : "differs from .17G");
      show("x", x);
      printf("  string \"%s\", .17G \"%s\"\n", s, t);
      stop();
    }
  }
}

#ifdef __APPLE__
/* macOS's printf can leave trailing zeros in a %g: "%g" of 5976605 is
   "5.97660e+06". Its dtoa, FreeBSD's gdtoa, strips them on its fast
   path, which gives up near a tie, but not on its small-integer path,
   taken next for an integer below 10^15, when the last digit kept
   rounds to 0. Strip them from s, the output of a %g without #, and pad
   it back to the width of spec. Returns the new length. */
static int strip_g_zeros(char *s, const char *spec) {
  int i = 0, left = 0, zero = 0, alt = 0;
  char c;
  while (c = spec[i], c && strchr("-+ #0", c)) {
    left |= c == '-';
    zero |= c == '0';
    alt |= c == '#';
    i++;
  }
  int width = atoi(spec + i);
  size_t n = strlen(s);
  c = spec[strlen(spec) - 1];
  char *dot = strchr(s, '.');
  if (alt || c != 'g' && c != 'G' || !dot) return (int)n;
  char *end = dot + 1, *z;
  while (c = *end, c >= '0' && c <= '9') end++;
  for (z = end; z[-1] == '0'; z--) {}
  if (z == dot + 1) z = dot;
  memmove(z, end, strlen(end) + 1);
  n = strlen(s);
  if ((int)n >= width) return (int)n;
  size_t pad = (size_t)width - n;
  if (left) {
    memset(s + n, ' ', pad);
    s[width] = 0;
  }
  else {
    c = s[0];
    size_t at = zero && (c == '-' || c == '+' || c == ' ');
    memmove(s + at + pad, s + at, n - at + 1);
    memset(s + at, zero ? '0' : ' ', pad);
  }
  return width;
}
#endif

/* da_snprintf and da_asprintf against glibc's printf, which is exact on a
   double and rounds its ties to even. The values are exact both as doubles
   and as DEC α values: m * 2^e with m below 2^53 and the integer m * 2^e,
   or m * 5^-e when e is negative, at most 2^55. Zeros, infinities and NaNs
   too. The specifications are random, and so is the size of a truncated
   output, which must leave the rest of the buffer alone. The inexact flag
   is expected exactly when the output does not read back as the value. */
static void test_snprintf(long n) {
  mpq_t q, qd;
  mpq_inits(q, qd, NULL);
  for (long i = 0; i < n; i++) {
    double v;
    da x;
    if (below(16) == 0) {
      int c = (int)below(3);
      v = c == 0 ? 0 : c == 1 ? INFINITY : NAN;
      x = (da){c == 0 ? 0 : c == 1 ? INF : NAN_R};
    }
    else {
      int e = between(-23, 55);
      uint64_t p5 = 1;
      for (int j = e; j < 0; j++) p5 *= 5;
      uint64_t lim = (UINT64_C(1) << 55) / p5 >> (e > 0 ? e : 0);
      if (lim > UINT64_C(1) << 53) lim = UINT64_C(1) << 53;
      uint64_t top = lim >> below(53), m = top ? 1 + below(top) : 1;
      v = (double)m;
      for (int j = 0; j < e; j++) v *= 2;
      for (int j = e; j < 0; j++) v /= 2;
      x = e >= 0 ? da_of_uint64(m << e)
        : da_of_uint64_and_exp(m * p5, e);
      q_of(q, x.r);
      mpq_set_d(qd, v);
      if (unlikely(!mpq_equal(q, qd))) {
        checks++;
        failure("snprintf", "the test's double is not the value");
        printf("  double %.17g\n", v);
        show("x", x);
        stop();
      }
    }
    if (coin()) {
      v = -v;
      x.r |= SIGN;
    }
    char spec[40], *p = spec;
    for (int f = (int)below(4); f > 0; f--, p++) *p = "-+ #0"[below(5)];
    if (coin()) p += sprintf(p, "%d", (int)below(40));
    if (coin()) {
      int prec = (int)below(coin() ? 26 : 300);
      p += coin() ? sprintf(p, ".") : sprintf(p, ".%d", prec);
    }
    p[0] = "fFeEgG"[below(6)];
    p[1] = 0;
    char fmt[48], want[512], got[512], wt[512], gt[512], *s = NULL;
    snprintf(fmt, sizeof fmt, "%%%s", spec);
    int wn = snprintf(want, sizeof want, fmt, v);
#ifdef __APPLE__
    /* macOS's printf drops the sign of a NaN, unlike glibc's: print
       the infinity of the same sign and spell it as a NaN. */
    if (isnan(v)) {
      wn = snprintf(want, sizeof want, fmt, copysign(INFINITY, v));
      char *i = strpbrk(want, "iI");
      memcpy(i, *i == 'i' ? "nan" : "NAN", 3);
    }
    wn = strip_g_zeros(want, spec);
#endif
    da_inexact = 0;
    int gn = da_snprintf(got, sizeof got, spec, x);
    int flag = da_inexact;
    da_inexact = 0;
    int an = da_asprintf(&s, spec, x);
    int aflag = da_inexact;
    size_t size = below((uint64_t)wn + 4);
    memset(wt, 'X', sizeof wt);
    memset(gt, 'X', sizeof gt);
    snprintf(wt, size, "%s", want);
    int tn = da_snprintf(gt, size, spec, x);
    int want_flag = inexact_printf && strtoda(want, NULL).r != x.r;
    checks++;
    if (unlikely(gn != wn || strcmp(got, want) || an != wn
                 || strcmp(s, want) || tn != wn
                 || memcmp(wt, gt, sizeof wt)
                 || flag != want_flag || aflag != want_flag)) {
      int flag_only = gn == wn && !strcmp(got, want) && an == wn
        && !strcmp(s, want) && tn == wn && !memcmp(wt, gt, sizeof wt);
      failure("snprintf", flag_only ? "wrong inexact flag"
                                    : "differs from printf");
      show("x", x);
      printf("  spec \"%s\": printf %d \"%s\"\n", spec, wn, want);
      printf("  da_snprintf %d \"%s\", da_asprintf %d \"%s\"\n", gn,
             got, an, an < 0 ? "" : s);
      printf("  size %zu: printf \"%.*s\", da_snprintf %d \"%.*s\"\n",
             size, (int)(size ? size - 1 : 0), wt, tn,
             (int)(size ? size - 1 : 0), gt);
      printf("  inexact flag %d and %d, want %d\n", flag, aflag,
             want_flag);
      stop();
    }
    free(s);
  }
  mpq_clears(q, qd, NULL);
}

static void section(const char *name, void (*f)(long), long n) {
  long c = checks, t = ties;
  f(n);
  printf("%-16s %8ld checks %6ld ties\n", name, checks - c, ties - t);
}

/* ---- compatibility.c ---- */

/* x * 2^n from the exact rational. Beyond ±1000, a nonzero result is
   infinite or zero whatever x is, as it already is at ±1000: 10^-142
   2^1000 is 1.1e159, and 4.1e128 2^-1000 3.8e-173. */
static da o_ldexp(da dx, int n) {
  uint64_t x = dx.r;
  if (mag(x) == 0 || mag(x) >= INF) return dx;
  if (n > 1000) n = 1000;
  if (n < -1000) n = -1000;
  mpq_t q;
  mpq_init(q);
  q_of(q, mag(x));
  if (n >= 0) mpq_mul_2exp(q, q, (unsigned long)n);
  else mpq_div_2exp(q, q, (unsigned long)-n);
  da d = signed_da(nearest(q, 0), (x & SIGN) != 0);
  mpq_clear(q);
  return d;
}

/* x × 2^n against the exact rational: n small, where B fits in 128
   bits or needs one or two steps, near the edges of overflow and
   underflow of x, anywhere, or at the ends of int; x any, or with an
   odd significand of 17 digits, whose halves are ties */
static void test_ldexp(long n) {
  for (long i = 0; i < n; i++) {
    da x = coin() ? da_rand() : finite_rand();
    /* about log10 |x|, and 2^k in powers of ten */
    double lg = expo(x) - BIAS + 16.3, l2 = 3.3219;
    int k;
    switch (i % 6) {
    case 0: k = between(-140, 140); break;
    case 1: k = (int)((128.6 - lg) * l2) + between(-8, 8); break;
    case 2: k = -(int)((lg + 142.3) * l2) + between(-8, 8); break;
    case 3: k = between(-1000, 1000); break;
    case 4: {
      static const int ends[] = {INT_MIN, INT_MAX, -901, -900, -899,
                                 899, 900, 901, 0, 1, -1, 64, -64};
      k = ends[below(sizeof ends / sizeof *ends)];
      break;
    }
    default: {
      int e = exp_rand();
      x = either_sign(enc((HI - below(HI / 2)) | 1, e));
      k = -between(1, 4);
      break;
    }
    }
    ROUNDING(check2("ldexp", x, (da){(uint64_t)(int64_t)k},
                    da_ldexp(x, k), o_ldexp(x, k)));
  }
}

/* x - n y for the integer n of x / y truncated: exact, which
   nearest() confirms by leaving the flag clear, and a zero has the
   sign of x */
static da o_fmod(da dx, da dy) {
  uint64_t x = dx.r, y = dy.r;
  if (is_nan(x)) return dx;
  if (is_nan(y)) return dy;
  if (is_inf(x) || mag(y) == 0) return (da){DA_R_NAN};
  if (is_inf(y)) return dx;
  mpq_t qx, qy, t;
  mpz_t m;
  mpq_inits(qx, qy, t, NULL);
  mpz_init(m);
  q_of(qx, mag(x));
  if (x & SIGN) mpq_neg(qx, qx);
  q_of(qy, mag(y));
  mpq_div(t, qx, qy);
  mpz_tdiv_q(m, mpq_numref(t), mpq_denref(t));
  mpq_set_z(t, m);
  mpq_mul(t, t, qy);
  mpq_sub(qx, qx, t);
  int neg = mpq_sgn(qx) ? mpq_sgn(qx) < 0 : (x & SIGN) != 0;
  mpq_abs(qx, qx);
  da d = signed_da(nearest(qx, 0), neg);
  mpq_clears(qx, qy, t, NULL);
  mpz_clear(m);
  return d;
}

/* on the operands of remainder, both ways */
static void test_fmod(long n) {
  for (long i = 0; i < n; i++) {
    da x, y;
    remainder_operands(i, &x, &y);
    ROUNDING(check2("fmod", x, y, da_fmod(x, y), o_fmod(x, y)));
    ROUNDING(check2("fmod", y, x, da_fmod(y, x), o_fmod(y, x)));
  }
}

/* C's rules for pow, from da_powr for the magnitude, with GMP telling
   the integers y and their parity. The inexact flag is not compared:
   da_powr raises it in both. */
static da o_pow(da dx, da dy) {
  uint64_t x = dx.r, y = dy.r, one = mk(1, BIAS).r;
  if (mag(y) == 0 || x == one || x == (one | SIGN) && is_inf(y))
    return (da){one};
  if (is_nan(x)) return dx;
  if (is_nan(y)) return dy;
  if (!(x & SIGN)) return da_powr(dx, dy);
  /* 0 for a y that is no integer, 1 for an even or infinite one, 2 for
     an odd one */
  int parity = 1;
  if (!is_inf(y)) {
    mpq_t q;
    mpq_init(q);
    q_of(q, mag(y));
    parity = mpz_cmp_ui(mpq_denref(q), 1) ? 0
             : mpz_odd_p(mpq_numref(q)) ? 2 : 1;
    mpq_clear(q);
  }
  da z = da_powr((da){mag(x)}, dy);
  if (parity == 2) return da_neg(z);
  if (parity == 1 || mag(x) == 0 || is_inf(x)) return z;
  return (da){DA_R_NAN};
}

/* x any, or ±1, a zero or an infinity, or a small integer; y any, or
   an integer, odd or even, small, at 2^53 or beyond, a half, ±0 or
   an infinity */
static void test_pow(long n) {
  for (long i = 0; i < n; i++) {
    da x, y;
    switch (below(3)) {
    case 0: x = da_rand(); break;
    case 1: {
      static const uint64_t s[] = {0, INF, NAN_R};
      x = either_sign(coin() ? mk(1, BIAS) : (da){s[below(3)]});
      break;
    }
    default: x = either_sign(mk(1 + below(20), BIAS)); break;
    }
    switch (below(6)) {
    case 0: y = da_rand(); break;
    case 1: y = either_sign(mk(below(40), BIAS)); break;
    case 2:
      y = either_sign(mk((UINT64_C(1) << 53) + below(5), BIAS));
      break;
    case 3: y = either_sign(normal_rand(between(BIAS - 16, 254))); break;
    case 4: y = either_sign(mk(10 * below(40) + 5, BIAS - 1)); break;
    default: y = special_rand(); break;
    }
    check2("pow", x, y, da_pow(x, y), o_pow(x, y));
  }
}

/* the neighbour of x towards y, by the representations: up from -0 is
   the least subnormal, down from +0 its negation */
static da o_nextafter(da x, da y) {
  int c = o_compare(x, y);
  if (c == DA_UNORDERED) return is_nan(x.r) ? x : y;
  if (c == 0) return y;
  if (mag(x.r) == 0) return (da){c < 0 ? 1 : SIGN | 1};
  return (da){(c < 0) == !(x.r & SIGN) ? x.r + 1 : x.r - 1};
}

static void test_nextafter(long n) {
  for (long i = 0; i < n; i++) {
    da x = da_rand(), y;
    switch (i % 4) {
    case 0: y = da_rand(); break;
    case 1: y = coin() ? x : da_neg(x); break;
    case 2: y = either_sign((da){INF}); break;
    default: y = special_rand(); break;
    }
    check2("nextafter", x, y, da_nextafter(x, y), o_nextafter(x, y));
  }
}

int main(int argc, char **argv) {
  long n = setup(argc, argv, 2000);
  /* a probe for each macro: 1 / 3 and 0.5 printed with no decimals */
  da_inexact = 0;
  da_div(da_of_uint64(1), da_of_uint64(3));
  inexact_arith = da_inexact;
  char half[4];
  da_inexact = 0;
  da_snprintf(half, sizeof half, ".0f",
              da_of_uint64_and_exp(5, -1));
  inexact_printf = da_inexact;
  printf("seed %" PRIu64 ", DA_INEXACT %s, DA_INEXACT_PRINTF %s\n",
         seed, inexact_arith ? "on" : "off",
         inexact_printf ? "on" : "off");
  section("roundtrip", test_roundtrip, n);
  section("of_uint64", test_of_uint64, n);
  section("int64_and_exp", test_int64_and_exp, n);
  section("add", test_add, n);
  section("mul", test_mul, n);
  section("div", test_div, n);
  section("muldiv", test_muldiv, n);
  section("sqrt", test_sqrt, n);
  section("succ/pred", test_succ_pred, n);
  section("strtoda", test_strtoda, n);
  section("compare", test_compare, n);
  section("fma", test_fma, n);
  section("mul_int64", test_mul_int64, n);
  section("mul_uint64", test_mul_uint64, n);
  section("mul_prepared", test_mul_prepared, n);
  section("twice", test_twice, n);
  section("half", test_half, n);
  section("40ths/360ths", test_parts, n);
  section("scale", test_scale, n);
  section("acc fma", test_acc_fma, n);
  section("acc sum", test_acc_sum, n);
  mpz_init(q_num_tmp);
  section("acc bracket", test_acc_bracket, n);
  section("acc set", test_acc_set, n);
  section("acc mul_int64", test_acc_mul_int64, n);
  section("acc scale", test_acc_scale, n);
  section("remainder", test_remainder, n);
  section("quantize", test_quantize, n);
  section("int64_of_da", test_int64_of_da, n);
  section("to_string", test_to_string, n);
  section("snprintf", test_snprintf, n);
  section("ldexp", test_ldexp, n);
  section("fmod", test_fmod, n);
  section("pow", test_pow, n);
  section("nextafter", test_nextafter, n);
  printf("random: %ld checks, all passed\n", checks);
  return 0;
}
