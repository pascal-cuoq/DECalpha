/* Functions of C's <math.h> built from those of DEC α, declared in
   compatibility.h. None raises the inexact flag itself: the
   functions they call do, and one object serves both builds of the
   library. For those that go through long double, that is
   da_of_int64_and_exp alone, on an m that is rounded already: the
   flag tells nothing of them, as the header says. */
#include <math.h>
#include "internal.h"
#include "compatibility.h"

#define ONE DA_R(1, 0)

/* x is m 10^(exp-142), m below 2^56, and x × 2^n the integer B, m 2^n
   or m 10^(19 c) 2^n, times 10^(exp-142), 10^19 being the largest
   power of ten of 64 bits. Beyond ±900, the result overflows or
   underflows for every x, as it does at ±900: 10^-142 2^900 is 8.5e128,
   and DA_R_MAX 2^-900 4.7e-143, below half the least subnormal. B
   goes to da_round_wide as its integer part q, below 2^128, and the
   sticky bit s, set when a nonzero fraction was dropped, ORed into
   the low bit of q: q has 20 digits at least when s is set, 2 more
   than any da, so that its midpoints are even multiples of the unit
   of q and the round to odd of B rounds as B does. B has 17 words at
   most, m 10^(19 c) staying below 2^(900+128), and w one more, read
   as 0 above B. */
da da_ldexp(da x, int n) {
  uint64_t r = x.r & ~SIGN_MASK, m, s = 0, w[18];
  // zeros, infinities and NaN are their own results
  if (r - 1 >= DA_R_INFINITY - 1) return x;
  int exp = split(r, &m) - EXP_MIN, len;
  if (n >= 0) {
    // B = m 2^n, divided by 10^19 while it has more than 128 bits, the
    // remainders going into s: a division drops 63 bits, a word at
    // most, and leaves B above 2^128 / 10^19, of 20 digits
    if (n > 900) n = 900;
    int i = n >> 6, b = n & 63;
    for (int t = 0; t < i; t++) w[t] = 0;
    w[i] = m << b;
    w[i + 1] = m >> 1 >> (63 - b);
    for (len = i + 1 + (w[i + 1] != 0); len > 2;
         len -= w[len - 1] == 0) {
      uint64_t d = da_powers[19], rem = 0;
      for (int t = len - 1; t >= 0; t--) {
        // rem, below d, is the high word of the dividend, so that the
        // quotient fits in 64 bits: the condition divq needs, which
        // C cannot express, its division of a ulll calling
        // __udivti3, which tests the operands before reaching the
        // same instruction
#ifdef X86_64_DIVQ
        X86_64_DIVQ(w[t], rem, rem, w[t], d);
#else
        ulll v = (ulll)rem << 64 | w[t];
        w[t] = (uint64_t)(v / d);
        rem = (uint64_t)(v % d);
#endif
      }
      s |= rem;
      exp += 19;
    }
    // w[1] is 0 when B has one word, i being then 0
    return da_round_wide(((ulll)w[1] << 64 | w[0]) | (s != 0), exp,
                         x.r & SIGN_MASK);
  }
  // B = m 10^(19 c), c the least count of multiplications that bring B
  // to 2^(k+64) or more, then shifted right by k, the bits dropped
  // going into s: q is 2^64 or more, 20 digits, and below 2^128
  int k = n < -900 ? 900 : -n;
  w[0] = m;
  for (len = 1; 64 * (len - 1) + bit_width(w[len - 1]) <= k + 64;
       exp -= 19) {
    uint64_t carry = 0;
    for (int t = 0; t < len; t++) {
      ulll p = (ulll)w[t] * da_powers[19] + carry;
      w[t] = (uint64_t)p;
      carry = (uint64_t)(p >> 64);
    }
    w[len] = carry;
    len += carry != 0;
  }
  // B has 64 i + b + 65 bits at least: w[i + 1] is in B, and w[i + 2]
  // in B or the word above it
  int i = k >> 6, b = k & 63;
  w[len] = 0;
  for (int t = 0; t < i; t++) s |= w[t];
  s |= w[i] << 1 << (63 - b);
  ulll q = ((ulll)w[i + 1] << 64 | w[i]) >> b
           | (ulll)w[i + 2] << 1 << (127 - b);
  return da_round_wide(q | (s != 0), exp, x.r & SIGN_MASK);
}

/* With x and y in either order, the result is y, which C asks for
   when they are equal, or the first NaN, x when it is one. */
da da_nextafter(da x, da y) {
  int c = da_compare(x, y);
  if (c == -1) return da_succ(x);
  if (c == 1) return da_pred(x);
  return (x.r & ~SIGN_MASK) > DA_R_INFINITY ? x : y;
}

/* The remainder r of n rounded to nearest is that of n truncated when
   it has the sign of x, a zero always having it. Otherwise n was
   rounded away from zero, and the result is r + |y| with the sign of
   x, which da_add gives exactly: it is a multiple of the unit of y,
   less than |y|, or x itself. A NaN r, of either sign, is returned
   by da_add, being its first operand. */
da da_fmod(da x, da y) {
  da r = da_remainder(x, y);
  if ((r.r ^ x.r) >> 63) return da_add(r, da_copysign(y, x));
  return r;
}

/* da_remainder(y, 2) tells the integers y from the others, a zero for
   the even ones and ±1 for the odd ones, and is NaN for an infinite
   or NaN y, after which z, NaN for a NaN y, is the result. */
da da_pow(da x, da y) {
  if (!(y.r << 1) || x.r == ONE
      || x.r == (ONE | SIGN_MASK) && y.r << 1 == DA_R_INFINITY << 1)
    return (da){ONE};
  // a non-negative x, or a NaN, which da_powr returns
  if (!(x.r >> 63) || x.r << 1 > DA_R_INFINITY << 1)
    return da_powr(x, y);
  uint64_t ax = x.r & ~SIGN_MASK;
  uint64_t a = da_remainder(y, (da){DA_R(2, 0)}).r & ~SIGN_MASK;
  // a finite nonzero x and a y that is no integer: decided before
  // da_powr, whose rounding would raise the inexact flag
  if (a != ONE && a - 1 < DA_R_INFINITY && ax - 1 < DA_R_INFINITY - 1)
    return (da){DA_R_NAN};
  // an odd y, and otherwise an even y, an infinite or NaN one, or
  // x = -0 or -inf, whose powers by a y that is no integer are those
  // of |x|
  da z = da_powr(da_abs(x), y);
  return a == ONE ? da_neg(z) : z;
}

/* FP(f), the function f of <math.h> for a binary_fp. POW, ERF,
   TGAMMA and SIN, those whose errors C does not bound: with
   DA_TEST_MATH, functions that the program defines instead, as
   test-math-random.c does, correctly rounded. */
#ifdef DA_BINARY_FP_DOUBLE
#define FP(f) f
#else
#define FP(f) f##l
#endif
#ifdef DA_TEST_MATH
binary_fp pow_mpfr(binary_fp, binary_fp), erf_mpfr(binary_fp),
    tgamma_mpfr(binary_fp), sin_mpfr(binary_fp);
#define POW pow_mpfr
#define ERF erf_mpfr
#define TGAMMA tgamma_mpfr
#define SIN sin_mpfr
#else
#define POW FP(pow)
#define ERF FP(erf)
#define TGAMMA FP(tgamma)
#define SIN FP(sin)
#endif

/* pi, rounded once to a long double, and possibly once more to a double,
   which gives the double nearest pi too */
static const binary_fp pi = 3.14159265358979323846264338327950288L;

/* x as a binary_fp, from m and e of int64_and_exp_of_da: m times
   10^e, or m divided by 10^-e for a negative e, the power of ten
   having then no negative exponent. A significand of 64 bits holds m
   and the powers up to 10^27, 5^27 being below 2^64: where powl
   returns those exactly, as a correctly rounded one does, the
   product or the division is the only rounding, and the result the
   nearest long double. A product by 10^e for a negative e would
   round twice from 10^-1 on. Beyond 10^27, powl rounds, and the
   operation again; in a significand of 53 bits, m is rounded too,
   and the powers from 10^23 on. -0, whose m is 0, gets its sign back from
   copysignl. Infinities and NaNs have e above 112, and
   m = ±DA_DECADE_LO for an infinity. */
binary_fp long_double_of_da_approx(da x) {
  da_int64_and_exp p = int64_and_exp_of_da(x);
  if (DA_INT64_AND_EXP_EXCEPTIONAL(p)) {
    if (p.m == DA_DECADE_LO || p.m == -(int64_t)DA_DECADE_LO)
      return FP(copysign)(INFINITY, (binary_fp)p.m);
    return NAN;
  }
  binary_fp m = p.m;
  return FP(copysign)(p.e < 0 ? m / POW(10, -p.e) : m * POW(10, p.e),
                      (binary_fp)(int64_t)x.r);
}

/* The da nearest to x but for x within a few units of the last place
   of a long double of the midpoint of two da, whose neighbour may be
   returned. m × 10^e is x with m = x 10^-e rounded to an integer, f
   being floor(log10(2^k)) for the binary exponent k of x, which is
   (78913 k) >> 18 for |k| <= 1650: 10^f <= x < 2 10^(f+1) and m is
   from 10^17 to 2 10^18, which an int64_t holds, with 1 to 2 digits
   more than a da. Below 2^-475, 1.03e-143, x is under half the least
   subnormal and rounds to zero, and from 2^429 on, 1.39e129, it is
   over DA_R_MAX and rounds to an infinity: k is from -475 to 428 in
   between. The zeros and the infinities go with these two, tested
   on the magnitude and kept from ilogbl, which sets errno for them.
   A NaN gives the default NaN, as an argument outside the domain
   does. */
da da_of_long_double_approx(binary_fp x) {
  uint64_t s = signbit(x) ? SIGN_MASK : 0;
  if (x != x) return (da){DA_R_NAN};
  if (FP(fabs)(x) < 0x1p-475) return (da){s};
  if (FP(fabs)(x) >= 0x1p429) return (da){s + DA_R_INFINITY};
  int k = FP(ilogb)(x);
  int f = k * 78913 >> 18;
  return da_of_int64_and_exp(FP(llrint)(x * POW(10, 17 - f)), f - 17);
}

/* A NaN argument is returned unchanged, as C asks for. */
da da_erf(da x) {
  if ((x.r & ~SIGN_MASK) > DA_R_INFINITY) return x;
  return da_of_long_double_approx(ERF(long_double_of_da_approx(x)));
}

/* A finite x as q + *d: q is m / 10^-e as in
   long_double_of_da_approx, and *d what was dropped, over 10^-e: by
   the division, its remainder m - q 10^-e, which fmal gives exactly,
   and by m as a long double, nothing in a significand of 64 bits.
   Below 10^-27, a power that powl rounds and an x under 4.1e-12, *d
   misses the error of the power, and from e = 0 on it is 0: Gamma is
   1/x for the former, and overflows or has an integer x for the
   latter, which no *d changes. */
static binary_fp with_rest(da x, binary_fp *d) {
  da_int64_and_exp p = int64_and_exp_of_da(x);
  binary_fp m = p.m;
  *d = 0;
  if (p.e >= 0) return m * POW(10, p.e);
  binary_fp t = POW(10, -p.e), q = m / t;
  *d = ((p.m - (int64_t)m) - FP(fma)(q, t, -m)) / t;
  return q;
}

/* Gamma(a + d) for a > 0 and d a rounding error of a, to the first
   order: Gamma(a) a^d, where a^d is exp(d log a) for
   exp(d psi(a)). log a - psi(a) goes from 1/(2a) for a large a to
   1/a next to 0: once times d, less than a rounding of a long
   double. a^d is positive whatever a and d, as the factor it stands
   for: 1 + d psi(a) is not from 2.5e14 on in a significand of 53
   bits, where Gamma(a) is infinite and would get its sign. */
static binary_fp gamma_ld(binary_fp a, binary_fp d) {
  return TGAMMA(a) * POW(a, d);
}

/* Gamma multiplies the relative error of its argument a by a psi(a),
   380 at 86, next to the overflow: there, the rounding of x to a
   long double of 64 bits would be near an ULP of a da in Gamma(x).
   So x goes as q + d, and gamma_ld takes d into account.
   For a negative x, Gamma(x) is pi / (sin(pi x) Gamma(1-x)). Gamma
   is steeper yet near the negative integers, where it multiplies
   the relative error of q by x over the distance to the integer,
   up to 4e16 for the da next to one: sin(pi x) comes from the
   distance t of x to the nearest integer, computed exactly.
   da_remainder(x, 2) is x - 2k exactly, from -1 to 1. At most 1/2 in
   magnitude, it is the distance of x to the even integer 2k, and
   sin(pi x) is sin(pi t). Above, x is nearer the odd integer 2k+1
   than 2k, at the distance t -/+ 1, which da_sub gives exactly,
   having no more digits, and sin(pi x) is -sin(pi t). A t of 0 is
   for an integer x, whose Gamma is NaN, the default NaN as for an
   argument outside the domain. 1 - x, above 1, is a + (e - d) for a,
   the long double nearest 1 - q, and e, what that rounding dropped,
   from the six operations of TwoSum. */
da da_tgamma(da x) {
  uint64_t ax = x.r & ~SIGN_MASK;
  if (ax > DA_R_INFINITY) return x;
  // zeros and infinities, whose Gamma is that of C's tgammal
  if (ax - 1 >= DA_R_INFINITY - 1)
    return da_of_long_double_approx(
        TGAMMA(long_double_of_da_approx(x)));
  binary_fp d, q = with_rest(x, &d);
  if (!(x.r >> 63)) return da_of_long_double_approx(gamma_ld(q, d));
  da t = da_remainder(x, (da){DA_R(2, 0)});
  int odd = (t.r & ~SIGN_MASK) > DA_R(5, -1);
  if (odd) t = da_sub(t, da_copysign((da){ONE}, t));
  if (!(t.r << 1)) return (da){DA_R_NAN};
  binary_fp s = SIN(pi * long_double_of_da_approx(t));
  if (odd) s = -s;
  binary_fp a = 1 - q, b = a - 1, e = (1 - (a - b)) + (-q - b);
  return da_of_long_double_approx(pi / (s * gamma_ld(a, e - d)));
}
