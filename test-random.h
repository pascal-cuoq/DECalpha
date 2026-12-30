/* What the random tests, test-random.c, test-math-random.c,
   test-asm.c and the self-test of suggest_mul.c, share: the
   layout of the representation, its decoding into GMP integers and
   rationals, the random generator with the operands it builds without
   an oracle, and the start of main. */
#ifndef TEST_RANDOM_H
#define TEST_RANDOM_H

#include <gmp.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "dec-alpha.h"

#define SIGN UINT64_C(0x8000000000000000)
/* as integer constants, usable in static initialisers; setup checks
   them */
#define INF (UINT64_C(0x7f80000000000000) + LO)
#define NAN_R (INF + 1)
#define LO DA_DECADE_LO
#define HI DA_DECADE_HI
#define EXP_SHIFT 55
#define SD_MASK ((UINT64_C(1) << EXP_SHIFT) - 1)
#define BIAS 142
#define NPOW 512

static mpz_t pow10z[NPOW]; /* 10^0 .. 10^(NPOW-1) */

static inline void set_u64(mpz_t z, uint64_t v) {
  mpz_import(z, 1, 1, sizeof v, 0, 0, &v);
}

/* out = num * 10^pow, pow of either sign */
static inline void set_q(mpq_t out, const mpz_t num, int pow) {
  if (pow >= 0) {
    mpz_mul(mpq_numref(out), num, pow10z[pow]);
    mpz_set_ui(mpq_denref(out), 1);
  }
  else {
    mpz_set(mpq_numref(out), num);
    mpz_set(mpq_denref(out), pow10z[-pow]);
  }
  mpq_canonicalize(out);
}

static inline uint64_t mag(uint64_t r) { return r & ~SIGN; }
static inline int is_nan(uint64_t r) { return mag(r) > INF; }
static inline int is_inf(uint64_t r) { return mag(r) == INF; }

/* The encoding of a normal value. */
static inline da enc(uint64_t sd, int e) {
  return (da){LO + ((sd - LO) | ((uint64_t)e << EXP_SHIFT))};
}

/* the biased exponent of the magnitude of x, 0 for a subnormal and 255
   for inf and NaN */
static inline int expo(da x) {
  uint64_t m = mag(x.r);
  return m < LO ? 0 : (int)((m - LO) >> EXP_SHIFT);
}

/* z = the value of the magnitude r (no sign bit, at most INF) times
   10^142, which is the integer sd * 10^e. Decoding INF this way gives
   LO * 10^113, the value that would follow the largest finite one: it is
   the threshold above which results overflow, midpoint rule included. */
static inline void z_of(mpz_t z, uint64_t r) {
  if (r < LO) {
    set_u64(z, r);
    return;
  }
  uint64_t o = r - LO;
  set_u64(z, LO + (o & SD_MASK));
  mpz_mul(z, z, pow10z[o >> EXP_SHIFT]);
}

/* q = the value of the magnitude r */
static inline void q_of(mpq_t q, uint64_t r) {
  mpz_t z;
  mpz_init(z);
  z_of(z, r);
  set_q(q, z, -BIAS);
  mpz_clear(z);
}

/* ---- reporting ---- */

/* As in Linux: the branch the compiler should lay out as the
   fall-through, here the success of a check. __has_builtin, in GCC 10
   and Clang, tells whether __builtin_expect exists; an older GCC has
   it without the test. It must be nested: a preprocessor without
   __has_builtin cannot parse __has_builtin(...) even after a false
   operand of &&. Elsewhere, the hint is dropped. */
#if defined __has_builtin
#if __has_builtin(__builtin_expect)
#define HAVE_BUILTIN_EXPECT
#endif
#elif defined __GNUC__
#define HAVE_BUILTIN_EXPECT
#endif
#ifdef HAVE_BUILTIN_EXPECT
#define likely(x) __builtin_expect(!!(x), 1)
#define unlikely(x) __builtin_expect(!!(x), 0)
#else
#define likely(x) (x)
#define unlikely(x) (x)
#endif

static long checks;
static uint64_t seed; /* the seed of the generator, set by setup() */

/* The banner of a failure, before the caller shows the argument and
   the results, and the end of the program after them: the first
   failure stops it, with the seed that repeats the run. */
static inline void failure(const char *op, const char *why) {
  printf("\n*** FAILURE of %s: %s ***\n", op, why);
}
static inline void stop(void) {
  printf("*** STOPPED at the first failure, after %ld checks: "
         "seed %" PRIu64 " repeats it ***\n", checks, seed);
  exit(1);
}

static inline void show(const char *what, da d) {
  printf("  %5s = 0x%016" PRIx64 " = ", what, d.r);
  da_print(d);
  puts("");
}

/* ---- random inputs ----

   C leaves unspecified the order in which the arguments of a call and
   the operands of most operators are evaluated: at most one of them
   draws from the generator, or a seed would give a run that depends on
   the compiler. Helpers such as either_sign draw after their
   argument. */

static uint64_t state;

static inline uint64_t rnd(void) { /* splitmix64 */
  uint64_t z = (state += UINT64_C(0x9e3779b97f4a7c15));
  z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
  z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
  return z ^ (z >> 31);
}

static inline uint64_t below(uint64_t n) { return rnd() % n; }
static inline int between(int a, int b) {
  return a + (int)below(b - a + 1);
}
static inline int coin(void) { return rnd() >> 63; }
/* The bound of the exponent arguments, and one of any size within it */
#define E_MAX (1 << 29)
static inline int e_any(void) {
  int e = between(-E_MAX, E_MAX);
  return e / (1 << below(30));
}
static inline int exp_rand(void) { return (int)below(255); }
static inline uint64_t sd_rand(void) { return LO + below(HI - LO + 1); }

static inline da signed_da(uint64_t m, int neg) {
  return (da){m | (neg ? SIGN : 0)};
}

/* rnd() >> s, drawn after s */
static inline uint64_t rnd_shr(int s) { return rnd() >> s; }

/* x, a magnitude, with a sign drawn after it */
static inline da either_sign(da x) { return (da){x.r | rnd() & SIGN}; }

/* a normal value of biased exponent e, its significand drawn after e */
static inline da normal_rand(int e) { return enc(sd_rand(), e); }

/* a significand at a decade edge, a round number or the boundary
   midpoint */
static inline uint64_t sd_edge(void) {
  static const uint64_t base[] = {
    LO, HI, UINT64_C(5000000000000000), UINT64_C(10000000000000000),
    UINT64_C(20000000000000000), UINT64_C(20015998343868873),
    UINT64_C(10007999171934436), UINT64_C(8006399337547550)};
  uint64_t sd = base[below(8)];
  sd += below(5) - 2;
  return sd < LO ? LO : sd > HI ? HI : sd;
}

/* a significand with a particular arithmetic structure */
static inline uint64_t sd_shaped(void) {
  uint64_t sd = sd_rand();
  switch (below(4)) {
  case 0: /* odd */
    return sd | 1;
  case 1: /* trailing zero bits */
    return sd & ~(UINT64_C(0xffff) >> below(16));
  case 2: { /* trailing zero digits */
    uint64_t p = mpz_get_ui(pow10z[between(1, 15)]);
    sd -= sd % p;
    return sd < LO ? sd + p : sd;
  }
  default: /* a multiple of 5 */
    return sd - sd % 5 + 5 <= HI ? sd - sd % 5 + 5 : sd;
  }
}

/* Random biased exponents with e1 + e2 (sign 1) or e1 - e2 (sign -1) in
   [lo, hi] when the ranges allow. */
static inline void exps(int *e1, int *e2, int sign, int lo, int hi) {
  *e1 = exp_rand();
  int a = sign > 0 ? lo - *e1 : *e1 - hi;
  int b = sign > 0 ? hi - *e1 : *e1 - lo;
  if (a < 0) a = 0;
  if (a > 254) a = 254;
  if (b > 254) b = 254;
  if (b < a) b = a;
  *e2 = between(a, b);
}

/* the number of decimal digits of y, 0 for 0 */
static inline int udigits(uint64_t y) {
  int d = 0;
  for (; y; y /= 10) d++;
  return d;
}

static inline int digits(int64_t y) {
  return udigits(y < 0 ? -(uint64_t)y : (uint64_t)y);
}

/* an integer of any number of bits up to 63, of either sign */
static inline int64_t y_rand(void) {
  int64_t a = (int64_t)rnd_shr(between(1, 63));
  return coin() ? a : -a;
}

/* An accumulator of any content, white-box, as acc.c lays it out:
   m zero, small, of any width, next to 2^128 / 5, the bound of an m
   that can be multiplied by 5, or next to 2^128; the field f at
   either end or anywhere a sum of products puts it; the sticky bit
   once in four; or, once in eight, an infinity or a NaN, with the
   payloads next to the ends, beside an m that is then ignored. */
static inline void acc_rand(da_acc *a) {
  const uint64_t fifth = UINT64_C(0x3333333333333333);
  uint64_t hi = 0, lo = 0, ex;
  int w;
  switch (below(6)) {
  case 0: break;
  case 1: lo = below(1000); break;
  case 2:
    lo = fifth + below(7) - 3;
    hi = fifth;
    break;
  case 3:
    lo = rnd();
    hi = fifth + below(2);
    break;
  case 4:
    lo = -below(4) - 1;
    hi = -below(2) - 1;
    break;
  default:
    w = between(1, 128);
    lo = w > 64 ? rnd() : rnd_shr(64 - w);
    if (w > 64) hi = rnd_shr(128 - w);
    break;
  }
  switch (below(8)) {
  case 0:
    switch (below(4)) {
    case 0: ex = INF; break;
    case 1: ex = NAN_R + below(4); break;
    case 2: ex = SIGN - 1 - below(4); break;
    default: ex = INF + below(SIGN - INF); break;
    }
    break;
  case 1: ex = below(4) << 1; break;
  case 2: ex = ((UINT64_C(1) << 30) - 1 - below(3)) << 1; break;
  default: ex = below(600) << 1; break;
  }
  if (ex < INF) ex |= below(4) == 0;
  a->m[0] = lo;
  a->m[1] = hi;
  a->ex = ex | rnd() & SIGN;
}

/* a random number in the syntax strtoda accepts, built from a random
   value with a random layout: leading zeros, point position, exponent,
   and digits beyond the nineteen that are kept exactly */
static inline void random_numeral(char *buf) {
  char *p = buf;
  if (coin()) {
    *p = coin() ? '-' : '+';
    p++;
  }
  int lead = coin() ? 0 : between(0, 30);
  memset(p, '0', lead);
  p += lead;
  char mant[80];
  int n;
  switch (below(5)) {
  case 0: n = sprintf(mant, "%" PRIu64, rnd()); break;
  case 1: n = sprintf(mant, "%" PRIu64, sd_edge()); break;
  case 2: /* a midpoint */
    n = sprintf(mant, "%" PRIu64 "5", coin() ? sd_rand() : sd_edge());
    break;
  case 3: { /* a midpoint followed by digits, decisive or not */
    uint64_t sd = coin() ? sd_rand() : sd_edge();
    int zeros = between(0, 30);
    n = sprintf(mant, "%" PRIu64 "5%0*d%d", sd, zeros, 0, (int)below(2));
    break;
  }
  default: {
    uint64_t a = rnd();
    n = sprintf(mant, "%" PRIu64 "%" PRIu64, a, rnd());
    break;
  }
  }
  int point = coin() ? -1 : between(0, n);
  p += point < 0 ? sprintf(p, "%s", mant)
                 : sprintf(p, "%.*s.%s", point, mant, mant + point);
  if (coin()) {
    int e = coin() ? between(-160, 145) : between(-400, 400);
    char c = coin() ? 'e' : 'E';
    p += sprintf(p, "%c%s%d", c, e >= 0 && coin() ? "+" : "", e);
  }
  *p = 0;
}

/* The arguments of da_mul_prepared but for x and e, for a constant
   at random, K' = c w 2^-(64+s) being from 1/10 to 1: any c, one in
   four with trailing zeros, which ties need, and any s and w that
   the contract allows, rather than the closest to some constant */
typedef struct {
  int s;
  unsigned w;
  uint64_t c, below; /* S - 1 */
  uint64_t ts;
} prepared;

static inline prepared prepared_rand(void) {
  prepared p;
  mpz_t k, t;
  mpz_inits(k, t, NULL);
  do {
    p.s = between(1, 8);
    p.w = 1 + (unsigned)below(255);
    p.c = rnd() | SIGN;
    if (below(4) == 0) p.c &= ~UINT64_C(0) << between(1, 63);
    /* k = 10 K' 2^(64+s), 0 when K' is under 1/10 */
    set_u64(k, p.c);
    mpz_mul_ui(k, k, 10 * p.w);
    mpz_fdiv_q_2exp(t, k, 64 + p.s);
    if (mpz_sgn(t) == 0) continue;
    /* S - 1, the last significand with a product by 10 K' below
       HI + 4 */
    set_u64(t, HI + 4);
    mpz_mul_2exp(t, t, 64 + p.s);
    mpz_sub_ui(t, t, 1);
    mpz_fdiv_q(t, t, k);
    p.below = mpz_cmp_ui(t, HI) < 0 ? mpz_get_ui(t) : HI;
    if (p.below >= LO && p.below <= UINT64_MAX / (10 * p.w)) break;
  } while (1);
  mpz_clears(k, t, NULL);
  p.ts = (p.below - LO) << 9 | (uint64_t)p.s;
  return p;
}

/* a finite nonzero x to multiply by it, of biased exponent e when
   normal: any significand, one next to S, one whose product may be a
   tie, being a multiple of the power of 2 that c and w lack, or a
   subnormal x */
static inline da prepared_operand(prepared p, int e) {
  uint64_t sd = sd_rand();
  switch (below(8)) {
  case 0: case 1: sd = p.below + below(4) - 1; break;
  case 2: case 3: {
    int t = 63 + p.s - (int)below(3);
    for (uint64_t c = p.c; !(c & 1); c >>= 1) t--;
    for (unsigned w = p.w; !(w & 1); w >>= 1) t--;
    if (t >= 0 && t <= 55) sd = (sd >> t | 1) << t;
    break;
  }
  case 4: return either_sign((da){1 + below(LO - 1)});
  case 5: sd = sd_edge(); break;
  default: break;
  }
  if (sd < LO || sd > HI) sd = sd_rand();
  return either_sign(enc(sd, e));
}

/* The arguments of da_up_40ths, with up = 1 and d = 400, or of
   da_down_360ths, with up = 0 and d = 360, x w / d being the result,
   times 10 when up: any w allowed, and any x, a finite one, one at
   either end of the exponents, one next to the w that brings p = sd w
   to the bound d (HI + 4) / 10 between two decades, or one for which
   p, or 10 p below that bound, is a tie, if there is any */
typedef struct {
  int up, w, d;
  da x;
} parts;

static inline parts parts_rand(da any, da finite) {
  parts p;
  p.up = coin();
  p.d = p.up ? 400 : 360;
  p.w = below(4) == 0 ? p.d / 10 * between(1, 10)
                      : between(p.d / 10, p.d);
  uint64_t sd = sd_rand(), d = (uint64_t)p.d, w = (uint64_t)p.w;
  switch (below(8)) {
  case 0: p.x = any; return p;
  case 1: p.x = finite; return p;
  case 2: p.x = either_sign((da){below(coin() ? LO : 40)}); return p;
  case 3: case 4: sd = d / 10 * (HI + 4) / w + below(6) - 2; break;
  case 5: sd = sd_edge(); break;
  default: {
    uint64_t k = coin() ? 10 : 1;
    for (int i = 0; i < p.d && sd % d * w * k % d != d / 2; i++) sd++;
    break;
  }
  }
  if (sd < LO || sd > HI) sd = sd_rand();
  p.x = either_sign(enc(sd, below(4) ? exp_rand()
                            : coin() ? (int)below(3) : 254));
  return p;
}

/* The start of main, for the usage [seed] [count]: seeds the generator,
   with the time in seconds since 1970 by default, fills the table of
   powers and returns the count, count by default. The caller prints the
   seed, kept in seed, without which a failing run cannot be
   repeated. */
static inline long setup(int argc, char **argv, long count) {
  seed = state = argc > 1 ? strtoull(argv[1], NULL, 0)
                          : (uint64_t)time(NULL);
  if (unlikely(INF != DA_R_INFINITY || NAN_R != DA_R_NAN)) {
    puts("constants out of sync with dec-alpha.h");
    exit(1);
  }
  mpz_init_set_ui(pow10z[0], 1);
  for (int i = 1; i < NPOW; i++) {
    mpz_init(pow10z[i]);
    mpz_mul_ui(pow10z[i], pow10z[i - 1], 10);
  }
  return argc > 2 ? strtol(argv[2], NULL, 0) : count;
}

#endif
