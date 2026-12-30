/* The best calls to multiply by a constant, one or two of them.

     make suggest_mul
     ./suggest_mul K ...                    the calls for each K
     ./suggest_mul test [seed [count]]      the checks

   It needs GMP, which the library doesn't.

   K is a positive number or the quotient of two, each an integer or
   a decimal number, with an exponent or not: 5/9, 2.54e-2,
   3.14159265358979323846264338327950288/180. An irrational constant
   takes 25 digits or more, for a relative error of 1e-21 or less to
   mean something.

   All the functions that multiply round ties to even and raise the
   inexact flag for inexact products only, but da_mul_prepared, which
   does neither and takes any K. So there are two calls at most: the
   fastest of the other functions among those that can express K, if
   any can, and da_mul_prepared unless it is no faster.

   The constant that da_mul_prepared applies is c w 2^-(64+s) 10^e, for
   K' = K 10^-e from 1/10 to 1: c is K' 2^(64+s) / w rounded to an
   integer of 64 bits. Each w from 1 to 255 has its own rounding error,
   and the w kept is the one with the smallest. One word c alone is
   within 5.4e-20 of K, and with the best w, usually within 1e-21.

   S, the least significand whose product by 10 K' reaches HI + 4, the
   midpoint between two decades, follows from c, w and s. So do the
   conditions that rule out some w: s from 1 to 8, and 10 w (S - 1)
   below 2^64. The contract in dec-alpha.h has them all. */
#include <stdio.h> /* before gmp.h, for gmp_fprintf */
#include "test-random.h"

/* ---- the constant ---- */

/* The decimal number at *s, which moves past it. Returns 0 when there
   is none, 2 when it may be another one rounded, having a point and
   from 6 to 24 digits, leading zeros aside, and 1 otherwise. */
static int number(mpq_t q, const char **s) {
  const char *p = *s;
  int any = 0, point = 0, n = 0;
  long e = 0;
  mpz_t t;
  mpq_set_ui(q, 0, 1);
  for (;; p++) {
    char c = *p;
    if (c == '.' && !point) {
      point = 1;
      continue;
    }
    if (c < '0' || c > '9') break;
    any = 1;
    e -= point;
    mpz_mul_ui(mpq_numref(q), mpq_numref(q), 10);
    mpz_add_ui(mpq_numref(q), mpq_numref(q), c - '0');
    n += mpq_sgn(q) != 0;
  }
  if (!any) return 0;
  char c = *p;
  if (c == 'e' || c == 'E') {
    char *end;
    long f = strtol(p + 1, &end, 10);
    if (end == p + 1 || f < -9999 || f > 9999) return 0;
    e += f;
    p = end;
  }
  mpz_init(t);
  mpz_ui_pow_ui(t, 10, labs(e));
  if (e < 0) mpq_set_den(q, t);
  else mpz_mul(mpq_numref(q), mpq_numref(q), t);
  mpq_canonicalize(q);
  mpz_clear(t);
  *s = p;
  return point && n > 5 && n < 25 ? 2 : 1;
}

/* K, from its text: 0 if it is not a positive number or a quotient of
   two, 2 if one may be rounded, 1 otherwise */
static int constant(mpq_t k, const char *s) {
  int n = number(k, &s), d = 1;
  if (n && *s == '/') {
    mpq_t q;
    mpq_init(q);
    s++;
    d = number(q, &s);
    if (mpq_sgn(q) == 0) d = 0;
    if (d) mpq_div(k, k, q);
    mpq_clear(q);
  }
  if (!n || !d || *s || mpq_sgn(k) == 0) return 0;
  return n > d ? n : d;
}

/* ---- da_mul_prepared ---- */

/* K' in k1, and the arguments for it in p, but for e, returned. p->w is
   0 when no w fits, for a K' within 1e-16 of 1. */
static int prepare(prepared *p, mpq_t k1, const mpq_t k) {
  int e = 0;
  mpz_t c, t, err, best;
  mpz_inits(c, t, err, best, NULL);
  mpq_set(k1, k);
  mpz_ptr n = mpq_numref(k1), d = mpq_denref(k1);
  for (; mpz_cmp(n, d) >= 0; e++) mpz_mul_ui(d, d, 10);
  for (; mpz_mul_ui(t, n, 10), mpz_cmp(t, d) < 0; e--) mpz_set(n, t);
  mpq_canonicalize(k1);
  p->w = 0;
  for (unsigned w = 1; w <= 255; w++) {
    int s = -1;
    do { /* c = K' 2^(64+s) / w, to nearest */
      s++;
      mpz_mul_2exp(c, n, 65 + s);
      mpz_mul_ui(t, d, w);
      mpz_add(c, c, t);
      mpz_mul_2exp(t, t, 1);
      mpz_fdiv_q(c, c, t);
    } while (mpz_sizeinbase(c, 2) < 64);
    if (s < 1 || s > 8 || mpz_sizeinbase(c, 2) > 64) continue;
    /* S - 1 */
    mpz_set_ui(t, HI + 4);
    mpz_mul_2exp(t, t, 64 + s);
    mpz_sub_ui(t, t, 1);
    mpz_mul_ui(err, c, 10 * w);
    mpz_fdiv_q(t, t, err);
    uint64_t below = mpz_cmp_ui(t, HI) < 0 ? mpz_get_ui(t) : HI;
    if (below < LO || below > UINT64_MAX / (10 * w)) continue;
    /* the error times d 2^72, a factor that is the same for all w */
    mpz_mul_ui(err, c, w);
    mpz_mul(err, err, d);
    mpz_mul_2exp(err, err, 8 - s);
    mpz_mul_2exp(t, n, 72);
    mpz_sub(err, err, t);
    if (p->w && mpz_cmpabs(err, best) >= 0) continue;
    mpz_swap(best, err);
    *p = (prepared){s, w, mpz_get_ui(c), below,
                    (below - LO) << 9 | (uint64_t)s};
  }
  mpz_clears(c, t, err, best, NULL);
  return e;
}

/* r = c w 2^-(64+s), the constant applied but for 10^e */
static void applied(mpq_t r, const prepared *p) {
  mpq_set_ui(r, p->c, 1);
  mpz_mul_ui(mpq_numref(r), mpq_numref(r), p->w);
  mpq_div_2exp(r, r, 64 + p->s);
}

/* r = (constant applied - K) / K */
static void error(mpq_t r, const prepared *p, const mpq_t k1) {
  mpq_t one;
  mpq_init(one);
  mpq_set_ui(one, 1, 1);
  applied(r, p);
  mpq_div(r, r, k1);
  mpq_sub(r, r, one);
  mpq_clear(one);
}

/* The first odd multiple of d / 2 from lo to hi, 0 if there is none or
   if d is odd: the products by n / d in lowest terms that are ties are
   those of these multiples. */
static uint64_t half_odd(mpz_srcptr d, const mpz_t lo, const mpz_t hi) {
  uint64_t r = 0;
  mpz_t h, m;
  if (mpz_odd_p(d)) return 0;
  mpz_inits(h, m, NULL);
  mpz_fdiv_q_2exp(h, d, 1);
  mpz_cdiv_q(m, lo, h);
  mpz_setbit(m, 0);
  mpz_mul(m, m, h);
  if (mpz_cmp(m, hi) <= 0) r = mpz_get_ui(m);
  mpz_clears(h, m, NULL);
  return r;
}

/* A significand whose product by K', from 1/10 to 1, is a tie, 0 if
   there is none. With S the quotient of HI + 4 by 10 K', that is S
   itself when it is an integer, its product being the midpoint between
   two decades, or from S on, a tie of K', or below it, one of 10 K'
   with a product up to HI. */
static uint64_t tie(const mpq_t k1) {
  uint64_t r;
  mpz_t lo, hi;
  mpq_t s, k10;
  mpz_inits(lo, hi, NULL);
  mpq_inits(s, k10, NULL);
  mpq_set_ui(k10, 10, 1);
  mpq_mul(k10, k10, k1);
  mpq_set_ui(s, HI + 4, 1);
  mpq_div(s, s, k10);
  mpz_cdiv_q(lo, mpq_numref(s), mpq_denref(s));
  mpz_set_ui(hi, HI);
  if (mpz_cmp_ui(mpq_denref(s), 1) == 0 && mpz_cmp(lo, hi) <= 0)
    r = mpz_get_ui(lo);
  else r = half_odd(mpq_denref(k1), lo, hi);
  if (!r) {
    mpz_set_ui(lo, LO);
    mpz_mul(hi, hi, mpq_denref(k10));
    mpz_fdiv_q(hi, hi, mpq_numref(k10));
    r = half_odd(mpq_denref(k10), lo, hi);
  }
  mpz_clears(lo, hi, NULL);
  mpq_clears(s, k10, NULL);
  return r;
}

/* The products by K that da_mul_prepared gives, the subnormal ones
   aside:
   NEAREST  all are correctly rounded: none is a tie, they are 1 / 2d
            or more away from a midpoint, d being the denominator of
            K', and the constant applied moves them by less
   TIES     some are ties, which may not go to even
   UNSURE   none is a tie, but some may be moved past a midpoint, as
            for all irrational constants */
typedef enum { NEAREST, TIES, UNSURE } quality;

static quality judge(const mpq_t k1, const mpq_t err) {
  if (tie(k1)) return TIES;
  mpq_t moved;
  mpq_init(moved);
  mpq_set_ui(moved, HI + 4, 1);
  mpz_mul(mpq_numref(moved), mpq_numref(moved), mpq_denref(k1));
  mpq_mul(moved, moved, err);
  mpq_abs(moved, moved);
  int nearest = mpq_cmp_ui(moved, 1, 2) < 0;
  mpq_clear(moved);
  return nearest ? NEAREST : UNSURE;
}

/* ---- the other functions ---- */

/* z loses its factors f; returns their number */
static int strip(mpz_t z, unsigned f) {
  mpz_t t;
  mpz_init_set_ui(t, f);
  int n = (int)mpz_remove(z, z, t);
  mpz_clear(t);
  return n;
}

/* K = m / n 10^j, returning j: n is 1 if it can be, and otherwise HI at
   most if it can be. A factor 5 of n is a factor 2 of m and one 1/10,
   and conversely. */
static int terms(mpz_t m, mpz_t n, const mpq_t k) {
  mpz_set(n, mpq_denref(k));
  strip(n, 2);
  strip(n, 5);
  uint64_t most = mpz_cmp_ui(n, 1) == 0 ? 1 : HI;
  mpz_set(m, mpq_numref(k));
  mpz_set(n, mpq_denref(k));
  int j = -strip(n, 10);
  for (unsigned f = 5; f; f = f == 5 ? 2 : 0)
    for (; mpz_cmp_ui(n, most) > 0 && mpz_divisible_ui_p(n, f); j--) {
      mpz_divexact_ui(n, n, f);
      mpz_mul_ui(m, m, 10 / f);
    }
  return j + strip(m, 10);
}

/* A call, y and z being the da m 10^j and n:
   SCALE   da_scaleup(x, j) or da_scaledown(x, j)
   TWICE   da_twice(x)
   HALF    da_half(x)
   UP      da_up_40ths(x, m)
   DOWN    da_down_360ths(x, m)
   MUL     da_mul(x, y)
   DIV     da_div(x, y)
   MULDIV  da_muldiv(x, y, z)
   UINT64  da_mul_uint64(x, m, j)
   NONE    no function but da_mul_prepared
   They are in the order of preference, the fastest first. The first
   three are not slower than da_mul_prepared, or hardly. */
typedef enum {
  SCALE, TWICE, HALF, UP, DOWN, MUL, DIV, MULDIV, UINT64, NONE
} function;
typedef struct { function f; uint64_t m, n; int j; } call;

/* K d if it is an integer from lo to hi, 0 otherwise */
static uint64_t in_parts(const mpq_t k, unsigned d, unsigned lo,
                         unsigned hi) {
  mpq_t w;
  mpq_init(w);
  mpq_set_ui(w, d, 1);
  mpq_mul(w, w, k);
  int ok = mpz_cmp_ui(mpq_denref(w), 1) == 0
           && mpq_cmp_ui(w, lo, 1) >= 0 && mpq_cmp_ui(w, hi, 1) <= 0;
  uint64_t r = ok ? mpz_get_ui(mpq_numref(w)) : 0;
  mpq_clear(w);
  return r;
}

/* K = m / n 10^j in r, if m and n fit in it, n in a da. Returns
   whether m 10^j is a da too: |j| up to 100 keeps it normal. */
static int quotient(call *r, const mpq_t k) {
  mpz_t m, n;
  mpz_inits(m, n, NULL);
  int j = terms(m, n, k), das = 0;
  *r = (call){NONE, 0, 0, j};
  if (mpz_sizeinbase(m, 2) <= 64 && mpz_cmp_ui(n, HI) <= 0) {
    r->m = mpz_get_ui(m);
    r->n = mpz_get_ui(n);
    das = r->m <= HI && abs(j) <= 100;
  }
  mpz_clears(m, n, NULL);
  return das;
}

/* The first of the functions that can express K */
static call choose(const mpq_t k) {
  call q, i;
  mpq_t inverse;
  mpq_init(inverse);
  mpq_inv(inverse, k);
  int das = quotient(&q, k), inverse_das = quotient(&i, inverse);
  mpq_clear(inverse);
  uint64_t w;
  if (q.m == 1 && q.n == 1 && q.j >= -255 && q.j <= 254) q.f = SCALE;
  else if (mpq_cmp_ui(k, 2, 1) == 0) q.f = TWICE;
  else if (mpq_cmp_ui(k, 1, 2) == 0) q.f = HALF;
  else if ((w = in_parts(k, 40, 40, 400))) q = (call){UP, w, 0, 0};
  else if ((w = in_parts(k, 360, 36, 360))) q = (call){DOWN, w, 0, 0};
  else if (das && q.n == 1) q.f = MUL;
  else if (inverse_das && i.n == 1) {
    q = i;
    q.f = DIV;
  }
  else if (das) q.f = MULDIV;
  else if (q.n == 1) q.f = UINT64;
  return q;
}

/* ---- the calls ---- */

static void print_call(call q) {
  char y[64];
  sprintf(y, "(da){DA_R(%" PRIu64 ", %d)}", q.m, q.j);
  switch (q.f) {
  case SCALE:
    printf("da_scale%s(x, %d)\n", q.j < 0 ? "down" : "up", q.j);
    break;
  case TWICE: puts("da_twice(x)"); break;
  case HALF: puts("da_half(x)"); break;
  case UP: printf("da_up_40ths(x, %" PRIu64 ")\n", q.m); break;
  case DOWN: printf("da_down_360ths(x, %" PRIu64 ")\n", q.m); break;
  case MUL: printf("da_mul(x, %s)\n", y); break;
  case DIV: printf("da_div(x, %s)\n", y); break;
  case MULDIV:
    printf("da_muldiv(x, %s, (da){DA_R(%" PRIu64 ", 0)})\n", y, q.n);
    break;
  case UINT64:
    printf("da_mul_uint64(x, UINT64_C(%" PRIu64 "), %d)\n", q.m, q.j);
    break;
  case NONE: break;
  }
}

/* The calls for K, as C with comments; 0 if K has none. */
static int print(const char *name) {
  static const char *const results[] = {
    [NEAREST] = "All normal results are correctly rounded.",
    [TIES] = "Some ties don't go to even.",
    [UNSURE] = "A few results may be misrounded."};
  prepared p = {0};
  call q = {NONE, 0, 0, 0};
  int e = 0;
  mpq_t k, k1, err;
  mpq_inits(k, k1, err, NULL);
  int read = constant(k, name);
  if (read) {
    e = prepare(&p, k1, k);
    q = choose(k);
  }
  int ok = p.w || q.f != NONE;
  if (!read)
    fprintf(stderr, "%s: not a positive number, or a quotient of two\n",
            name);
  else if (!ok)
    fprintf(stderr, "%s: within 1e-16 of a power of ten, below it\n",
            name);
  if (ok) printf("/* K = %s\n   ", name);
  if (q.f != NONE) {
    puts("Correctly rounded, and the inexact flag is right. */");
    print_call(q);
  }
  if (p.w && q.f > HALF) {
    error(err, &p, k1);
    double r = mpq_get_d(err);
    if (q.f != NONE) printf("/* Faster. ");
    printf("%s\n   The inexact flag is always raised.\n"
           "   The constant applied is ", results[judge(k1, err)]);
    if (mpq_sgn(err) == 0) printf("exactly K");
    else
      printf("%.2g %s K in relative terms", r < 0 ? -r : r,
             r < 0 ? "below" : "above");
    printf(". */\nda_mul_prepared(x, %d * 256 + %u, 0x%016" PRIx64
           ",\n                0x%016" PRIx64 ")\n",
           e, p.w, p.c, p.ts);
  }
  if (ok && read == 2)
    puts("/* If a number given is itself rounded, give the quotient it\n"
         "   comes from, or 25 digits or more. */");
  mpq_clears(k, k1, err, NULL);
  return ok;
}

/* ---- the checks ----

   da_mul_prepared with the arguments computed, against the rounding of
   the exact product by the constant applied, and by K when all results
   are announced as correctly rounded; the constant applied, against K;
   the tie found when some are announced; and the other function
   suggested, against the rounding of the exact product by K. */

static void fail(const char *name, const char *why, uint64_t sd) {
  failure(name, why);
  printf("  significand %" PRIu64 "\n", sd);
  stop();
}

/* The product of sd at biased exponent e by k, from 1/10 to 1, ties
   going to even or else away from zero. The result is normal. */
static da product(const mpq_t k, uint64_t sd, int e, int even) {
  mpz_t v, t;
  mpz_inits(v, t, NULL);
  mpz_mul_ui(v, mpq_numref(k), sd);
  mpz_mul_ui(v, v, 10);
  mpz_mul_ui(t, mpq_denref(k), HI + 4);
  /* HI is even */
  if (mpz_cmp(v, t) >= even) mpz_divexact_ui(v, v, 10);
  else e--;
  mpz_mul_2exp(v, v, 1);
  mpz_add(v, v, mpq_denref(k));
  mpz_mul_2exp(t, mpq_denref(k), 1);
  mpz_fdiv_qr(v, t, v, t);
  uint64_t q = mpz_get_ui(v);
  if (even && mpz_sgn(t) == 0) q &= ~UINT64_C(1);
  mpz_clears(v, t, NULL);
  return enc(q < LO ? LO : q < HI ? q : HI, e);
}

static da apply(call q, da x) {
  const da one = {DA_R(1, 0)};
  int w = (int)q.m;
  switch (q.f) {
  case SCALE: return q.j < 0 ? da_scaledown(x, q.j) : da_scaleup(x, q.j);
  case TWICE: return da_twice(x);
  case HALF: return da_half(x);
  case UP: return da_up_40ths(x, w);
  case DOWN: return da_down_360ths(x, w);
  case UINT64: return da_mul_uint64(x, q.m, q.j);
  default: break;
  }
  da y = da_mul_uint64(one, q.m, q.j);
  if (q.f == MUL) return da_mul(x, y);
  if (q.f == DIV) return da_div(x, y);
  return da_muldiv(x, y, da_mul_uint64(one, q.n, 0));
}

/* whether the product of sd by K' is a tie */
static int is_tie(const mpq_t k1, uint64_t sd) {
  mpq_t v, t;
  mpq_inits(v, t, NULL);
  mpq_set_ui(v, sd, 1);
  mpq_mul(v, v, k1);
  mpq_set_ui(t, 10, 1);
  mpq_mul(t, t, v);
  int r = mpq_cmp_ui(t, HI + 4, 1) == 0;
  if (mpq_cmp_ui(t, HI, 1) <= 0) mpq_set(v, t);
  r |= mpz_cmp_ui(mpq_denref(v), 2) == 0;
  mpq_clears(v, t, NULL);
  return r;
}

static double worst; /* the largest error of a constant applied */

/* The function suggested for K, and in *what, if any arguments suit
   it, how da_mul_prepared does */
static function check(quality *what, const char *name) {
  prepared p;
  mpq_t k, k1, near, err;
  mpq_inits(k, k1, near, err, NULL);
  if (!constant(k, name)) fail(name, "not read", 0);
  int e = prepare(&p, k1, k), exp = BIAS - e;
  call q = choose(k);
  uint64_t t = 0;
  if (p.w) {
    applied(near, &p);
    error(err, &p, k1);
    double r = mpq_get_d(err);
    if (r < 0) r = -r;
    if (r > worst) worst = r;
    if (r > 0x1p-64) fail(name, "constant applied too far", 0);
    *what = judge(k1, err);
    if (*what == TIES) {
      t = tie(k1);
      if (t < LO || t > HI || !is_tie(k1, t)) fail(name, "not a tie", t);
    }
  }
  /* the exponent of x for a product near that of 1, or as near as
     can be: it is not normal for the largest or smallest K */
  if (exp < 0) exp = 0;
  if (exp > 254) exp = 254;
  int normal = exp + e > 0 && exp + e < 255;
  const uint64_t sds[] = {LO, LO + 1, HI - 1, HI, p.below - 1, p.below,
                          p.below + 1, p.below + 2, t};
  int fixed = sizeof sds / sizeof *sds;
  for (int i = 0; i < fixed + 100; i++) {
    uint64_t sd = i < fixed ? sds[i] : sd_rand();
    if (sd < LO || sd > HI) continue;
    da x = enc(sd, BIAS), y = enc(sd, exp);
    checks++;
    if (p.w) {
      if (da_mul_prepared(x, (int)p.w, p.c, p.ts).r
          != product(near, sd, BIAS, 0).r)
        fail(name, "not the product by the constant applied", sd);
      if (*what != TIES && is_tie(k1, sd))
        fail(name, "tie not announced", sd);
      if (*what == NEAREST && normal
          && da_mul_prepared(y, e * 256 + (int)p.w, p.c, p.ts).r
             != product(k1, sd, exp + e, 1).r)
        fail(name, "da_mul_prepared not correctly rounded", sd);
    }
    if (q.f != NONE && normal
        && apply(q, y).r != product(k1, sd, exp + e, 1).r)
      fail(name, "function suggested not correctly rounded", sd);
  }
  mpq_clears(k, k1, near, err, NULL);
  return q.f;
}

/* n digits, the first not 0; returns their end */
static char *digits_rand(char *p, int n) {
  for (int i = 0; i < n; i++) p[i] = (char)('0' + below(i ? 10 : 9) + !i);
  p[n] = 0;
  return p + n;
}

static int test(int argc, char **argv) {
  static const struct {
    const char *name;
    function f;
    quality what;
  } known[] = {
    {"1", SCALE, NEAREST}, {".1", SCALE, NEAREST},
    {"100", SCALE, NEAREST}, {"1e-142", SCALE, NEAREST},
    {"1E+128", SCALE, NEAREST}, {"1e254", SCALE, NEAREST},
    {"1e-255", SCALE, NEAREST}, {"1e255", UINT64, NEAREST},
    {"2", TWICE, TIES}, {"4/8", HALF, TIES},
    {"1.05", UP, TIES}, {"5/4", UP, TIES}, {"1.5", UP, TIES},
    {"9.975", UP, TIES}, {"3", UP, TIES},
    {"37/360", DOWN, TIES}, {"1/8", DOWN, TIES}, {"5/6", DOWN, TIES},
    {"1/3", DOWN, NEAREST}, {"2/3", DOWN, NEAREST},
    {"5/9", DOWN, NEAREST}, {"359/360", DOWN, TIES},
    {"1609.344/3600", MUL, NEAREST}, {"3.14159", MUL, TIES},
    {"12", MUL, TIES}, {"9.999999999999999", MUL, TIES},
    {"1.0000000000000001", MUL, TIES},
    {"40031996687737742", MUL, TIES},
    {"40031996687737743", UINT64, TIES},
    {"18446744073709551615e-9", UINT64, UNSURE},
    {"2e-142", UINT64, TIES},
    {"1/2.54", DIV, NEAREST}, {"10/7", DIV, NEAREST},
    {"1/70", DIV, NEAREST}, {"5/3", DIV, TIES},
    {"298023223876953125", DIV, TIES}, /* 5^25 */
    {"1/1234567", DIV, UNSURE},
    {"3/7", MULDIV, NEAREST}, {"7/3", MULDIV, TIES},
    /* an odd denominator, and S for only tie */
    {"61/65", MULDIV, TIES}, {"61/75", MULDIV, TIES},
    {"6.1/85", MULDIV, TIES},
    /* so close to 1/10 that S is next to HI: ties below S only */
    {"1000000000000001/9999999999999996", MULDIV, TIES},
    /* a denominator above HI, 7 5^25, that a power of ten reduces */
    {"33554432/7e25", MULDIV, UNSURE},
    {"18446744073709551617", NONE, UNSURE},
    {"0.49999999999999999999999", NONE, UNSURE},
    {"3.14159265358979323846264338327950288/180", NONE, UNSURE}};
  static const char ln_10[] = "2.302585092994045684017991454684364";
  static const char *const bad[] = {
    "", "0", "-1", "x", ".", "1e", "1/", "/2", "1/0", "1/2/3", "1.2.3",
    "2 "};
  long n = setup(argc, argv, 1000);
  printf("suggest_mul: seed %" PRIu64 "\n", seed);
  quality what = UNSURE;
  for (size_t i = 0; i < sizeof known / sizeof *known; i++) {
    if (check(&what, known[i].name) != known[i].f)
      fail(known[i].name, "not the function expected", 0);
    if (what != known[i].what)
      fail(known[i].name, "not the results expected", 0);
  }
  /* the closest constant for ln 10, that of da_ln_of_log10: above it,
     as truncating c wouldn't give */
  prepared p;
  mpq_t k, k1;
  mpq_inits(k, k1, NULL);
  if (check(&what, ln_10) != NONE || constant(k, ln_10) != 1
      || prepare(&p, k1, k) != 1 || p.w != 93
      || p.c != UINT64_C(0xa242acb89d14024d)
      || p.ts != UINT64_C(0x5f1694cfc94f5c08))
    fail(ln_10, "not the arguments expected", 0);
  for (size_t i = 0; i < sizeof bad / sizeof *bad; i++)
    if (constant(k, bad[i])) fail(bad[i], "read as a number", 0);
  mpq_clears(k, k1, NULL);
  for (long i = 0; i < n; i++) {
    char s[80], *q = digits_rand(s, between(1, 40));
    sprintf(q, "e%d", between(-170, 129));
    check(&what, s);
    q = digits_rand(s, between(1, 20));
    *q = '/';
    digits_rand(q + 1, between(1, 20));
    check(&what, s);
    int a = between(1, 999);
    sprintf(s, "%d/%d", a, between(1, 999));
    check(&what, s);
  }
  printf("%ld products as expected, constants within %.2g\n", checks,
         worst);
  return 0;
}

int main(int argc, char **argv) {
  if (argc > 1 && strcmp(argv[1], "test") == 0)
    return test(argc - 1, argv + 1);
  if (argc < 2) {
    fputs("usage: suggest_mul K ... | test [seed [count]]\n", stderr);
    return 2;
  }
  for (int i = 1; i < argc; i++) {
    if (i > 1) puts("");
    if (!print(argv[i])) return 1;
  }
  return 0;
}
