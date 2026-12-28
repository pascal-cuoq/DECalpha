/* The arguments with which da_mul_q64_prepared multiplies by a constant.

     make prepare_constant
     ./prepare_constant K ...               the call for each K
     ./prepare_constant test [seed [count]] the checks

   It needs GMP, which the library doesn't.

   K is a positive number or the quotient of two, each an integer or
   a decimal number, with an exponent or not: 5/9, 2.54e-2,
   3.14159265358979323846264338327950288/180. An irrational constant
   takes 25 digits or more, for a relative error of 1e-21 or less to
   mean something.

   The constant applied is c w 2^-(64+s) 10^e, for K' = K 10^-e from
   1/10 to 1: c is K' 2^(64+s) / w rounded to an integer of 64 bits.
   Each w from 1 to 255 has its own rounding error, and the w kept is
   the one with the smallest. One word c alone is within 5.4e-20 of K,
   and with the best w, usually within 1e-21.

   S, the least significand whose product by 10 K' reaches HI + 4, the
   midpoint between two decades, follows from c, w and s. So do the
   conditions that rule out some w: s from 1 to 8, and 10 w (S - 1)
   below 2^64. The contract in dec-alpha.h has them all.

   The calls go to stdout, and to stderr, for a K that is rational for
   good, what da_mul_q64_prepared does less well than another function,
   or that it does as well. An irrational constant given with enough
   digits is not a quotient of two da, and gets no such advice. */
#include <stdio.h> /* before gmp.h, for gmp_fprintf */
#include "test-random.h"

/* ---- the constant ---- */

/* The decimal number at *s, which moves past it. Returns the number of
   its digits, leading zeros aside but at least 1, or 0 when there is
   no number. */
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
  return n ? n : 1;
}

/* 18 digits are more than a da has, and 24 leave an irrational constant
   further from its value than the constant applied is from K. */
static int few(int digits) { return digits > 17 && digits < 25; }

/* K, from its text: 0 if it is not a positive number or a quotient of
   two, 2 if one has few digits, 1 otherwise */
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
  return few(n) || few(d) ? 2 : 1;
}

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

/* r = (constant applied - K) / K */
static void error(mpq_t r, const prepared *p, const mpq_t k1) {
  mpq_t one;
  mpq_init(one);
  mpq_set_ui(one, 1, 1);
  mpq_set_ui(r, p->c, 1);
  mpz_mul_ui(mpq_numref(r), mpq_numref(r), p->w);
  mpq_div_2exp(r, r, 64 + p->s);
  mpq_div(r, r, k1);
  mpq_sub(r, r, one);
  mpq_clear(one);
}

/* ---- the advice ---- */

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

/* A significand whose product by K', from 1/10 to 1 excluded, is a
   tie, 0 if there is none. With S the quotient of HI + 4 by 10 K',
   that is S itself when it is an integer, its product being the
   midpoint between two decades, or from S on, a tie of K', or below
   it, one of 10 K' with a product up to HI. */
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
  if (mpz_cmp_ui(mpq_denref(s), 1) == 0) r = mpz_get_ui(lo);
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

/* What K = m / n 10^j is to da_mul_q64_prepared:
   IS_DA        a da
   IS_UINT64    m 10^j, for da_mul_uint64
   HAS_TIES     a quotient of two da, with products that are ties
   IS_NEAREST   one without, whose normal products are all correctly
                rounded: they are 1 / 2d or more away from a midpoint,
                d being the denominator of K', and the constant applied
                moves them by less
   IS_QUOTIENT  one without, for which this is not known
   IS_OTHER     none of these
   |j| up to 100 keeps m 10^j a normal da. */
typedef enum {
  IS_DA, IS_UINT64, HAS_TIES, IS_NEAREST, IS_QUOTIENT, IS_OTHER
} kind;

static kind classify(mpz_t m, mpz_t n, int *j, const mpq_t k,
                     const mpq_t k1, const mpq_t err) {
  *j = terms(m, n, k);
  int das = mpz_cmp_ui(m, HI) <= 0 && mpz_cmp_ui(n, HI) <= 0
            && abs(*j) <= 100;
  if (mpz_cmp_ui(n, 1) == 0)
    return das ? IS_DA
               : mpz_sizeinbase(m, 2) <= 64 ? IS_UINT64 : IS_OTHER;
  if (!das) return IS_OTHER;
  if (tie(k1)) return HAS_TIES;
  mpq_t moved;
  mpq_init(moved);
  mpq_set_ui(moved, HI + 4, 1);
  mpz_mul(mpq_numref(moved), mpq_numref(moved), mpq_denref(k1));
  mpq_mul(moved, moved, err);
  mpq_abs(moved, moved);
  int nearest = mpq_cmp_ui(moved, 1, 2) < 0;
  mpq_clear(moved);
  return nearest ? IS_NEAREST : IS_QUOTIENT;
}

static void advise(const char *name, kind what, const mpz_t m,
                   const mpz_t n, int j, int few_digits) {
  const char *more = "    An irrational constant takes 25 digits or "
                     "more.\n";
  fflush(stdout);
  switch (what) {
  case IS_DA:
    gmp_fprintf(stderr, "%s is a da: slower,\n"
                "      da_mul(x, (da){DA_R(%Zd, %d)})\n"
                "    rounds ties to even and raises the inexact flag for"
                " inexact products only.\n%s", name, m, j, more);
    break;
  case IS_UINT64:
    gmp_fprintf(stderr, "%s is an integer times a power of ten: slower,\n"
                "      da_mul_uint64(x, UINT64_C(%Zd), %d)\n"
                "    is correctly rounded.\n%s", name, m, j, more);
    break;
  case HAS_TIES: case IS_QUOTIENT:
    gmp_fprintf(stderr, "%s %s: slower,\n"
                "      da_muldiv(x, (da){DA_R(%Zd, %d)}, "
                "(da){DA_R(%Zd, 0)})\n"
                "    is correctly rounded.\n", name,
                what == HAS_TIES ? "has products that are ties, which may "
                                   "not go to even"
                                 : "may have misrounded products",
                m, j, n);
    break;
  case IS_NEAREST:
    fprintf(stderr, "%s: all normal products are correctly rounded. The "
            "inexact flag\n    is raised for exact ones too.\n", name);
    break;
  case IS_OTHER:
    if (few_digits)
      fprintf(stderr, "%s has few digits.\n%s", name, more);
    break;
  }
}

/* The call for K and the advice; 0 if K has none. */
static int print(const char *name) {
  prepared p;
  mpz_t m, n;
  mpq_t k, k1, err;
  mpz_inits(m, n, NULL);
  mpq_inits(k, k1, err, NULL);
  int read = constant(k, name), e = read ? prepare(&p, k1, k) : 0;
  int ok = read && p.w;
  if (!read)
    fprintf(stderr, "%s: not a positive number, or a quotient of two\n",
            name);
  else if (!ok)
    fprintf(stderr, "%s: within 1e-16 of a power of ten, below it\n",
            name);
  else {
    error(err, &p, k1);
    double r = mpq_get_d(err);
    printf("/* K = %s\n   The constant applied is ", name);
    if (mpq_sgn(err) == 0) printf("exactly K");
    else
      printf("%.2g %s K in relative terms", r < 0 ? -r : r,
             r < 0 ? "below" : "above");
    printf(". */\nda_mul_q64_prepared(x, %d * 256 + %u, 0x%016" PRIx64
           ",\n                    0x%016" PRIx64 ")\n",
           e, p.w, p.c, p.ts);
    int j;
    kind what = classify(m, n, &j, k, k1, err);
    advise(name, what, m, n, j, read == 2);
  }
  mpz_clears(m, n, NULL);
  mpq_clears(k, k1, err, NULL);
  return ok;
}

/* ---- the checks ----

   da_mul_q64_prepared with the arguments computed, against the
   rounding of the exact product by the constant applied, and against
   da_muldiv for a K announced as IS_NEAREST; the constant applied,
   against K; the tie found for a K that HAS_TIES. */

static void fail(const char *name, const char *why, uint64_t sd) {
  failure(name, why);
  printf("  significand %" PRIu64 "\n", sd);
  stop();
}

/* The product of sd at biased exponent BIAS by c w 2^-(64+s) */
static da product(const prepared *p, uint64_t sd) {
  int e = BIAS - 1;
  mpz_t v, t;
  mpz_inits(v, t, NULL);
  mpz_set_ui(v, sd);
  mpz_mul_ui(v, v, p->c);
  mpz_mul_ui(v, v, 10 * p->w);
  mpz_set_ui(t, HI + 4);
  mpz_mul_2exp(t, t, 64 + p->s);
  if (mpz_cmp(v, t) >= 0) {
    mpz_divexact_ui(v, v, 10);
    e = BIAS;
  }
  mpz_set_ui(t, 1);
  mpz_mul_2exp(t, t, 63 + p->s);
  mpz_add(v, v, t); /* ties away from zero */
  mpz_fdiv_q_2exp(v, v, 64 + p->s);
  uint64_t q = mpz_get_ui(v);
  mpz_clears(v, t, NULL);
  return enc(q < HI ? q : HI, e);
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

/* Returns the kind of K. */
static kind check(const char *name) {
  prepared p;
  int j;
  mpz_t m, n;
  mpq_t k, k1, err;
  mpz_inits(m, n, NULL);
  mpq_inits(k, k1, err, NULL);
  if (!constant(k, name)) fail(name, "not read", 0);
  int e = prepare(&p, k1, k);
  if (!p.w) fail(name, "no arguments", 0);
  error(err, &p, k1);
  double r = mpq_get_d(err);
  if (r < 0) r = -r;
  if (r > worst) worst = r;
  if (r > 0x1p-64) fail(name, "constant applied too far", 0);
  kind what = classify(m, n, &j, k, k1, err);
  da num = {0}, den = {0};
  if (what >= HAS_TIES && what <= IS_QUOTIENT) {
    const da one = {DA_R(1, 0)};
    num = da_mul_uint64(one, mpz_get_ui(m), j);
    den = da_mul_uint64(one, mpz_get_ui(n), 0);
  }
  uint64_t t = what == HAS_TIES ? tie(k1) : 0;
  if (what == HAS_TIES) {
    if (t < LO || t > HI || !is_tie(k1, t)) fail(name, "not a tie", t);
    if ((da_muldiv(enc(t, BIAS), num, den).r & 1) != 0)
      fail(name, "da_muldiv not to even", t);
  }
  const uint64_t sds[] = {LO, LO + 1, HI - 1, HI, p.below - 1, p.below,
                          p.below + 1, p.below + 2, t};
  int fixed = sizeof sds / sizeof *sds;
  for (int i = 0; i < fixed + 100; i++) {
    uint64_t sd = i < fixed ? sds[i] : sd_rand();
    if (sd < LO || sd > HI) continue;
    da x = enc(sd, BIAS);
    checks++;
    if (da_mul_q64_prepared(x, (int)p.w, p.c, p.ts).r
        != product(&p, sd).r)
      fail(name, "not the product by the constant applied", sd);
    if (what == IS_NEAREST) {
      if (is_tie(k1, sd)) fail(name, "tie not announced", sd);
      if (da_mul_q64_prepared(x, e * 256 + (int)p.w, p.c, p.ts).r
          != da_muldiv(x, num, den).r)
        fail(name, "not da_muldiv", sd);
    }
  }
  mpz_clears(m, n, NULL);
  mpq_clears(k, k1, err, NULL);
  return what;
}

/* n digits, the first not 0; returns their end */
static char *digits_rand(char *p, int n) {
  for (int i = 0; i < n; i++) p[i] = (char)('0' + below(i ? 10 : 9) + !i);
  p[n] = 0;
  return p + n;
}

static int test(int argc, char **argv) {
  static const struct { const char *name; kind what; } known[] = {
    {"1", IS_DA}, {"2", IS_DA}, {"1.5", IS_DA}, {".1", IS_DA},
    {"1/8", IS_DA}, {"1609.344/3600", IS_DA}, {"3.14159", IS_DA},
    {"9.999999999999999", IS_DA}, {"1.0000000000000001", IS_DA},
    {"40031996687737742", IS_DA}, {"40031996687737743", IS_UINT64},
    {"18446744073709551615e-9", IS_UINT64}, {"1e-142", IS_UINT64},
    {"1E+128", IS_UINT64}, {"18446744073709551617", IS_OTHER},
    {"0.49999999999999999999999", IS_OTHER},
    {"1/3", IS_NEAREST}, {"2/3", IS_NEAREST}, {"5/9", IS_NEAREST},
    {"10/7", IS_NEAREST}, {"1/70", IS_NEAREST},
    {"5/6", HAS_TIES}, {"5/3", HAS_TIES}, {"7/3", HAS_TIES},
    /* an odd denominator, and S for only tie */
    {"61/65", HAS_TIES}, {"61/75", HAS_TIES}, {"6.1/85", HAS_TIES},
    /* so close to 1/10 that S is next to HI: ties below S only */
    {"1000000000000001/9999999999999996", HAS_TIES},
    {"1/1234567", IS_QUOTIENT},
    /* a denominator above HI, 7 5^25, that a power of ten reduces */
    {"33554432/7e25", IS_QUOTIENT},
    {"3.14159265358979323846264338327950288/180", IS_OTHER}};
  static const char ln_10[] = "2.302585092994045684017991454684364";
  static const char *const bad[] = {
    "", "0", "-1", "x", ".", "1e", "1/", "/2", "1/0", "1/2/3", "1.2.3",
    "2 "};
  long n = setup(argc, argv, 1000);
  printf("prepare_constant: seed %" PRIu64 "\n", seed);
  for (size_t i = 0; i < sizeof known / sizeof *known; i++)
    if (check(known[i].name) != known[i].what)
      fail(known[i].name, "not of the kind expected", 0);
  /* the closest constant for ln 10, that of da_ln_of_log10: above it,
     as truncating c wouldn't give */
  prepared p;
  mpq_t k, k1;
  mpq_inits(k, k1, NULL);
  if (check(ln_10) != IS_OTHER || constant(k, ln_10) != 1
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
    check(s);
    q = digits_rand(s, between(1, 20));
    *q = '/';
    digits_rand(q + 1, between(1, 20));
    check(s);
    int a = between(1, 999);
    sprintf(s, "%d/%d", a, between(1, 999));
    check(s);
  }
  printf("%ld products as expected, constants within %.2g\n", checks,
         worst);
  return 0;
}

int main(int argc, char **argv) {
  if (argc > 1 && strcmp(argv[1], "test") == 0)
    return test(argc - 1, argv + 1);
  if (argc < 2) {
    fputs("usage: prepare_constant K ... | test [seed [count]]\n",
          stderr);
    return 2;
  }
  for (int i = 1; i < argc; i++)
    if (!print(argv[i])) return 1;
  return 0;
}
