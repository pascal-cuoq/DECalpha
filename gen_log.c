/* The fixed-point constants and the tables of da_log.c.

   Prints on stdout the C source to paste over the generated block of
   da_log.c, and a report on stderr. Qn denotes an integer standing for
   its quotient by 2^n. The polynomial of the logarithms is Sollya's,
   which must be on the path. */
#define _POSIX_C_SOURCE 200809L // popen
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include "gen_approx.h"

#define LO UINT64_C(4003199668773775)
#define HI UINT64_C(40031996687737742)
#define ZONES 14 // quarters of octaves from DECADE_LO to DECADE_HI
#define ZONE_E16 5 // the zone of 10^16
#define NEG_POWERS_LEN 27 // 10^-17-j for j from 0 to 25, then 0
#define LOG10E_LEN 18 // log10(e) 10^-16-t for t from 0 to 16, then 0

static mpfr_t LN10;
static mpfr_t C[NEG_POWERS_LEN]; // the table being printed

/* The first len of C, as Qn integers. */
static void table(const char *name, int len, int n, int sign)
{
  mpz_t i;
  mpz_init(i);
  printf("static const %s %s[%d] = {\n",
         sign ? "int64_t" : "uint64_t", name, len);
  for (int k = 0; k < len; k++) {
    q(i, C[k], n);
    gmp_printf("  %s(%Zd),\n", sign ? "INT64_C" : "UINT64_C", i);
  }
  puts("};");
  puts("");
  mpz_clear(i);
}

/* The first len of C, as Qn integers of two words, rounded as rnd
   says. */
static void table2(const char *name, int len, int n, mpfr_rnd_t rnd)
{
  mpz_t i, lo;
  mpz_inits(i, lo, (mpz_ptr)0);
  mpfr_t s;
  mpfr_init(s);
  printf("static const uint64_t %s[%d][2] = {\n", name, len);
  for (int k = 0; k < len; k++) {
    mpfr_mul_2ui(s, C[k], n, MPFR_RNDN);
    mpfr_get_z(i, s, rnd);
    assert(mpz_sizeinbase(i, 2) <= 128);
    mpz_fdiv_r_2exp(lo, i, 64);
    mpz_fdiv_q_2exp(i, i, 64);
    gmp_printf("  {UINT64_C(%Zd), UINT64_C(%Zd)},\n", i, lo);
  }
  puts("};");
  mpfr_clear(s);
  mpz_clears(i, lo, (mpz_ptr)0);
}

/* v as a Q128 integer of two words, rounded to nearest; v is below 1
   but not below 2^-64. */
static void wide(const char *name, mpfr_srcptr v)
{
  mpz_t i, lo;
  mpz_inits(i, lo, (mpz_ptr)0);
  mpfr_t s;
  mpfr_init(s);
  mpfr_mul_2ui(s, v, 128, MPFR_RNDN);
  mpfr_get_z(i, s, MPFR_RNDN);
  assert(mpz_sizeinbase(i, 2) <= 128);
  mpz_fdiv_r_2exp(lo, i, 64);
  mpz_fdiv_q_2exp(i, i, 64);
  gmp_printf("#define %s \\\n  ((ulll)UINT64_C(%Zd) << 64 \\\n"
             "   | UINT64_C(%Zd))\n", name, i, lo);
  mpfr_clear(s);
  mpz_clears(i, lo, (mpz_ptr)0);
}

/* The least Q64 at or above v, whose fraction is not 0, for a
   threshold of y: its integer part n and its fraction, as a ulll. */
static void threshold(const char *name, mpfr_srcptr v)
{
  mpfr_t s;
  mpz_t i;
  mpfr_init(s);
  mpz_init(i);
  long n = mpfr_get_si(v, MPFR_RNDD);
  mpfr_sub_si(s, v, n, MPFR_RNDN);
  mpfr_mul_2ui(s, s, 64, MPFR_RNDN);
  mpfr_get_z(i, s, MPFR_RNDU);
  assert(mpz_sgn(i) > 0 && mpz_sizeinbase(i, 2) <= 64);
  gmp_printf("#define %s ((ulll)%ld << 64 | UINT64_C(%Zd))\n", name, n,
             i);
  mpfr_clear(s);
  mpz_clear(i);
}

/* The representation of the least da above v, in 40.03 to 400.3. */
static uint64_t rep(mpfr_srcptr v)
{
  mpfr_t t;
  mpfr_init(t);
  mpfr_mul_ui(t, v, 100000000000000, MPFR_RNDN);
  uint64_t i = mpfr_get_ui(t, MPFR_RNDZ);
  mpfr_clear(t);
  return LO + (i + 1 - LO | UINT64_C(128) << 55);
}

/* (10^d - 1) / (10 d) for u = d + 1/32. */
static void expm1_over(mpfr_ptr y, mpfr_srcptr u)
{
  mpfr_t d;
  mpfr_init(d);
  mpfr_set_ui_2exp(d, 1, -5, MPFR_RNDN);
  mpfr_sub(d, u, d, MPFR_RNDN);
  if (mpfr_zero_p(d))
    mpfr_div_ui(y, LN10, 10, MPFR_RNDN);
  else {
    mpfr_exp10(y, d, MPFR_RNDN);
    mpfr_sub_ui(y, y, 1, MPFR_RNDN);
    mpfr_div(y, y, d, MPFR_RNDN);
    mpfr_div_ui(y, y, 10, MPFR_RNDN);
  }
  mpfr_clear(d);
}

/* The inverse of expm1_over: the weight of its relative error. */
static void expm1_inverse(mpfr_ptr y, mpfr_srcptr u)
{
  expm1_over(y, u);
  mpfr_ui_div(y, 1, y, MPFR_RNDN);
}

/* (e^x - 1) / (10 x) for u = x / 2 + 1/32. */
static void expm1_e_over(mpfr_ptr y, mpfr_srcptr u)
{
  mpfr_t x;
  mpfr_init(x);
  mpfr_set_ui_2exp(x, 1, -5, MPFR_RNDN);
  mpfr_sub(x, u, x, MPFR_RNDN);
  mpfr_mul_2ui(x, x, 1, MPFR_RNDN);
  if (mpfr_zero_p(x))
    mpfr_set_ui(y, 1, MPFR_RNDN);
  else {
    mpfr_expm1(y, x, MPFR_RNDN);
    mpfr_div(y, y, x, MPFR_RNDN);
  }
  mpfr_div_ui(y, y, 10, MPFR_RNDN);
  mpfr_clear(x);
}

/* The inverse of expm1_e_over: the weight of its relative error. */
static void expm1_e_inverse(mpfr_ptr y, mpfr_srcptr u)
{
  expm1_e_over(y, u);
  mpfr_ui_div(y, 1, y, MPFR_RNDN);
}

/* 2 / ln 10 atanh(z) / z as a polynomial of degree 6 in z^2, for z
   from 0 to n / d, by Sollya's fpminimax for the relative error, its
   terms of degree 1 to 6 in Q65 and its constant term in Q128: in C,
   highest degree first, exactly. ratio in da_log.c evaluates it below
   its value by t(z) at most, the truncations of u = z^2, of the
   argument of its tail and of the steps of that tail, and of the
   product, t being reckoned with the series of the tail: the target
   is the function plus t / 2, so that the polynomial as evaluated is
   centred on the function. The signed error relative to the target
   of the polynomial so rounded is from *lo to *hi, which supnorm
   proves on the closed interval: it is that of z times the
   polynomial to z times the target, which vanishes at 0, a removable
   discontinuity that supnorm handles, and is centred on the extrema
   dirtyfindzeros finds, so that one bound of its magnitude gives
   both of its ends. The polynomial as evaluated is within *b of the
   function, relatively, t being largest at n / d and the function
   2 / ln 10 at least. */
static void fpminimax(uint64_t n, uint64_t d, double *lo, double *hi,
                      double *b)
{
  static const char script[] =
    "sollya <<'EOF'\n"
    "verbosity = 0!;\n"
    "prec = %d!;\n"
    "z = %" PRIu64 " / %" PRIu64 ";\n"
    "f = 2 / log(10) * atanh(x);\n"
    "w = x^2;\n"
    "q = 2 / log(10) * (1/3 + w/5 + w^2/7 + w^3/9 + w^4/11 + w^5/13);\n"
    "dq = 2 / log(10) * (1/5 + 2*w/7 + 3*w^2/9 + 4*w^3/11 + 5*w^4/13);\n"
    "t = (2 * x * 2^-68 + 2^-72) * q + 2^-128\n"
    "    + w * ((8 * x * 2^-66 + 2^-64) * dq\n"
    "           + 2^-65 * (1 + w + w^2 + w^3 + w^4));\n"
    "g = f + x * t / 2;\n"
    "p = fpminimax(g / x, [|0, 2, 4, 6, 8, 10, 12|],\n"
    "              [|128, 65, 65, 65, 65, 65, 65|], [0; z], fixed,\n"
    "              relative);\n"
    "for k from 6 to 1 by -1 do print(coeff(p, 2 * k) * 2^65);\n"
    "print(coeff(p, 0) * 2^128);\n"
    "e = x * p / g - 1;\n"
    "lo = evaluate(e, z); hi = lo;\n"
    "for s in dirtyfindzeros(diff(e), [0; z]) do {\n"
    "  lo = min(lo, evaluate(e, s)); hi = max(hi, evaluate(e, s));\n"
    "};\n"
    "c = (lo + hi) / 2;\n"
    "m = sup(supnorm(x * p, (1 + c) * g, [0; z], relative, 2^-20))\n"
    "    * (1 + c);\n"
    "lo = round(c - m, 53, RD); hi = round(c + m, 53, RU);\n"
    "r = round(evaluate(t, z) * log(10) / 2, 53, RU);\n"
    "print(lo); print(hi);\n"
    "print(round(max(-lo, hi) * (1 + r / 2) + r / 2, 53, RU));\n"
    "quit;\n"
    "EOF\n";
  char cmd[sizeof script + 64], s[100];
  snprintf(cmd, sizeof cmd, script, PRECISION, n, d);
  FILE *f = popen(cmd, "r");
  assert(f);
  for (int k = 0; k < 7; k++) {
    int r = fscanf(f, "%99s", s);
    assert(r == 1);
    r = mpfr_set_str(C[k], s, 10, MPFR_RNDN);
    assert(r == 0);
    mpfr_div_2ui(C[k], C[k], k < 6 ? 65 : 128, MPFR_RNDN);
  }
  int r = fscanf(f, "%lf %lf %lf", lo, hi, b);
  assert(r == 3);
  r = pclose(f);
  assert(r == 0);
}

/* The center of zone i: the middle of a quarter of an octave, but
   for the zone of 10^16. */
static uint64_t center(int i)
{
  int w = 52 + (i + 3) / 4, top = 4 + (i + 3) % 4;
  return i == ZONE_E16 ? UINT64_C(10000000000000000)
    : (uint64_t)(2 * top + 1) << w - 4;
}

int main(void)
{
  mpfr_t v, z, top;
  mpz_t i;
  approx_init();
  mpfr_inits(LN10, v, z, top, (mpfr_ptr)0);
  mpz_init(i);
  for (int k = 0; k < NEG_POWERS_LEN; k++)
    mpfr_init(C[k]);
  mpfr_log_ui(LN10, 10, MPFR_RNDN);

  puts("/* Generated by gen_log.c: do not edit. */");
  puts("// the least x such that 10^x rounds to infinity, and the");
  puts("// least such that 10^-x rounds to zero");
  mpfr_set_ui(v, HI + 4, MPFR_RNDN);
  mpfr_log10(v, v, MPFR_RNDN);
  mpfr_add_ui(v, v, 112, MPFR_RNDN);
  printf("#define OVER UINT64_C(%" PRIu64 ")\n", rep(v));
  mpfr_set_ui(v, 2, MPFR_RNDN);
  mpfr_log10(v, v, MPFR_RNDN);
  mpfr_add_ui(v, v, 142, MPFR_RNDN);
  printf("#define UNDER UINT64_C(%" PRIu64 ")\n", rep(v));
  puts("// in Q64, the least y such that 10^y rounds to infinity, and");
  puts("// the least such that 10^-y rounds to zero");
  mpfr_set_ui(v, HI + 4, MPFR_RNDN);
  mpfr_log10(v, v, MPFR_RNDN);
  mpfr_add_ui(v, v, 112, MPFR_RNDN);
  threshold("Y_OVER", v);
  mpfr_set_ui(v, 2, MPFR_RNDN);
  mpfr_log10(v, v, MPFR_RNDN);
  mpfr_add_ui(v, v, 142, MPFR_RNDN);
  threshold("Y_UNDER", v);
  puts("// the least x such that e^x rounds to infinity, and the");
  puts("// least such that e^-x rounds to zero");
  mpfr_set_ui(v, HI + 4, MPFR_RNDN);
  mpfr_log(v, v, MPFR_RNDN);
  mpfr_mul_ui(z, LN10, 112, MPFR_RNDN);
  mpfr_add(v, v, z, MPFR_RNDN);
  printf("#define OVER_E UINT64_C(%" PRIu64 ")\n", rep(v));
  mpfr_const_log2(v, MPFR_RNDN);
  mpfr_mul_ui(z, LN10, 142, MPFR_RNDN);
  mpfr_add(v, v, z, MPFR_RNDN);
  printf("#define UNDER_E UINT64_C(%" PRIu64 ")\n", rep(v));
  puts("");

  puts("// 10^(i/16 - 1), Q127");
  for (int k = 0; k < 16; k++) {
    mpfr_set_si(C[k], k - 16, MPFR_RNDN);
    mpfr_div_2ui(C[k], C[k], 4, MPFR_RNDN);
    mpfr_exp10(C[k], C[k], MPFR_RNDN);
  }
  table2("P", 16, 127, MPFR_RNDN);
  puts("");

  // for d from -1/32 to 1/32, in u = d + 1/32: the error relative
  // to the value, which is that of 10^x - 1 next to 0
  mpfr_set_ui_2exp(top, 1, -4, MPFR_RNDN);
  double err = remez(C, expm1_over, expm1_inverse, top, 9);
  for (int k = 0; k < 9; k++)
    assert(mpfr_sgn(C[k]) > 0);
  puts("// (10^d - 1) / (10 d) in u = d + 1/32, d from -1/32 to 1/32,");
  puts("// its terms of degree 1 to 8 in Q65 and its constant term in");
  puts("// Q128");
  table("EXPM1", 8, 65, 0);
  wide("EXPM1_0", C[8]);
  puts("");
  fprintf(stderr, "(10^d - 1) / d: relative error %.2e\n", err);

  // for x from -1/16 to 1/16, in u = x / 2 + 1/32, below 1/16 as
  // above: the error relative to the value, which is that of
  // e^x - 1 next to 0
  err = remez(C, expm1_e_over, expm1_e_inverse, top, 9);
  for (int k = 0; k < 9; k++)
    assert(mpfr_sgn(C[k]) > 0);
  puts("// (e^x - 1) / (10 x) in u = x / 2 + 1/32, x from -1/16 to");
  puts("// 1/16, its terms of degree 1 to 8 in Q65 and its constant");
  puts("// term in Q128");
  table("EXPM1_E", 8, 65, 0);
  wide("EXPM1_E0", C[8]);
  puts("");
  fprintf(stderr, "(e^x - 1) / x: relative error %.2e\n", err);

  // the largest z = |sd - c| / (sd + c), reached in the zone of
  // 10^16, as n / d
  uint64_t n = 0, d = 1;
  mpfr_set_zero(z, 1);
  for (int k = 0; k < ZONES; k++)
    for (int e = 4; e <= 5; e++) {
      uint64_t s = (uint64_t)((3 + k) % 4 + e) << 49 + (3 + k) / 4;
      uint64_t c = center(k);
      mpfr_set_si(v, (int64_t)s - (int64_t)c, MPFR_RNDN);
      mpfr_div_ui(v, v, s + c, MPFR_RNDN);
      if (mpfr_cmpabs(v, z) > 0) {
        mpfr_abs(z, v, MPFR_RNDN);
        n = s < c ? c - s : s - c, d = s + c;
      }
    }
  assert(mpfr_cmp_ui_2exp(z, 1, -4) < 0);
  double lo, hi, b;
  fpminimax(n, d, &lo, &hi, &b);
  for (int k = 0; k < 7; k++)
    assert(mpfr_sgn(C[k]) > 0);
  printf("// 2 / ln 10 atanh(z) / z in z^2, z up to %.4f, to degree 6, "
         "its\n", mpfr_get_d(z, MPFR_RNDN));
  puts("// terms of degree 1 to 6 in Q65 and its constant term in Q128");
  table("ATANH_WIDE", 6, 65, 0);
  wide("ATANH0", C[6]);
  puts("");
  fprintf(stderr, "atanh(z) / z, degree 6: relative error %.2e to "
          "%.2e, %.2e as evaluated\n", lo, hi, b);

  printf("#define ZONE_E16 %d // the zone of 10^16\n", ZONE_E16);
  puts("// log10 of the centers of the zones, Q63");
  for (int k = 0; k < ZONES; k++) {
    mpfr_set_ui(C[k], center(k), MPFR_RNDN);
    mpfr_div_ui(C[k], C[k], 10000000000000000, MPFR_RNDN);
    mpfr_log10(C[k], C[k], MPFR_RNDN);
  }
  table("T", ZONES, 63, 1);
  // the rest of T to Q119, below a unit of Q56
  puts("// the rest of T in Q119: T 2^119 - T[i] 2^56");
  printf("static const int64_t TL[%d] = {\n", ZONES);
  for (int k = 0; k < ZONES; k++) {
    q(i, C[k], 63);
    mpfr_mul_2ui(v, C[k], 119, MPFR_RNDN);
    mpz_mul_2exp(i, i, 56);
    mpfr_sub_z(v, v, i, MPFR_RNDN);
    mpfr_get_z(i, v, MPFR_RNDN);
    assert(mpz_fits_slong_p(i));
    gmp_printf("  INT64_C(%Zd),\n", i);
  }
  puts("};");
  puts("");

  // rounded up, so that the product of 10^-17 by m 10^17 truncated
  // to Q119 is exactly m for any m below 2^64
  puts("// 10^-17-j for j from 0 to 25, Q183, rounded up, then 0");
  for (int k = 0; k < NEG_POWERS_LEN - 1; k++) {
    mpfr_set_si(C[k], -17 - k, MPFR_RNDN);
    mpfr_exp10(C[k], C[k], MPFR_RNDN);
  }
  mpfr_set_zero(C[NEG_POWERS_LEN - 1], 1);
  table2("NEG_POWERS", NEG_POWERS_LEN, 183, MPFR_RNDU);
  puts("");

  // in Q182, where the first fits in 128 bits, and rounded to
  // nearest, e^x being exact only for x = 0
  puts("// log10(e) 10^-16-t for t from 0 to 16, Q182, then 0");
  for (int k = 0; k < LOG10E_LEN - 1; k++) {
    mpfr_set_si(v, -16 - k, MPFR_RNDN);
    mpfr_exp10(v, v, MPFR_RNDN);
    mpfr_div(C[k], v, LN10, MPFR_RNDN);
  }
  mpfr_set_zero(C[LOG10E_LEN - 1], 1);
  table2("LOG10E_POWERS", LOG10E_LEN, 182, MPFR_RNDN);
  return 0;
}
