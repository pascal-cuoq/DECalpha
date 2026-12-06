/* The seed of da_root, in dec-alpha.c: the tables da_rsqrt and
   da_rsqrt_drop.

   Prints on stdout the two C arrays to paste into dec-alpha.c, then
   the same as the .short and .byte lines of x86-64.S, and on stderr
   the largest relative error of the seed, ε0, and ε1 and ε2, the
   errors after one and two steps of da_root.

   For μ from 1 to 4 and i from 16 to 63, entry i - 16 holds a line
   L(φ) = V 2^-16 - D 2^-13 φ that stays below 1/√μ on the interval
   [a, b] = [i/16, (i+1)/16], μ being a + φ/16. For each D from 1 to
   255, V is the largest integer that keeps L below 1/√μ, and the D
   kept is the one with the least error 1 - L √μ, both found in MPFR
   at 256 bits. That L is below 1/√μ is then proved in exact
   rationals, independently of the search. */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <gmp.h>
#include <mpfr.h>

#define PRECISION 256
#define N 48 // the intervals, i from 16 to 63

static unsigned V[N], D[N];

/* 1/√x + c (x - a), the line plus 1/√x, rounded down: L stays below
   1/√x on [a, b] as long as V 2^-16 is below this, c being 16 D
   2^-13 and x - a = φ/16. */
static void g(mpfr_ptr r, mpfr_srcptr x, mpfr_srcptr a, mpfr_srcptr c)
{
  mpfr_t t;
  mpfr_init(t);
  mpfr_rec_sqrt(r, x, MPFR_RNDD);
  mpfr_sub(t, x, a, MPFR_RNDD); // exact: a and x are near
  mpfr_mul(t, t, c, MPFR_RNDD);
  mpfr_add(r, r, t, MPFR_RNDD);
  mpfr_clear(t);
}

/* 1 - L √x for L = l, rounded up. */
static void err(mpfr_ptr r, mpfr_srcptr l, mpfr_srcptr x)
{
  mpfr_sqrt(r, x, MPFR_RNDD);
  mpfr_mul(r, r, l, MPFR_RNDD);
  mpfr_ui_sub(r, 1, r, MPFR_RNDU);
}

/* The entry of interval i, in V[i - 16] and D[i - 16]; returns its
   error in e. */
static void entry(int i, mpfr_ptr e)
{
  mpfr_t a, b, c, x, m, v, l, ea, eb;
  mpfr_inits(a, b, c, x, m, v, l, ea, eb, (mpfr_ptr)0);
  mpfr_set_ui_2exp(a, i, -4, MPFR_RNDN);
  mpfr_set_ui_2exp(b, i + 1, -4, MPFR_RNDN);
  mpfr_set_inf(e, 1);
  for (unsigned d = 1; d < 256; d++) {
    mpfr_set_ui_2exp(c, d, -9, MPFR_RNDN);
    // g is convex: its minimum is at an end, or at
    // x* = (1 / 2c)^(2/3) when x* is inside
    g(m, a, a, c);
    g(v, b, a, c);
    mpfr_min(m, m, v, MPFR_RNDN);
    mpfr_ui_div(x, 1, c, MPFR_RNDN);
    mpfr_div_2ui(x, x, 1, MPFR_RNDN);
    mpfr_cbrt(x, x, MPFR_RNDN);
    mpfr_sqr(x, x, MPFR_RNDN);
    if (mpfr_greater_p(x, a) && mpfr_less_p(x, b)) {
      g(v, x, a, c);
      mpfr_min(m, m, v, MPFR_RNDN);
    }
    mpfr_mul_2ui(m, m, 16, MPFR_RNDN);
    mpfr_floor(m, m);
    if (mpfr_cmp_ui(m, 65536) >= 0)
      continue;
    // L √x is concave: 1 - L √x is largest at an end
    mpfr_div_2ui(l, m, 16, MPFR_RNDN);
    err(ea, l, a);
    mpfr_set_ui_2exp(v, d, -13, MPFR_RNDN);
    mpfr_sub(l, l, v, MPFR_RNDN);
    err(eb, l, b);
    mpfr_max(ea, ea, eb, MPFR_RNDU);
    if (mpfr_less_p(ea, e)) {
      mpfr_set(e, ea, MPFR_RNDU);
      V[i - 16] = mpfr_get_ui(m, MPFR_RNDN);
      D[i - 16] = d;
    }
  }
  mpfr_clears(a, b, c, x, m, v, l, ea, eb, (mpfr_ptr)0);
}

/* L(x)² x - 1, in f, for the line of entry k, L(x) = V 2^-16 - D
   2^-9 (x - a) */
static void excess(mpq_t f, int k, const mpq_t x)
{
  mpq_t l, t;
  mpq_inits(l, t, (mpq_ptr)0);
  mpq_set_ui(t, k + 16, 16);
  mpq_canonicalize(t);
  mpq_sub(t, x, t);
  mpq_set_ui(l, D[k], 512);
  mpq_canonicalize(l);
  mpq_mul(t, t, l);
  mpq_set_ui(l, V[k], 65536);
  mpq_canonicalize(l);
  mpq_sub(l, l, t);
  assert(mpq_sgn(l) > 0);
  mpq_mul(f, l, l);
  mpq_mul(f, f, x);
  mpq_set_ui(t, 1, 1);
  mpq_sub(f, f, t);
  mpq_clears(l, t, (mpq_ptr)0);
}

/* L(x)² x <= 1 on [a, b], a cubic in x, at a, b and at the root of
   its derivative between L = 0, x = a + V 2^-16 / c, which is above
   b, L(b) being positive: x = (V 2^-16 + c a) / 3c, c = D 2^-9. */
static void prove(int k)
{
  mpq_t a, b, x, f, c;
  mpq_inits(a, b, x, f, c, (mpq_ptr)0);
  mpq_set_ui(a, k + 16, 16);
  mpq_canonicalize(a);
  mpq_set_ui(b, k + 17, 16);
  mpq_canonicalize(b);
  excess(f, k, a);
  assert(mpq_sgn(f) <= 0);
  excess(f, k, b);
  assert(mpq_sgn(f) <= 0);
  mpq_set_ui(c, D[k], 512);
  mpq_canonicalize(c);
  mpq_mul(x, c, a);
  mpq_set_ui(f, V[k], 65536);
  mpq_canonicalize(f);
  mpq_add(x, x, f);
  mpq_div(x, x, c);
  mpq_set_ui(f, 1, 3);
  mpq_mul(x, x, f);
  if (mpq_cmp(x, a) > 0 && mpq_cmp(x, b) < 0) {
    excess(f, k, x);
    assert(mpq_sgn(f) <= 0);
  }
  mpq_clears(a, b, x, f, c, (mpq_ptr)0);
}

/* The lines of an array, per values each: indented and ended by a
   comma in C, after the directive in asm. */
static void lines(const unsigned *t, int per, const char *directive)
{
  for (int k = 0; k < N; k++) {
    if (k % per != 0)
      printf(", %u", t[k]);
    else if (directive)
      printf("        %-7s %u", directive, t[k]);
    else
      printf("  %u", t[k]);
    if (k % per == per - 1 || k == N - 1)
      puts(directive ? "" : ",");
  }
}

int main(void)
{
  mpfr_set_default_prec(PRECISION);
  mpfr_t e, worst, t;
  mpfr_inits(e, worst, t, (mpfr_ptr)0);
  mpfr_set_zero(worst, 1);
  int at = 0;
  for (int i = 16; i < 64; i++) {
    entry(i, e);
    assert(D[i - 16] > 0);
    prove(i - 16);
    if (mpfr_greater_p(e, worst)) {
      mpfr_set(worst, e, MPFR_RNDU);
      at = i;
    }
  }
  puts("static const uint16_t da_rsqrt[48] = {");
  lines(V, 8, NULL);
  puts("};");
  puts("static const uint8_t da_rsqrt_drop[48] = {");
  lines(D, 12, NULL);
  puts("};");
  puts("");
  lines(D, 12, ".byte");
  lines(V, 8, ".short");

  unsigned vmin = 65535, vmax = 0, dmin = 255, dmax = 0;
  for (int k = 0; k < N; k++) {
    vmin = V[k] < vmin ? V[k] : vmin;
    vmax = V[k] > vmax ? V[k] : vmax;
    dmin = D[k] < dmin ? D[k] : dmin;
    dmax = D[k] > dmax ? D[k] : dmax;
  }
  fprintf(stderr, "V from %u to %u, D from %u to %u\n",
          vmin, vmax, dmin, dmax);
  mpfr_log2(t, worst, MPFR_RNDU);
  mpfr_fprintf(stderr, "largest error of the lines 2^%.4RUf at i = %d\n",
               t, at);
  // the extra d of da_root, y being above 1/2
  mpfr_set_ui_2exp(t, 1, -54, MPFR_RNDN);
  mpfr_add(e, worst, t, MPFR_RNDU);
  for (int k = 0; k < 3; k++) {
    mpfr_log2(t, e, MPFR_RNDU);
    mpfr_fprintf(stderr, "e%d = 2^%.*RUf\n", k, k ? 2 : 3, t);
    // 1 - e becomes 1 - 3e²/2 + e³/2
    mpfr_sqr(t, e, MPFR_RNDU);
    mpfr_mul_ui(t, t, 3, MPFR_RNDU);
    mpfr_div_2ui(t, t, 1, MPFR_RNDU);
    mpfr_pow_ui(e, e, 3, MPFR_RNDD);
    mpfr_div_2ui(e, e, 1, MPFR_RNDD);
    mpfr_sub(e, t, e, MPFR_RNDU);
  }
  mpfr_clears(e, worst, t, (mpfr_ptr)0);
  return 0;
}
