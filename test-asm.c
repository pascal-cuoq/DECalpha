/* Random tests of x86-64.S, with the C it replaces as the oracle. The
   C stays in the build of the library with the inexact flag, which
   the Makefile compiles again into ref-*.o with every global name
   prefixed by ref_, so that both versions link into this program, and
   the C calls only the C. Every result of the assembly, and of the C
   functions that call it, must be that of the C, bit for bit, NaN
   payloads and signs of zero included. The flag, which the C raises
   in ref_da_inexact and the assembly never touches, is not compared:
   test-random-inexact checks it, and checks the C against GMP. With
   no arithmetic of its own, a check costs a few hundred cycles, and
   the count defaults to 200000 per section. The first failure stops
   the test.

   Usage: ./test-asm [seed] [count]
          (defaults: the time in seconds since 1970, and 200000) */

#include <limits.h>
#include "test-random.h"
#include "internal.h" /* ulll and the functions of rounding */

/* ---- the C, renamed ---- */

da ref_da_neg(da x);
da ref_da_abs(da x);
da ref_da_copysign(da x, da y);
da ref_da_add(da x, da y);
da ref_da_sub(da x, da y);
da ref_da_mul(da x, da y);
da ref_da_div(da x, da y);
da ref_da_sqrt(da x);
da ref_da_fma(da x, da y, da z);
da ref_da_muldiv(da x, da y, da z);
da ref_da_remainder(da x, da y);
da ref_da_min(da x, da y);
da ref_da_max(da x, da y);
int ref_da_compare(da x, da y);
int ref_da_total_order(da x, da y);
da ref_da_succ(da x);
da ref_da_pred(da x);
da ref_da_mul_int64(da x, int64_t y, int e);
da ref_da_mul_uint64(da x, uint64_t y, int e);
da ref_da_mul_prepared(da x, int ew, uint64_t c, uint64_t ts);
da ref_da_twice(da x);
da ref_da_half(da x);
da ref_da_up_40ths(da x, int w);
da ref_da_down_360ths(da x, int w);
da ref_da_scaleup(da x, int k);
da ref_da_scaledown(da x, int k);
da ref_da_quantize(da x, int e, int mode);
int64_t ref_int64_of_da(da x, int e, int mode);
int ref_da_ilogb(da x);
da_int64_and_exp ref_int64_and_exp_of_da(da x);
da ref_da_of_uint64(uint64_t i);
da ref_da_of_int64(int64_t i);
da ref_da_of_uint64_and_exp(uint64_t m, int e);
da ref_da_of_int64_and_exp(int64_t m, int e);
da ref_da_of_uint64_and_biased_exp(uint64_t i, int exp, uint64_t sign);
da ref_da_round_wide(ulll m, int exp, uint64_t sign);
uint64_t ref_da_root(ulll x);
da ref_strtoda(const char *nptr, char **endptr);
int ref_da_to_string(char buf[DA_STRING_SIZE], da x);
da ref_da_ln_of_log10(da x);
da ref_da_degrees_of_radians(da x);
da ref_da_radians_of_degrees(da x);
da ref_da_sind(da x);
da ref_da_cosd(da x);
da ref_da_tand(da x);
da_pair ref_da_sincosd(da x);
da ref_da_asind(da x);
da ref_da_acosd(da x);
da ref_da_atan2d(da y, da x);
da ref_da_asin(da x);
da ref_da_acos(da x);
da ref_da_atan(da x);
da ref_da_atan2(da y, da x);
da ref_da_exp10(da x);
da ref_da_exp(da x);
da ref_da_exp10m1(da x);
da ref_da_expm1(da x);
da ref_da_log(da x);
da ref_da_log1p(da x);
da ref_da_log10(da x);
da ref_da_log10p1(da x);
da ref_da_compound(da x, int32_t n);
da ref_da_cbrt(da x);
da ref_da_rootn(da x, int32_t n);
da ref_da_rootnm1(da x, int32_t n);
da ref_da_powr(da x, da y);
void ref_da_acc_half(da_acc *r);
void ref_da_acc_times5(da_acc *r);

/* ---- reporting ---- */

/* The start of the report of a failure of op: the banner and the n da
   operands in a. The caller shows the other operands and the results,
   and stops. */
static void operands(const char *op, const da *a, int n) {
  static const char *const name[] = {"x", "y", "z"};
  failure(op, "differs from the C");
  for (int i = 0; i < n; i++) show(name[i], a[i]);
}

static void results(da got, da want) {
  show("got", got);
  show("want", want);
  stop();
}

/* got, the result of the assembly for op on the n operands in a, must
   be want, that of the C */
static void check(const char *op, const da *a, int n, da got,
                  da want) {
  checks++;
  if (likely(got.r == want.r)) return;
  operands(op, a, n);
  results(got, want);
}

/* ---- random inputs ---- */

/* nearest to m * 10^(e-142), from the C */
static da mk(uint64_t m, int e) {
  return ref_da_of_uint64_and_exp(m, e - BIAS);
}

/* a magnitude (no sign bit), finite, infinite or NaN */
static uint64_t mag_rand(void) {
  int c = (int)below(8), e = exp_rand(); /* cases 3, 4, 5 */
  switch (c) {
  case 0: return rnd() >> 1; /* anything, NaNs included */
  case 1: return below(INF + 1); /* uniform in representation */
  case 2: return below(LO); /* zero or subnormal */
  case 3: return enc(sd_edge(), e).r;
  case 4: return enc(sd_shaped(), e).r;
  case 5: return mk(1 + below(999), e).r; /* 1 to 3 digits */
  case 6: {
    static const uint64_t s[] = {0, 1, 2, LO - 1, LO, INF - 1, INF, NAN_R};
    return coin() ? s[below(8)] : INF + 1 + below(1000);
  }
  default: return normal_rand(between(110, 160)).r; /* 1e-16..1e34 */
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

/* from 1e-10 to 1e4 or so, where the functions of direct_deg.c and
   log.c compute rather than return a limit */
static da moderate(void) {
  return either_sign(normal_rand(between(BIAS - 26, BIAS - 12)));
}

/* the argument of a unary function: anything, moderate, or for sqrt
   the product of r and r or its successor, the latter being next to
   the square of a midpoint, or the neighbours of such a product */
static da arg_rand(void) {
  switch (below(4)) {
  case 0: case 1: return da_rand();
  case 2: return moderate();
  default: {
    int e = between(70, 190);
    da r = enc(coin() ? sd_edge() : sd_rand(), e);
    da x = ref_da_mul(r, coin() ? r : ref_da_succ(r));
    for (int k = between(-2, 2); k; k -= k > 0 ? 1 : -1)
      x = k > 0 ? ref_da_succ(x) : ref_da_pred(x);
    return x;
  }
  }
}

/* x and y in the relations that lead the operations to their
   scalings, ties, cancellations, underflows and overflows, in either
   order */
static void pair_rand(da *x, da *y) {
  int e1, e2;
  switch (below(11)) {
  case 0: *x = da_rand(); *y = da_rand(); return;
  case 1: /* close exponents: alignment, cancellation, remainder */
    exps(&e1, &e2, -1, -20, 20);
    break;
  case 2: /* exponent gaps around the cutoff of addition */
    exps(&e1, &e2, -1, 14, 19);
    break;
  case 3: /* products near underflow or overflow */
    if (coin()) exps(&e1, &e2, 1, 100, 145);
    else exps(&e1, &e2, 1, 372, 384);
    break;
  case 4: /* quotients near underflow or overflow */
    if (coin()) exps(&e1, &e2, -1, -144, -125);
    else exps(&e1, &e2, -1, 125, 129);
    break;
  case 5: /* equal, opposite or neighbours */
    *x = finite_rand();
    *y = either_sign((da){mag(x->r) + below(3) - (mag(x->r) > 0)});
    return;
  case 6: /* (2t+1) * 5 = 10t + 5, a midpoint, or y of a few digits */
    exps(&e1, &e2, 1, BIAS - 1, BIAS + 253);
    *x = either_sign(
      enc(coin() ? sd_edge()
                 : 2 * (LO + below(UINT64_C(20000000000000000) - LO)) + 1,
          e1));
    *y = either_sign(mk(coin() ? 5 : between(1, 99), e2));
    return;
  case 7: { /* half a unit of x, and the ties of remainder */
    int k = between(0, 54), e = between(0, 254 - 17 - k);
    if (coin()) {
      *x = either_sign(mk((rnd() >> 11) | 1, e + k));
      *y = either_sign(mk(UINT64_C(2) << k, e));
    }
    else {
      *x = either_sign(normal_rand(e + 4));
      e += 3 - (int)below(4);
      *y = either_sign(mk(coin() ? 5 : between(1, 9), e));
    }
    return;
  }
  case 8: /* a subnormal operand or two */
    *x = either_sign((da){below(LO)});
    *y = coin() ? either_sign((da){below(LO)}) : finite_rand();
    return;
  case 9: /* both moderate, for atan2 and powr */
    *x = moderate();
    *y = moderate();
    return;
  default: *x = special_rand(); *y = da_rand(); return;
  }
  *x = either_sign(enc(coin() ? sd_edge() : sd_shaped(), e1));
  *y = either_sign(enc(coin() ? sd_edge() : sd_rand(), e2));
}

/* pair_rand in either order */
static void pair_any(da *x, da *y) {
  if (coin()) pair_rand(x, y);
  else pair_rand(y, x);
}

/* a biased exponent of a result near underflow or overflow */
static int edge_exp(void) {
  return coin() ? between(-20, 4) : between(250, 258);
}

/* an exponent argument, small, near the result's edges as the base
   exponent b of the operand gives them, or anywhere in the range */
static int e_rand(int b) {
  switch (below(4)) {
  case 0: return between(-40, 40);
  case 1: return edge_exp() - b;
  case 2: return e_any();
  default: return coin() ? E_MAX : -E_MAX;
  }
}

/* ---- the tests ---- */

typedef da unary_fn(da);
static const struct {
  const char *name;
  unary_fn *f, *ref;
} unary[] = {
  {"neg", da_neg, ref_da_neg},
  {"abs", da_abs, ref_da_abs},
  {"sqrt", da_sqrt, ref_da_sqrt},
  {"succ", da_succ, ref_da_succ},
  {"pred", da_pred, ref_da_pred},
  {"ln_of_log10", da_ln_of_log10, ref_da_ln_of_log10},
  {"degrees", da_degrees_of_radians, ref_da_degrees_of_radians},
  {"radians", da_radians_of_degrees, ref_da_radians_of_degrees},
  {"twice", da_twice, ref_da_twice},
  {"half", da_half, ref_da_half},
  {"sin", da_sind, ref_da_sind},
  {"cos", da_cosd, ref_da_cosd},
  {"tan", da_tand, ref_da_tand},
  {"asin", da_asind, ref_da_asind},
  {"acos", da_acosd, ref_da_acosd},
  {"asin_rad", da_asin, ref_da_asin},
  {"acos_rad", da_acos, ref_da_acos},
  {"atan_rad", da_atan, ref_da_atan},
  {"exp10", da_exp10, ref_da_exp10},
  {"exp", da_exp, ref_da_exp},
  {"exp10m1", da_exp10m1, ref_da_exp10m1},
  {"expm1", da_expm1, ref_da_expm1},
  {"log", da_log, ref_da_log},
  {"log1p", da_log1p, ref_da_log1p},
  {"log10", da_log10, ref_da_log10},
  {"log10p1", da_log10p1, ref_da_log10p1},
  {"cbrt", da_cbrt, ref_da_cbrt},
};

typedef da binary_fn(da, da);
static const struct {
  const char *name;
  binary_fn *f, *ref;
} binary[] = {
  {"add", da_add, ref_da_add},
  {"sub", da_sub, ref_da_sub},
  {"mul", da_mul, ref_da_mul},
  {"div", da_div, ref_da_div},
  {"remainder", da_remainder, ref_da_remainder},
  {"min", da_min, ref_da_min},
  {"max", da_max, ref_da_max},
  {"copysign", da_copysign, ref_da_copysign},
  {"atan2", da_atan2d, ref_da_atan2d},
  {"atan2_rad", da_atan2, ref_da_atan2},
  {"powr", da_powr, ref_da_powr},
};

static void test_unary(long n) {
  for (size_t k = 0; k < sizeof unary / sizeof *unary; k++)
    for (long i = 0; i < n; i++) {
      da x = arg_rand();
      check(unary[k].name, &x, 1, unary[k].f(x), unary[k].ref(x));
    }
}

static void test_binary(long n) {
  for (size_t k = 0; k < sizeof binary / sizeof *binary; k++)
    for (long i = 0; i < n; i++) {
      da a[2];
      pair_any(&a[0], &a[1]);
      check(binary[k].name, a, 2, binary[k].f(a[0], a[1]),
            binary[k].ref(a[0], a[1]));
    }
}

static void test_sincos(long n) {
  for (long i = 0; i < n; i++) {
    da x = arg_rand();
    da_pair got = da_sincosd(x), want = ref_da_sincosd(x);
    check("sincos.sin", &x, 1, got.sin, want.sin);
    check("sincos.cos", &x, 1, got.cos, want.cos);
  }
}

static void test_compare(long n) {
  for (long i = 0; i < n; i++) {
    da a[2];
    pair_any(&a[0], &a[1]);
    int c = da_compare(a[0], a[1]), rc = ref_da_compare(a[0], a[1]);
    int t = da_total_order(a[0], a[1]);
    int rt = ref_da_total_order(a[0], a[1]);
    checks += 2;
    if (likely(c == rc && t == rt)) continue;
    operands(c != rc ? "compare" : "total_order", a, 2);
    printf("  got %d, want %d\n", c != rc ? c : t, c != rc ? rc : rt);
    stop();
  }
}

static void test_fma(long n) {
  for (long i = 0; i < n; i++) {
    da a[3];
    pair_any(&a[0], &a[1]);
    switch (below(5)) {
    case 0: a[2] = da_rand(); break;
    case 1: /* the rounding error of the product */
      a[2] = ref_da_neg(ref_da_mul(a[0], a[1]));
      if (coin()) a[2] = coin() ? ref_da_succ(a[2]) : ref_da_pred(a[2]);
      break;
    case 2: { /* at the exponent of the product or near it */
      int e = expo(a[0]) + expo(a[1]) - BIAS + between(-20, 20);
      a[2] = either_sign(enc(coin() ? sd_edge() : sd_rand(),
                             e < 0 ? 0 : e > 254 ? 254 : e));
      break;
    }
    case 3: a[2] = (da){coin() ? 0 : SIGN}; break;
    default:
      a[2] = coin() ? special_rand() : either_sign((da){below(LO)});
      break;
    }
    if (below(4) == 0) {
      da t = a[0];
      a[0] = a[2];
      a[2] = t;
    }
    check("fma", a, 3, da_fma(a[0], a[1], a[2]),
          ref_da_fma(a[0], a[1], a[2]));
  }
}

/* x × y / z: the pairs of the binary operations for two of the
   three, in either order, and for the third an exponent that brings
   the result into range or near its ends, a subnormal, or anything */
static void test_muldiv(long n) {
  for (long i = 0; i < n; i++) {
    da a[3];
    pair_any(&a[0], &a[1]);
    int k = (int)below(3);
    switch (below(4)) {
    case 0: a[2] = da_rand(); break;
    case 1: a[2] = either_sign((da){1 + below(LO - 1)}); break;
    default: {
      /* r, the exponent wanted of the result: as z, the third has
         that of x × y less r, and as x or y, r less that of the
         other, plus that of the one that becomes z */
      int r = coin() ? between(0, 254) : edge_exp();
      int e = k == 2 ? expo(a[0]) + expo(a[1]) - r
                     : r - expo(a[1 - k]) + expo(a[k]);
      a[2] = either_sign(enc(coin() ? sd_edge() : sd_rand(),
                             e < 0 ? 0 : e > 254 ? 254 : e));
      break;
    }
    }
    /* the third becomes x, y or z, and z the one it replaces */
    da t = a[k];
    a[k] = a[2];
    a[2] = t;
    check("muldiv", a, 3, da_muldiv(a[0], a[1], a[2]),
          ref_da_muldiv(a[0], a[1], a[2]));
  }
}

static void test_mul_int64(long n) {
  for (long i = 0; i < n; i++) {
    da x = coin() ? da_rand() : finite_rand();
    int64_t y;
    switch (below(4)) {
    case 0: y = y_rand(); break;
    case 1: y = between(-1000, 1000); break;
    case 2: /* a power of ten times a few digits */
      y = between(-99, 99);
      y *= (int64_t)da_powers[below(17)];
      break;
    default: {
      static const int64_t ys[] = {0, 1, -1, INT64_MIN, INT64_MAX};
      y = ys[below(5)];
      break;
    }
    }
    int e = e_rand(expo(x) + digits(y));
    da got = da_mul_int64(x, y, e), want = ref_da_mul_int64(x, y, e);
    checks++;
    if (likely(got.r == want.r)) continue;
    operands("mul_int64", &x, 1);
    printf("  y %" PRId64 ", e %d\n", y, e);
    results(got, want);
  }
}

/* the same for an unsigned y: any width up to 64 bits, 20 digits
   past 10^19, and the ends of the range */
static void test_mul_uint64(long n) {
  for (long i = 0; i < n; i++) {
    da x = coin() ? da_rand() : finite_rand();
    uint64_t y;
    switch (below(4)) {
    case 0: y = rnd_shr((int)below(64)); break;
    case 1: y = below(1000); break;
    case 2: /* a power of ten times a few digits */
      y = below(19);
      y *= da_powers[below(20)];
      break;
    default: {
      static const uint64_t ys[] = {0, 1, SIGN - 1, SIGN, SIGN + 1,
                                    UINT64_MAX};
      y = ys[below(6)];
      break;
    }
    }
    int e = e_rand(expo(x) + udigits(y));
    da got = da_mul_uint64(x, y, e), want = ref_da_mul_uint64(x, y, e);
    checks++;
    if (likely(got.r == want.r)) continue;
    operands("mul_uint64", &x, 1);
    printf("  y %" PRIu64 ", e %d\n", y, e);
    results(got, want);
  }
}

static void test_mul_prepared(long n) {
  prepared p = prepared_rand();
  for (long i = 0; i < n; i++) {
    /* a constant costs more to make than to test */
    if (i % 16 == 0) p = prepared_rand();
    da x = below(4) == 0 ? da_rand() : prepared_operand(p, exp_rand());
    int e = coin() ? e_rand(expo(x)) % (1 << 23) : edge_exp() - expo(x);
    int ew = e * 256 + (int)p.w;
    da got = da_mul_prepared(x, ew, p.c, p.ts),
       want = ref_da_mul_prepared(x, ew, p.c, p.ts);
    checks++;
    if (likely(got.r == want.r)) continue;
    operands("mul_prepared", &x, 1);
    printf("  ew %d, c 0x%016" PRIx64 ", ts 0x%016" PRIx64 "\n", ew,
           p.c, p.ts);
    results(got, want);
  }
}

static const int modes[] = {
  DA_TIES_TO_EVEN, DA_TIES_TO_AWAY, DA_TOWARD_ZERO,
  DA_TOWARD_POSITIVE, DA_TOWARD_NEGATIVE, DA_AWAY_FROM_ZERO,
};

/* the arguments of da_quantize and int64_of_da */
static da quantize_args(int *e, int *mode) {
  da x = coin() ? da_rand() : finite_rand();
  *mode = modes[below(6)];
  switch (below(4)) {
  case 0: *e = between(-160, 140); break;
  case 1: { /* a tie: the dropped digits of x are 5 followed by zeros */
    int d = between(1, 16), ex = exp_rand();
    uint64_t p = da_powers[d], sd = sd_rand() / p * p + p / 2;
    x = either_sign(enc(sd < LO ? sd + p : sd, ex));
    *e = ex - BIAS + d;
    break;
  }
  case 2: /* around the unit of x, up to the edges of int64_t */
    *e = expo(x) - BIAS + between(-4, 20);
    break;
  default: *e = e_rand(0); break;
  }
  return x;
}

static void test_quantize(long n) {
  for (long i = 0; i < n; i++) {
    int e, mode;
    da x = quantize_args(&e, &mode);
    da got = da_quantize(x, e, mode);
    da want = ref_da_quantize(x, e, mode);
    int64_t g = int64_of_da(x, e, mode);
    int64_t w = ref_int64_of_da(x, e, mode);
    checks += 2;
    if (likely(got.r == want.r && g == w)) continue;
    operands(got.r != want.r ? "quantize" : "int64_of_da", &x, 1);
    printf("  e %d, mode %d\n", e, mode);
    if (got.r != want.r) results(got, want);
    printf("  got %" PRId64 ", want %" PRId64 "\n", g, w);
    stop();
  }
}

/* ilogb and int64_and_exp_of_da */
static void test_decompose(long n) {
  for (long i = 0; i < n; i++) {
    da x = da_rand();
    int l = da_ilogb(x), rl = ref_da_ilogb(x);
    da_int64_and_exp p = int64_and_exp_of_da(x);
    da_int64_and_exp rp = ref_int64_and_exp_of_da(x);
    checks += 2;
    if (likely(l == rl && p.m == rp.m && p.e == rp.e)) continue;
    operands(l != rl ? "ilogb" : "int64_and_exp_of_da", &x, 1);
    printf("  got %d, %" PRId64 " %d\n  want %d, %" PRId64 " %d\n",
           l, p.m, p.e, rl, rp.m, rp.e);
    stop();
  }
}

/* an integer of any width, often next to a power of ten */
static uint64_t u_rand(void) {
  if (coin()) return rnd_shr((int)below(64));
  uint64_t p = da_powers[below(20)];
  return p + below(5) - 2;
}

/* 128 random bits */
static ulll rnd128(void) {
  ulll h = rnd();
  return h << 64 | rnd();
}

static void test_of_integer(long n) {
  for (long i = 0; i < n; i++) {
    uint64_t u = u_rand();
    int64_t s = coin() ? (int64_t)u : -(int64_t)u;
    int e = coin() ? between(-180, 150) : e_rand(digits(s) + 125);
    da got[4] = {
      da_of_uint64(u), da_of_int64(s),
      da_of_uint64_and_exp(u, e), da_of_int64_and_exp(s, e)};
    da want[4] = {
      ref_da_of_uint64(u), ref_da_of_int64(s),
      ref_da_of_uint64_and_exp(u, e), ref_da_of_int64_and_exp(s, e)};
    for (int k = 0; k < 4; k++) {
      static const char *const name[] = {
        "of_uint64", "of_int64", "of_uint64_and_exp",
        "of_int64_and_exp"};
      checks++;
      if (likely(got[k].r == want[k].r)) continue;
      failure(name[k], "differs from the C");
      printf("  m %" PRIu64 " or %" PRId64 ", e %d\n", u, s, e);
      results(got[k], want[k]);
    }
  }
}

/* the two functions of rounding of internal.h, whose arguments the
   public ones do not all reach */
static void test_rounding(long n) {
  for (long i = 0; i < n; i++) {
    uint64_t sign = coin() ? SIGN : 0, u = u_rand();
    int exp = exp_rand();
    da got = da_of_uint64_and_biased_exp(u, exp, sign);
    da want = ref_da_of_uint64_and_biased_exp(u, exp, sign);
    checks++;
    if (unlikely(got.r != want.r)) {
      failure("of_uint64_and_biased_exp", "differs from the C");
      printf("  i %" PRIu64 ", exp %d, sign %d\n", u, exp, !!sign);
      results(got, want);
    }
    ulll m;
    int j;
    switch (below(5)) {
    case 0: m = rnd128(); m >>= below(128); break;
    case 1: m = sd_rand(); m *= da_powers[below(20)]; break;
    case 2: /* next to the edge of a decade, up to decade 22, whose
               top, above 2^128, gives way to that of decade 21 */
      m = sd_edge();
      j = (int)below(23);
      if (j == 22 && m > ~(ulll)0 / ((ulll)da_powers[19] * 1000))
        j = 21;
      m *= j < 20 ? da_powers[j] : (ulll)da_powers[19] * da_powers[j - 19];
      m += below(3);
      m -= below(2);
      break;
    case 3: m = ~(ulll)0 - below(5); break;
    default: m = below(4); break;
    }
    exp = coin() ? between(-40, 290) : e_rand(0) + BIAS;
    got = da_round_wide(m, exp, sign);
    want = ref_da_round_wide(m, exp, sign);
    checks++;
    if (likely(got.r == want.r)) continue;
    failure("round_wide", "differs from the C");
    printf("  m 0x%016" PRIx64 "%016" PRIx64 ", exp %d, sign %d\n",
           (uint64_t)(m >> 64), (uint64_t)m, exp, !!sign);
    results(got, want);
  }
}

/* da_root, which da_sqrt checks only after rounding, on x anywhere
   in its range, at its ends, at the ends of the intervals of the
   seed, and next to the squares of integers and of midpoints */
static void test_root(long n) {
  const ulll lo = (ulll)1 << 126, hi = (ulll)UINT64_MAX * UINT64_MAX;
  for (long i = 0; i < n; i++) {
    ulll x;
    uint64_t r = rnd() | SIGN;
    int d = between(-2, 2);
    switch (below(4)) {
    case 0: x = lo + rnd128() % (hi - lo + 1); break;
    case 1: x = ((ulll)between(16, 64) << 122) + d; break;
    case 2: x = (ulll)r * r + (coin() ? r : 0) + d; break;
    default: x = coin() ? lo + below(3) : hi - below(3); break;
    }
    if (x < lo) x = lo;
    if (x > hi) x = hi;
    uint64_t got = da_root(x), want = ref_da_root(x);
    checks++;
    if (likely(got == want)) continue;
    failure("root", "differs from the C");
    printf("  x 0x%016" PRIx64 "%016" PRIx64 "\n", (uint64_t)(x >> 64),
           (uint64_t)x);
    printf("  got 0x%016" PRIx64 ", want 0x%016" PRIx64 "\n", got, want);
    stop();
  }
}

static void test_parts(long n) {
  for (long i = 0; i < n; i++) {
    parts p = parts_rand(da_rand(), finite_rand());
    da got = p.up ? da_up_40ths(p.x, p.w) : da_down_360ths(p.x, p.w);
    da want = p.up ? ref_da_up_40ths(p.x, p.w)
                   : ref_da_down_360ths(p.x, p.w);
    checks++;
    if (likely(got.r == want.r)) continue;
    operands(p.up ? "up_40ths" : "down_360ths", &p.x, 1);
    printf("  w %d\n", p.w);
    results(got, want);
  }
}

/* da_scaleup and da_scaledown: k small, near the edges of overflow,
   underflow and the subnormals as expo(x) gives them, or anywhere in
   its range */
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
    da got = up ? da_scaleup(x, k) : da_scaledown(x, k);
    da want = up ? ref_da_scaleup(x, k) : ref_da_scaledown(x, k);
    checks++;
    if (likely(got.r == want.r)) continue;
    operands(up ? "scaleup" : "scaledown", &x, 1);
    printf("  k %d\n", k);
    results(got, want);
  }
}

/* da_acc_half and da_acc_times5 on any accumulator, an infinity or
   a NaN included, then on their own results three times: the three
   words, m as written or as left */
static void test_acc_scale(long n) {
  for (long i = 0; i < n; i++) {
    da_acc a, got, want;
    acc_rand(&a);
    for (int k = 0; k < 4; k++) {
      int half = coin();
      got = want = a;
      if (half) {
        da_acc_half(&got);
        ref_da_acc_half(&want);
      }
      else {
        da_acc_times5(&got);
        ref_da_acc_times5(&want);
      }
      checks++;
      if (unlikely(memcmp(&got, &want, sizeof got))) {
        const da_acc *v[] = {&a, &got, &want};
        static const char *const name[] = {"from", "got ", "want"};
        failure(half ? "acc half" : "acc times5", "differs from the C");
        for (int j = 0; j < 3; j++)
          printf("  %s m 0x%016" PRIx64 "%016" PRIx64 ", ex 0x%016"
                 PRIx64 "\n", name[j], v[j]->m[1], v[j]->m[0],
                 v[j]->ex);
        stop();
      }
      a = got;
    }
  }
}

/* characters at the edges of the classes strtoda tells apart: the
   spaces, between \b and \x0e, the digits, the letters, either case,
   and the characters of the syntax */
static const char edge[] = "\b\t\n\v\f\r\x0e\x1f /09:@AZ[_`az{()+-.eEnN";

/* a numeral of random_numeral, a string from a list of the special and
   the malformed, or a NaN with a payload of edge characters, after
   spaces or the characters next to them, and often with a character
   replaced, appended or cut */
static void numeral_rand(char *buf) {
  static const char *const odd[] = {
    "", " ", "+", "-", ".", "-.", "e5", ".e1", "-.e1", "1e", "1e+",
    "1.e-", ".5", "5.", "0x10", "inf", "-Infinity", "INFINITE", "infx",
    "nan", "-NaN", "NaN(1)", "nanx", "i", "in", "infin", "+-1",
    "1e99999999999999999999", "1e-99999999999999999999",
    "1e100000000000000000", "1e-100000000000000000",
  };
  char *p = buf;
  for (int k = coin() ? 0 : between(1, 3); k; k--) {
    *p = edge[below(9)];
    p++;
  }
  switch (below(4)) {
  case 0: strcpy(p, odd[below(sizeof odd / sizeof *odd)]); break;
  case 1:
    p += sprintf(p, "%snan(", coin() ? "-" : "");
    for (int k = between(0, 4); k; k--) {
      *p = edge[below(sizeof edge - 1)];
      p++;
    }
    strcpy(p, coin() ? ")" : "");
    break;
  default: random_numeral(p); break;
  }
  if (coin()) {
    size_t len = strlen(buf), k = below(len + 1);
    if (k == len) buf[k + 1] = 0;
    buf[k] = coin() ? edge[below(sizeof edge - 1)] : (char)between(1, 127);
  }
}

static void test_strtoda(long n) {
  char buf[160];
  for (long i = 0; i < n; i++) {
    numeral_rand(buf);
    char *end, *rend;
    da got = strtoda(buf, &end), want = ref_strtoda(buf, &rend);
    checks++;
    if (likely(got.r == want.r && end == rend)) continue;
    failure("strtoda", "differs from the C");
    printf("  numeral \"%s\", consumed %d, want %d\n", buf,
           (int)(end - buf), (int)(rend - buf));
    results(got, want);
  }
}

static void test_to_string(long n) {
  for (long i = 0; i < n; i++) {
    da x = da_rand();
    char s[DA_STRING_SIZE], t[DA_STRING_SIZE];
    memset(s, 'a', sizeof s);
    memset(t, 'b', sizeof t);
    int len = da_to_string(s, x), want = ref_da_to_string(t, x);
    checks++;
    if (likely(len == want && len >= 0 && len < DA_STRING_SIZE
               && !memcmp(s, t, len + 1)))
      continue;
    operands("to_string", &x, 1);
    printf("  got %d \"%.*s\", want %d \"%.*s\"\n", len,
           DA_STRING_SIZE, s, want, DA_STRING_SIZE, t);
    stop();
  }
}

/* da_compound, da_rootn and da_rootnm1, on the same x and n */
static void test_compound(long n) {
  static const struct {
    const char *name;
    da (*f)(da, int32_t), (*ref)(da, int32_t);
  } fs[] = {{"compound", da_compound, ref_da_compound},
            {"rootn", da_rootn, ref_da_rootn},
            {"rootnm1", da_rootnm1, ref_da_rootnm1}};
  for (long i = 0; i < n; i++) {
    da x = coin() ? da_rand()
         : either_sign(normal_rand(between(BIAS - 40, BIAS - 14)));
    int32_t k = coin() ? between(-1000, 1000) : (int32_t)rnd();
    for (unsigned j = 0; j < sizeof fs / sizeof *fs; j++) {
      da got = fs[j].f(x, k), want = fs[j].ref(x, k);
      checks++;
      if (likely(got.r == want.r)) continue;
      operands(fs[j].name, &x, 1);
      printf("  n %" PRId32 "\n", k);
      results(got, want);
    }
  }
}

/* ---- main ---- */

static void section(const char *name, void (*f)(long), long n) {
  long c = checks;
  f(n);
  printf("%-16s %9ld checks\n", name, checks - c);
}

int main(int argc, char **argv) {
  long n = setup(argc, argv, 200000);
  printf("seed %" PRIu64 "\n", seed);
  section("unary", test_unary, n);
  section("binary", test_binary, n);
  section("sincos", test_sincos, n);
  section("compare", test_compare, n);
  section("fma", test_fma, n);
  section("muldiv", test_muldiv, n);
  section("mul_int64", test_mul_int64, n);
  section("mul_uint64", test_mul_uint64, n);
  section("mul_prepared", test_mul_prepared, n);
  section("40ths/360ths", test_parts, n);
  section("scale", test_scale, n);
  section("quantize", test_quantize, n);
  section("decompose", test_decompose, n);
  section("of_integer", test_of_integer, n);
  section("rounding", test_rounding, n);
  section("root", test_root, n);
  section("acc scale", test_acc_scale, n);
  section("strtoda", test_strtoda, n);
  section("to_string", test_to_string, n);
  section("compound", test_compound, n);
  printf("asm: %ld checks, all passed\n", checks);
  return 0;
}
