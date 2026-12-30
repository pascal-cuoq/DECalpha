/* Fixed tests of dec-alpha.c: documented behaviours and hand-checked
   cases, with expected results written down rather than computed. They
   need neither a seed nor GMP; the random tests are in test-random.c.

   Build: cc -std=c11 test-fixed.c libdec-alpha.a -lm
          or with libdec-alpha-inexact.a: the inexact flag is checked
          when the library was built with it, and checked to stay clear
          otherwise
   Usage: ./test-fixed [print | strings]       (see print_strings) */

#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "dec-alpha.h"
#include "hyperbolic.h"
#include "compatibility.h"

#define SIGN UINT64_C(0x8000000000000000)
#define INF (UINT64_C(0x7f80000000000000) + DA_DECADE_LO)
#define NAN_R (INF + 1)
#define BIAS 142
#define E_MAX (1 << 29) /* the bound of the exponent arguments */

static long checks, failures;

static void show(const char *what, da d) {
  printf("  %4s = 0x%016" PRIx64 " = ", what, d.r);
  da_print(d);
  puts("");
}

static void expect(const char *what, da got, da want) {
  checks++;
  if (got.r == want.r) return;
  failures++;
  printf("FAIL %s\n", what);
  show("got", got);
  show("want", want);
}

static void expect_flag(const char *what, int want) {
  checks++;
  if (da_inexact == want) return;
  failures++;
  printf("FAIL %s: inexact flag %d, want %d\n", what, da_inexact, want);
}

/* ---- the constants of dec-alpha.h against their values ---- */

/* DA_R at both ends of the decade, at every scaling, with both signs: */
static const struct { da d; const char *s; } da_r[] = {
  {{DA_R(31415927, -7)}, "3.1415927"},
  {{DA_R(-25, -1)}, "-2.5"},
  {{DA_R(0, 5)}, "0"},
  {{DA_R(1, 0)}, "1"},
  {{DA_R(9, 0)}, "9"},
  {{DA_R(-1, -126)}, "-1e-126"},
  {{DA_R(4003199668773775, -142)}, "4003199668773775e-142"},
  {{DA_R(4003199668773774, 0)}, "4003199668773774"},
  {{DA_R(40031996687737742, 112)}, "40031996687737742e112"},
  {{DA_R(-40031996687737742, 0)}, "-40031996687737742"},
  {{DA_R(400319966877377, 5)}, "400319966877377e5"},
};

static void test_constants(void) {
  expect("DA_R_MAX", (da){DA_R_MAX},
         strtoda("40031996687737742e112", NULL));
  expect("succ DA_R_MAX", da_succ((da){DA_R_MAX}), strtoda("inf", NULL));
  expect("DA_R_INFINITY", (da){DA_R_INFINITY}, strtoda("inf", NULL));
  expect("DA_R_NAN", (da){DA_R_NAN}, da_sqrt(strtoda("-1", NULL)));
  expect("DA_R_MINUS_ZERO", (da){DA_R_MINUS_ZERO},
         strtoda("-0", NULL));
  expect("DA_R_TRUE_MIN", (da){DA_R_TRUE_MIN}, strtoda("1e-142", NULL));
  expect("DA_R_MIN", (da){DA_R_MIN},
         strtoda("4003199668773775e-142", NULL));
  for (int i = 0; i < (int)(sizeof da_r / sizeof *da_r); i++)
    expect(da_r[i].s, da_r[i].d, strtoda(da_r[i].s, NULL));
  /* da_powers, the integers compared as representations */
  uint64_t p = 1;
  for (int n = 0; n < 20; n++) {
    expect("da_powers", (da){da_powers[n]}, (da){p});
    p *= 10;
  }
}

/* ---- strtoda: syntax, special values, endptr, and rounding of long
   numerals. The expected value is m * 10^(e-142), or the representation m
   itself when e is -1. ---- */

static const struct {
  const char *in; uint64_t m; int e, end;
} numerals[] = {
  {"", 0, -1, 0}, {".", 0, -1, 0}, {"-", 0, -1, 0}, {"e5", 0, -1, 0},
  {"+.e5", 0, -1, 0}, {" \t\n-0", SIGN, -1, 5}, {"1e", 1, BIAS, 1},
  {"1e+", 1, BIAS, 1}, {"1.e-x", 1, BIAS, 2}, {"5.", 5, BIAS, 2},
  {".5", 5, BIAS - 1, 2}, {"inf", INF, -1, 3},
  {"-INFINITY", INF | SIGN, -1, 9}, {"infinit", INF, -1, 3},
  {"nan", NAN_R, -1, 3},
  {"-nan(a_1)x", NAN_R | SIGN, -1, 9}, {"nan(a-", NAN_R, -1, 3},
  {"NaN()", NAN_R, -1, 5}, {"0x10", 0, -1, 1}, {"1_000", 1, BIAS, 1},
  {"1e999999999999", INF, -1, 14}, {"1e-999999999999", 0, -1, 15},
  /* 2^64 as an exponent */
  {"1e18446744073709551616", INF, -1, 22},
  {"1e-18446744073709551616", 0, -1, 23},
  {"-0e5", SIGN, -1, 4}, {"123.45E67", 12345, BIAS + 65, 9},
  /* 10^47 */
  {"100000000000000000000000000000000000000000000000", 1, BIAS + 47, 48},
  /* rounded up on the digit after the 17th */
  {"123456789123456789123456789123456789", UINT64_C(12345678912345679),
   BIAS + 19, 36},
  /* 17 digits, then a tie broken upward by a distant 1 */
  {"12345678912345678500000000000000000000000000001",
   UINT64_C(12345678912345679), BIAS + 30, 47},
  /* 16 digits (a 17th would exceed DECADE_HI) followed by 4999..., rounded
     down */
  {"9876543219876543499999999999999", UINT64_C(9876543219876543),
   BIAS + 15, 31},
  /* 16 digits followed by an exact tie, rounded to the even
     9876543219876544 */
  {"98765432198765435000000000000000000", UINT64_C(9876543219876544),
   BIAS + 19, 35},
  /* between DECADE_HI and the next decade, below the midpoint 4003...746:
     down to DECADE_HI */
  {"40031996687737745999999999999", DA_DECADE_HI, BIAS + 12, 29},
  /* exactly on that midpoint: to DECADE_HI, the even one */
  {"400319966877377460000000", DA_DECADE_HI, BIAS + 7, 24},
  /* just above it: up to DECADE_LO of the next decade */
  {"4003199668773774600000000000000001", DA_DECADE_LO, BIAS + 18, 34},
  /* half the smallest subnormal: to the even 0; above it by a distant
     1: up to it */
  {"5e-143", 0, -1, 6}, {"50000000000000000000001e-165", 1, -1, 28},
  /* a subnormal tie between 1e-142 and 2e-142, to the even one */
  {"15e-143", 2, -1, 7},
};

static void test_numerals(void) {
  for (unsigned i = 0; i < sizeof numerals / sizeof *numerals; i++) {
    char *end;
    da got = strtoda(numerals[i].in, &end);
    da want = numerals[i].e < 0 ? (da){numerals[i].m}
      : da_of_uint64_and_exp(numerals[i].m, numerals[i].e - BIAS);
    expect(numerals[i].in, got, want);
    checks++;
    if (end - numerals[i].in != numerals[i].end) {
      failures++;
      printf("FAIL strtoda endptr on \"%s\": consumed %d\n",
             numerals[i].in, (int)(end - numerals[i].in));
    }
  }
  /* 123456 zeros, which an exponent of as many makes up for */
  enum { ZEROS = 123456 };
  static char zeros[ZEROS + 1], s[ZEROS + 20];
  memset(zeros, '0', ZEROS);
  snprintf(s, sizeof s, "0.%s15e%d", zeros, ZEROS);
  expect("0.0...015e123456", strtoda(s, NULL), strtoda("0.15", NULL));
  snprintf(s, sizeof s, "15%se-%d", zeros, ZEROS);
  expect("150...0e-123456", strtoda(s, NULL), strtoda("15", NULL));
}

/* ---- operations on values written as numerals: signs of zero, special
   values, ties inside a decade and at its ends, the overflow threshold,
   subnormals ---- */

static da val(const char *s) { return strtoda(s, NULL); }

static const struct { const char *op, *x, *y, *z, *want; } cases[] = {
  {"+", "1", "-1", NULL, "0"},
  {"-", "1", "1", NULL, "0"},
  {"-", "-0", "0", NULL, "-0"},
  {"-", "0", "0", NULL, "0"},
  {"-", "-0", "-0", NULL, "0"},
  {"-", "inf", "inf", NULL, "nan"},
  {"-", "1", "-inf", NULL, "inf"},
  {"-", "1", "5e-17", NULL, "1"},
  {"-", "1", "6e-17", NULL, "0.9999999999999999"},
  {"+", "-0", "-0", NULL, "-0"},
  {"+", "-0", "0", NULL, "0"},
  {"+", "0", "-0", NULL, "0"},
  {"+", "inf", "-inf", NULL, "nan"},
  {"+", "inf", "inf", NULL, "inf"},
  {"+", "1", "inf", NULL, "inf"},
  {"+", "-inf", "1", NULL, "-inf"},
  {"+", "40031996687737742e112", "4e112", NULL, "40031996687737742e112"},
  {"+", "40031996687737742e112", "5e112", NULL, "inf"},
  {"+", "40031996687737742", "4", NULL, "40031996687737742"},
  {"+", "40031996687737742", "5", NULL, "40031996687737750"},
  {"+", "40031996687737750", "-4", NULL, "40031996687737742"},
  {"+", "40031996687737750", "-5", NULL, "40031996687737742"},
  {"+", "40031996687737750", "-3", NULL, "40031996687737750"},
  {"+", "1", "5e-17", NULL, "1"},
  {"+", "1.0000000000000001", "5e-17", NULL, "1.0000000000000002"},
  {"+", "1", "-5e-17", NULL, "1"},
  {"+", "1", "-6e-17", NULL, "0.9999999999999999"},
  {"+", "1e-142", "1e-142", NULL, "2e-142"},
  {"+", "1e-142", "-1e-142", NULL, "0"},
  {"+", "4003199668773775e-142", "-1e-142", NULL, "4003199668773774e-142"},
  {"+", "1e16", "1e-1", NULL, "1e16"},
  {"+", "1e16", "0.5", NULL, "1e16"},
  {"+", "1e16", "0.51", NULL, "10000000000000001"},
  {"*", "20015998343868873", "2", NULL, "40031996687737742"},
  {"*", "20015998343868874", "2", NULL, "40031996687737750"},
  {"*", "inf", "0", NULL, "nan"},
  {"*", "-0", "5", NULL, "-0"},
  {"*", "-inf", "-2", NULL, "inf"},
  {"*", "1e-142", "0.4", NULL, "0"},
  {"*", "1e-142", "0.5", NULL, "0"},
  {"*", "1e-142", "0.6", NULL, "1e-142"},
  {"*", "3e-142", "0.5", NULL, "2e-142"},
  {"*", "-3e-142", "0.4", NULL, "-1e-142"},
  {"*", "1e-142", "1e-142", NULL, "0"},
  {"*", "-1e-142", "1e-142", NULL, "-0"},
  {"*", "40031996687737742e112", "1", NULL, "40031996687737742e112"},
  {"*", "40031996687737742e112", "1.0000000000000001", NULL, "inf"},
  {"*", "333333333333333333e-18", "3", NULL, "1"},
  {"/", "20015998343868873", "5", NULL, "4003199668773774.2"},
  {"/", "20015998343868874", "5", NULL, "4003199668773775"},
  {"/", "1", "0", NULL, "inf"},
  {"/", "-1", "0", NULL, "-inf"},
  {"/", "0", "0", NULL, "nan"},
  {"/", "inf", "inf", NULL, "nan"},
  {"/", "1", "-inf", NULL, "-0"},
  {"/", "-0", "-1", NULL, "0"},
  {"/", "inf", "-0", NULL, "-inf"},
  {"/", "1", "3", NULL, "0.33333333333333333"},
  {"/", "2", "3", NULL, "0.6666666666666667"},
  {"/", "1", "1e-142", NULL, "1e142"},
  {"/", "1e-142", "3", NULL, "0"},
  {"/", "2e-142", "3", NULL, "1e-142"},
  {"/", "1", "40031996687737742e112", NULL, "24980018054066e-142"},
  {"/", "1", "4003199668773775e-142", NULL, "24980018054066017e110"},
  {"muldiv", "2", "3", "4", "1.5"},
  {"muldiv", "-2", "3", "4", "-1.5"},
  {"muldiv", "2", "-3", "-4", "1.5"},
  {"muldiv", "-2", "-3", "-4", "-1.5"},
  {"muldiv", "0", "5", "3", "0"},
  {"muldiv", "1", "1", "3", "0.33333333333333333"},
  /* one rounding, where da_mul makes 4.444444444444444 of the
     product first, and da_div 1.111111111111111 and
     2.222222222222222 of that */
  {"muldiv", "4", "1.1111111111111111", "4", "1.1111111111111111"},
  {"muldiv", "4", "1.1111111111111111", "2", "2.2222222222222222"},
  /* x × y beyond the largest da or below the smallest */
  {"muldiv", "1e100", "1e100", "1e100", "1e100"},
  {"muldiv", "1e-100", "1e-100", "1e-100", "1e-100"},
  {"muldiv", "40031996687737742e112", "3", "3", "40031996687737742e112"},
  {"muldiv", "1e-142", "1e-142", "1e-142", "1e-142"},
  {"muldiv", "1", "1e-142", "1e-142", "1"},
  {"muldiv", "40031996687737742e112", "10", "1", "inf"},
  {"muldiv", "1", "1", "1e-142", "inf"},
  {"muldiv", "1e-100", "1e-100", "1e100", "0"},
  /* ties, in a decade, in the gap above it, on either side of that
     midpoint, and among subnormals */
  {"muldiv", "8006399337547551", "3", "6", "4003199668773776"},
  {"muldiv", "8006399337547553", "3", "6", "4003199668773776"},
  {"muldiv", "8006399337547555", "3", "6", "4003199668773778"},
  {"muldiv", "20015998343868873", "6", "3", "40031996687737742"},
  {"muldiv", "13343998895912581", "6", "2", "40031996687737742"},
  {"muldiv", "13343998895912583", "6", "2", "40031996687737750"},
  {"muldiv", "1e-142", "1", "2", "0"},
  {"muldiv", "-1e-142", "1", "2", "-0"},
  {"muldiv", "3e-142", "1", "2", "2e-142"},
  {"muldiv", "1e-142", "3", "2", "2e-142"},
  {"muldiv", "1e-142", "5", "2", "2e-142"},
  /* an infinite x or y or a zero z for an infinity, a zero x or y or
     an infinite z for a zero, NaN with both, whatever x × y alone
     would round to */
  {"muldiv", "1", "1", "0", "inf"},
  {"muldiv", "-1", "1", "0", "-inf"},
  {"muldiv", "1", "-1", "-0", "inf"},
  {"muldiv", "inf", "inf", "1", "inf"},
  {"muldiv", "inf", "-1", "0", "-inf"},
  {"muldiv", "1e-100", "1e-100", "0", "inf"},
  {"muldiv", "0", "1", "inf", "0"},
  {"muldiv", "-0", "1", "5", "-0"},
  {"muldiv", "1", "1", "-inf", "-0"},
  {"muldiv", "0", "0", "inf", "0"},
  {"muldiv", "1e128", "1e128", "inf", "0"},
  {"muldiv", "0", "1", "0", "nan"},
  {"muldiv", "inf", "0", "1", "nan"},
  {"muldiv", "0", "inf", "1", "nan"},
  {"muldiv", "inf", "1", "inf", "nan"},
  {"muldiv", "1", "nan", "0", "nan"},
  {"sqrt", "-0", NULL, NULL, "-0"},
  {"sqrt", "0", NULL, NULL, "0"},
  {"sqrt", "-1", NULL, NULL, "nan"},
  {"sqrt", "inf", NULL, NULL, "inf"},
  {"sqrt", "-inf", NULL, NULL, "nan"},
  {"sqrt", "4", NULL, NULL, "2"},
  {"sqrt", "2", NULL, NULL, "1.4142135623730950"},
  {"sqrt", "4e-142", NULL, NULL, "2e-71"},
  {"sqrt", "2e-142", NULL, NULL, "1.414213562373095e-71"},
  {"sqrt", "1e-142", NULL, NULL, "1e-71"},
  {"sqrt", "16025607588070461e1", NULL, NULL, "4003199668773775e-7"},
  {"sqrt", "40031996687737742e112", NULL, NULL, "20007997572905126e48"},
  {"fma", "1e16", "1e16", "1", "1e32"},
  {"fma", "2", "0.5", "-1", "0"},
  {"fma", "-2", "0.5", "1", "0"},
  {"fma", "-0", "1", "-0", "-0"},
  {"fma", "0", "1", "-0", "0"},
  {"fma", "-0", "1", "0", "0"},
  {"fma", "20015998343868873", "5", "0", "100079991719344360"},
  {"fma", "20015998343868873", "5", "1e-142", "100079991719344370"},
  {"fma", "20015998343868873", "5", "-1e-142", "100079991719344360"},
  {"fma", "1.0000000000000001", "1.0000000000000001", "-1",
   "2.0000000000000001e-16"},
  {"fma", "inf", "0", "1", "nan"},
  {"fma", "inf", "1", "-inf", "nan"},
  {"fma", "1", "1", "nan", "nan"},
  {"fma", "40031996687737742e112", "1", "4e112", "40031996687737742e112"},
  {"fma", "40031996687737742e112", "1", "5e112", "inf"},
  {"fma", "1e-142", "0.5", "0", "0"},
  {"fma", "1e-142", "0.5", "1e-142", "2e-142"},
  /* a zero addend, the product rounded alone, with the product's sign
     even when it rounds to zero */
  {"fma", "40031996687737742", "40031996687737742", "0",
   "1.6025607588070455e33"},
  {"fma", "-40031996687737742", "40031996687737742", "0",
   "-1.6025607588070455e33"},
  {"fma", "-4003199668773775e-142", "4003199668773775e-142", "0", "-0"},
  /* the addend coarser, the product's digits beyond its unit deciding a
     tie, or not */
  {"fma", "1.0000000000000001", "5e-17", "1", "1.0000000000000001"},
  {"fma", "-1.0000000000000001", "5e-17", "1", "0.9999999999999999"},
  /* the product 24 or 25 decades below the scaled addend, divided by
     that power of ten, beyond 64 bits, and 40 decades below, all sticky.
     Subtracted from the start of a decade, it leaves a value in the holes
     below, rounded back up. */
  {"fma", "-1", "1e-25", "1", "1"},
  {"fma", "-1", "1e-25", "4.003199668773775", "4.003199668773775"},
  {"fma", "-1", "1e-40", "4.003199668773775", "4.003199668773775"},
  /* a product beyond the largest value, brought back by the addend */
  {"fma", "40031996687737742e112", "2", "-40031996687737742e112",
   "40031996687737742e112"},
  {"succ", "0", NULL, NULL, "1e-142"},
  {"succ", "-0", NULL, NULL, "1e-142"},
  {"pred", "0", NULL, NULL, "-1e-142"},
  {"pred", "-0", NULL, NULL, "-1e-142"},
  {"succ", "-1e-142", NULL, NULL, "-0"},
  {"pred", "1e-142", NULL, NULL, "0"},
  {"succ", "40031996687737742e112", NULL, NULL, "inf"},
  {"pred", "inf", NULL, NULL, "40031996687737742e112"},
  {"succ", "-inf", NULL, NULL, "-40031996687737742e112"},
  {"pred", "-inf", NULL, NULL, "-inf"},
  {"succ", "inf", NULL, NULL, "inf"},
  {"succ", "1", NULL, NULL, "1.0000000000000001"},
  {"pred", "1", NULL, NULL, "0.9999999999999999"},
  {"pred", "40031996687737750", NULL, NULL, "40031996687737742"},
  {"succ", "40031996687737742", NULL, NULL, "40031996687737750"},
  {"succ", "nan", NULL, NULL, "nan"},
  {"pred", "-nan", NULL, NULL, "-nan"},
  {"neg", "0", NULL, NULL, "-0"},
  {"neg", "nan", NULL, NULL, "-nan"},
  {"abs", "-0", NULL, NULL, "0"}, {"abs", "-1.5", NULL, NULL, "1.5"},
  {"abs", "2", NULL, NULL, "2"}, {"abs", "-inf", NULL, NULL, "inf"},
  {"abs", "-nan", NULL, NULL, "nan"},
  {"copysign", "1", "-0", NULL, "-1"},
  {"copysign", "-1", "0", NULL, "1"},
  {"copysign", "-inf", "1", NULL, "inf"},
  {"copysign", "0", "-inf", NULL, "-0"},
  {"copysign", "nan", "-1", NULL, "-nan"},
  {"copysign", "-2", "nan", NULL, "2"},
  {"copysign", "2", "-nan", NULL, "-2"},
  /* sine and cosine: exact angles, signs of zero results as sinPi and
     cosPi, special values, underflow, and 1e128, a multiple of 40
     degrees like every value of magnitude 4e18 or more: 280 here */
  {"sin", "0", NULL, NULL, "0"}, {"sin", "-0", NULL, NULL, "-0"},
  {"sin", "30", NULL, NULL, "0.5"}, {"sin", "90", NULL, NULL, "1"},
  {"sin", "180", NULL, NULL, "0"}, {"sin", "-180", NULL, NULL, "-0"},
  {"sin", "270", NULL, NULL, "-1"}, {"sin", "-360", NULL, NULL, "-0"},
  {"sin", "inf", NULL, NULL, "nan"}, {"sin", "-nan", NULL, NULL, "-nan"},
  {"cos", "-0", NULL, NULL, "1"}, {"cos", "60", NULL, NULL, "0.5"},
  {"cos", "90", NULL, NULL, "0"}, {"cos", "-90", NULL, NULL, "0"},
  {"cos", "270", NULL, NULL, "0"}, {"cos", "180", NULL, NULL, "-1"},
  {"cos", "-inf", NULL, NULL, "nan"},
  {"sin", "1e-142", NULL, NULL, "0"}, {"sin", "-1e-142", NULL, NULL, "-0"},
  {"sin", "45", NULL, NULL, "0.7071067811865475"},
  {"sin", "10", NULL, NULL, "0.17364817766693035"},
  {"cos", "4.5", NULL, NULL, "0.996917333733128"},
  {"sin", "1e128", NULL, NULL, "-0.9848077530122081"},
  {"cos", "1e128", NULL, NULL, "0.17364817766693035"},
  /* tangent: the signs of zeros and infinities are those of the
     quotient of the sine by the cosine, as tanPi */
  {"tan", "0", NULL, NULL, "0"}, {"tan", "-0", NULL, NULL, "-0"},
  {"tan", "45", NULL, NULL, "1"}, {"tan", "135", NULL, NULL, "-1"},
  {"tan", "-45", NULL, NULL, "-1"}, {"tan", "225", NULL, NULL, "1"},
  {"tan", "180", NULL, NULL, "-0"}, {"tan", "-180", NULL, NULL, "0"},
  {"tan", "360", NULL, NULL, "0"}, {"tan", "-360", NULL, NULL, "-0"},
  {"tan", "90", NULL, NULL, "inf"}, {"tan", "-90", NULL, NULL, "-inf"},
  {"tan", "270", NULL, NULL, "-inf"}, {"tan", "-270", NULL, NULL, "inf"},
  {"tan", "inf", NULL, NULL, "nan"}, {"tan", "nan", NULL, NULL, "nan"},
  {"tan", "1e-142", NULL, NULL, "0"}, {"tan", "-1e-142", NULL, NULL, "-0"},
  {"tan", "60", NULL, NULL, "1.7320508075688773"},
  {"tan", "10", NULL, NULL, "0.17632698070846497"},
  {"tan", "1", NULL, NULL, "0.017455064928217586"},
  {"tan", "89", NULL, NULL, "57.289961630759424"},
  {"tan", "89.99999999999999", NULL, NULL, "5729577951308232"},
  {"tan", "1e128", NULL, NULL, "-5.6712818196177096"},
  /* arctangent: the zeros and limits of atan2Pi, the first NaN
     returned, values in the table, below it, next to 180 and 90, a
     subnormal result and an underflow */
  {"atan2", "0", "1", NULL, "0"}, {"atan2", "-0", "1", NULL, "-0"},
  {"atan2", "0", "-1", NULL, "180"}, {"atan2", "-0", "-1", NULL, "-180"},
  {"atan2", "0", "0", NULL, "0"}, {"atan2", "-0", "0", NULL, "-0"},
  {"atan2", "0", "-0", NULL, "180"}, {"atan2", "-0", "-0", NULL, "-180"},
  {"atan2", "1", "0", NULL, "90"}, {"atan2", "-1", "-0", NULL, "-90"},
  {"atan2", "inf", "inf", NULL, "45"},
  {"atan2", "inf", "-inf", NULL, "135"},
  {"atan2", "-inf", "inf", NULL, "-45"},
  {"atan2", "-inf", "-inf", NULL, "-135"},
  {"atan2", "1", "inf", NULL, "0"}, {"atan2", "-1", "-inf", NULL, "-180"},
  {"atan2", "inf", "-1", NULL, "90"}, {"atan2", "2", "2", NULL, "45"},
  {"atan2", "-3", "3", NULL, "-45"},
  {"atan2", "1e128", "-1e128", NULL, "135"},
  {"atan2", "nan", "1", NULL, "nan"}, {"atan2", "1", "-nan", NULL, "-nan"},
  {"atan2", "-nan", "nan", NULL, "-nan"},
  {"atan2", "1", "2", NULL, "26.565051177077989"},
  {"atan2", "2", "1", NULL, "63.43494882292201"},
  {"atan2", "3", "-4", NULL, "143.13010235415598"},
  {"atan2", "0.0703125", "1", NULL, "4.021990177020111"},
  {"atan2", "1e-142", "3e-142", NULL, "18.434948822922011"},
  {"atan2", "-1", "1e-5", NULL, "-89.99942704220489"},
  {"atan2", "1e-5", "-1", NULL, "179.99942704220489"},
  {"atan2", "1e-20", "-1", NULL, "180"},
  {"atan2", "1e-130", "1e10", NULL, "5.73e-139"},
  {"atan2", "1e-142", "1e128", NULL, "0"},
  {"atan2", "-1e-142", "1e128", NULL, "-0"},
  /* arcsine and arccosine: the exact results, NaN beyond 1, next to
     1, where the root is small, and a subnormal argument */
  {"asin", "0", NULL, NULL, "0"}, {"asin", "-0", NULL, NULL, "-0"},
  {"asin", "0.5", NULL, NULL, "30"}, {"asin", "-0.5", NULL, NULL, "-30"},
  {"asin", "1", NULL, NULL, "90"}, {"asin", "-1", NULL, NULL, "-90"},
  {"asin", "1.0000000000000002", NULL, NULL, "nan"},
  {"asin", "-inf", NULL, NULL, "nan"},
  {"asin", "-nan", NULL, NULL, "-nan"},
  {"asin", "0.25", NULL, NULL, "14.477512185929924"},
  {"asin", "0.7071067811865476", NULL, NULL, "45.00000000000001"},
  {"asin", "0.9999999999999999", NULL, NULL, "89.99999918971532"},
  {"asin", "1e-142", NULL, NULL, "5.7e-141"},
  {"acos", "0", NULL, NULL, "90"}, {"acos", "-0", NULL, NULL, "90"},
  {"acos", "0.5", NULL, NULL, "60"}, {"acos", "-0.5", NULL, NULL, "120"},
  {"acos", "1", NULL, NULL, "0"}, {"acos", "-1", NULL, NULL, "180"},
  {"acos", "2", NULL, NULL, "nan"},
  {"acos", "-0.3", NULL, NULL, "107.45760312372209"},
  {"acos", "0.9999999999999999", NULL, NULL, "8.102846845413955e-7"},
  {"acos", "1e-20", NULL, NULL, "90"},
  /* radians to degrees: the special values unchanged, pi and its
     fractions, a subnormal argument, and both sides of the threshold
     of overflow */
  {"degrees", "0", NULL, NULL, "0"}, {"degrees", "-0", NULL, NULL, "-0"},
  {"degrees", "inf", NULL, NULL, "inf"},
  {"degrees", "-inf", NULL, NULL, "-inf"},
  {"degrees", "nan", NULL, NULL, "nan"},
  {"degrees", "-nan", NULL, NULL, "-nan"},
  {"degrees", "3.1415926535897932", NULL, NULL, "180"},
  {"degrees", "-1.5707963267948966", NULL, NULL, "-90"},
  {"degrees", "0.5235987755982989", NULL, NULL, "30.000000000000002"},
  {"degrees", "1", NULL, NULL, "57.29577951308232"},
  {"degrees", "1e-142", NULL, NULL, "57e-142"},
  {"degrees", "-6e-142", NULL, NULL, "-344e-142"},
  {"degrees", "6.986e126", NULL, NULL, "40026831567839309e112"},
  {"degrees", "6.987e126", NULL, NULL, "inf"},
  /* degrees to radians: the special values unchanged, multiples of
     15 degrees, 1 radian back, the subnormal results on either side
     of half the smallest, the largest value and results at the top
     of a decade and in its gap */
  {"radians", "0", NULL, NULL, "0"}, {"radians", "-0", NULL, NULL, "-0"},
  {"radians", "inf", NULL, NULL, "inf"},
  {"radians", "-inf", NULL, NULL, "-inf"},
  {"radians", "nan", NULL, NULL, "nan"},
  {"radians", "-nan", NULL, NULL, "-nan"},
  {"radians", "180", NULL, NULL, "3.1415926535897932"},
  {"radians", "-90", NULL, NULL, "-1.5707963267948966"},
  {"radians", "30", NULL, NULL, "0.5235987755982989"},
  {"radians", "45", NULL, NULL, "0.7853981633974483"},
  {"radians", "1", NULL, NULL, "0.017453292519943296"},
  {"radians", "57.29577951308232", NULL, NULL, "1"},
  {"radians", "28e-142", NULL, NULL, "0"},
  {"radians", "29e-142", NULL, NULL, "1e-142"},
  {"radians", "-29e-142", NULL, NULL, "-1e-142"},
  {"radians", "4.0031996687737742e128", NULL, NULL,
   "6.986901483484879e126"},
  {"radians", "2.2936644556890634", NULL, NULL,
   "0.040031996687737741"},
  {"radians", "2.293664455689064", NULL, NULL, "0.04003199668773775"},
  /* doubling: the special values unchanged, exact products, 2 sd at
     DECADE_HI, in the gap above it, on the gap's midpoint and past
     it, a rounding in the decade above, the subnormals and the
     largest values next to the overflow */
  {"twice", "0", NULL, NULL, "0"}, {"twice", "-0", NULL, NULL, "-0"},
  {"twice", "inf", NULL, NULL, "inf"},
  {"twice", "-inf", NULL, NULL, "-inf"},
  {"twice", "nan", NULL, NULL, "nan"},
  {"twice", "-nan", NULL, NULL, "-nan"},
  {"twice", "1.5", NULL, NULL, "3"}, {"twice", "-7", NULL, NULL, "-14"},
  {"twice", "-2.0015998343868871", NULL, NULL, "-4.0031996687737742"},
  {"twice", "2.0015998343868872", NULL, NULL, "4.0031996687737742"},
  {"twice", "2.0015998343868873", NULL, NULL, "4.0031996687737742"},
  {"twice", "2.0015998343868874", NULL, NULL, "4.003199668773775"},
  {"twice", "3.0000000000000001", NULL, NULL, "6"},
  {"twice", "3.0000000000000003", NULL, NULL, "6.000000000000001"},
  {"twice", "1e-142", NULL, NULL, "2e-142"},
  {"twice", "-4.003199668773774e-127", NULL, NULL,
   "-8.006399337547548e-127"},
  {"twice", "2.0015998343868873e128", NULL, NULL,
   "4.0031996687737742e128"},
  {"twice", "2.0015998343868874e128", NULL, NULL, "inf"},
  {"twice", "-4e128", NULL, NULL, "-inf"},
  /* x / 2: the special values unchanged, exact halves in the decade
     below, the last of them, 5 sd in the gap above DECADE_HI, sd / 2
     from 2 DECADE_LO on with its ties, the largest value, and at
     exp 0 the subnormals, the smallest normal value and the sd whose
     5 sd is in the gap, then the same sd in the decade above */
  {"half", "0", NULL, NULL, "0"}, {"half", "-0", NULL, NULL, "-0"},
  {"half", "inf", NULL, NULL, "inf"},
  {"half", "-inf", NULL, NULL, "-inf"},
  {"half", "nan", NULL, NULL, "nan"},
  {"half", "-nan", NULL, NULL, "-nan"},
  {"half", "3", NULL, NULL, "1.5"}, {"half", "-14", NULL, NULL, "-7"},
  {"half", "4.003199668773775", NULL, NULL, "2.0015998343868875"},
  {"half", "-8.006399337547548", NULL, NULL, "-4.003199668773774"},
  {"half", "8.006399337547549", NULL, NULL, "4.0031996687737742"},
  {"half", "8.00639933754755", NULL, NULL, "4.003199668773775"},
  {"half", "8.006399337547551", NULL, NULL, "4.003199668773776"},
  {"half", "8.006399337547552", NULL, NULL, "4.003199668773776"},
  {"half", "8.006399337547553", NULL, NULL, "4.003199668773776"},
  {"half", "9.000000000000001", NULL, NULL, "4.5"},
  {"half", "-9.000000000000003", NULL, NULL, "-4.500000000000002"},
  {"half", "4.0031996687737742e128", NULL, NULL,
   "2.0015998343868871e128"},
  {"half", "1e-142", NULL, NULL, "0"},
  {"half", "-1e-142", NULL, NULL, "-0"},
  {"half", "2e-142", NULL, NULL, "1e-142"},
  {"half", "3e-142", NULL, NULL, "2e-142"},
  {"half", "4.003199668773775e-127", NULL, NULL,
   "2.001599834386888e-127"},
  {"half", "8.006399337547549e-127", NULL, NULL,
   "4.003199668773774e-127"},
  {"half", "4.003199668773775e-126", NULL, NULL,
   "2.0015998343868875e-126"},
  {"half", "-8.006399337547549e-126", NULL, NULL,
   "-4.0031996687737742e-126"},
  /* x × w / 40 and x × w / 360: the special values unchanged, exact
     products, x itself, the gap above DECADE_HI at its midpoint and
     past it, ties to even in either decade, the subnormals, with
     results of zero, and the ends of the normal range */
  {"up", "0", "400", NULL, "0"}, {"up", "-0", "40", NULL, "-0"},
  {"up", "inf", "40", NULL, "inf"}, {"up", "-inf", "400", NULL, "-inf"},
  {"up", "nan", "50", NULL, "nan"}, {"up", "-nan", "50", NULL, "-nan"},
  {"up", "100", "42", NULL, "105"}, {"up", "1.5", "50", NULL, "1.875"},
  {"up", "-7", "80", NULL, "-14"}, {"up", "3", "100", NULL, "7.5"},
  {"up", "-4.0031996687737742", "40", NULL, "-4.0031996687737742"},
  {"up", "4.003199668773775", "40", NULL, "4.003199668773775"},
  {"up", "2.0015998343868873", "80", NULL, "4.0031996687737742"},
  {"up", "2.0015998343868874", "80", NULL, "4.003199668773775"},
  {"up", "1.0000000000000001", "60", NULL, "1.5000000000000002"},
  {"up", "1.0000000000000003", "60", NULL, "1.5000000000000004"},
  {"up", "3.0000000000000002", "100", NULL, "7.5"},
  {"up", "-3.0000000000000006", "100", NULL, "-7.500000000000002"},
  {"up", "1e-142", "50", NULL, "1e-142"},
  {"up", "1e-142", "60", NULL, "2e-142"},
  {"up", "-3e-142", "60", NULL, "-4e-142"},
  {"up", "4.003199668773774e-127", "41", NULL, "4.103279660493118e-127"},
  {"up", "4.0031996687737742e127", "400", NULL, "4.0031996687737742e128"},
  {"up", "4.003199668773775e127", "400", NULL, "inf"},
  {"up", "4.0031996687737742e128", "40", NULL, "4.0031996687737742e128"},
  {"up", "-4.0031996687737742e128", "41", NULL, "-inf"},
  {"down", "0", "36", NULL, "0"}, {"down", "-0", "360", NULL, "-0"},
  {"down", "inf", "360", NULL, "inf"},
  {"down", "-inf", "36", NULL, "-inf"},
  {"down", "nan", "120", NULL, "nan"},
  {"down", "-nan", "120", NULL, "-nan"}, {"down", "3", "240", NULL, "2"},
  {"down", "9", "40", NULL, "1"},
  {"down", "-1", "120", NULL, "-0.33333333333333333"},
  {"down", "1", "240", NULL, "0.6666666666666667"},
  {"down", "1", "36", NULL, "0.1"},
  {"down", "4.003199668773775", "360", NULL, "4.003199668773775"},
  {"down", "-4.0031996687737742", "360", NULL, "-4.0031996687737742"},
  {"down", "8.006399337547549", "180", NULL, "4.0031996687737742"},
  {"down", "8.00639933754755", "180", NULL, "4.003199668773775"},
  {"down", "9.000000000000001", "180", NULL, "4.5"},
  {"down", "-9.000000000000003", "180", NULL, "-4.500000000000002"},
  {"down", "1.0000000000000002", "270", NULL, "0.7500000000000002"},
  {"down", "1.0000000000000006", "270", NULL, "0.7500000000000004"},
  {"down", "1e-142", "180", NULL, "0"},
  {"down", "-1e-142", "181", NULL, "-1e-142"},
  {"down", "3e-142", "180", NULL, "2e-142"},
  {"down", "5e-142", "36", NULL, "0"},
  {"down", "4.003199668773775e-127", "360", NULL,
   "4.003199668773775e-127"},
  {"down", "4.003199668773775e-127", "359", NULL,
   "3.992079669693848e-127"},
  {"down", "4.003199668773775e-126", "36", NULL, "4.003199668773775e-127"},
  {"down", "-8.006399337547549e-126", "180", NULL,
   "-4.0031996687737742e-126"},
  {"down", "4.0031996687737742e128", "359", NULL, "3.992079669693847e128"},
  /* x × 10^k: the special values unchanged, the fast path, its last
     value before the overflow, the subnormals scaled up into the
     normal range, the least normal value scaled by 0 and to the top,
     normal values scaled down to a subnormal, with ties to even, or to
     zero, and the largest value to the largest subnormal */
  {"scaleup", "0", "0", NULL, "0"}, {"scaleup", "-0", "7", NULL, "-0"},
  {"scaleup", "inf", "254", NULL, "inf"},
  {"scaleup", "-nan", "1", NULL, "-nan"},
  {"scaleup", "1.5", "2", NULL, "150"},
  {"scaleup", "-7", "0", NULL, "-7"},
  {"scaleup", "4.0031996687737742e126", "2", NULL,
   "4.0031996687737742e128"},
  {"scaleup", "-4.003199668773775e126", "3", NULL, "-inf"},
  {"scaleup", "1e-142", "254", NULL, "1e112"},
  {"scaleup", "-4.003199668773774e-127", "1", NULL,
   "-4.003199668773774e-126"},
  {"scaleup", "4.003199668773775e-127", "0", NULL,
   "4.003199668773775e-127"},
  {"scaleup", "4.003199668773775e-127", "254", NULL,
   "4.003199668773775e127"},
  {"scaledown", "0", "-255", NULL, "0"},
  {"scaledown", "-inf", "-255", NULL, "-inf"},
  {"scaledown", "nan", "0", NULL, "nan"},
  {"scaledown", "1", "-2", NULL, "0.01"},
  {"scaledown", "-4.003199668773775e-126", "-1", NULL,
   "-4.003199668773775e-127"},
  {"scaledown", "4.003199668773775e-127", "-1", NULL,
   "4.00319966877378e-128"},
  {"scaledown", "1.5e-141", "-1", NULL, "2e-142"},
  {"scaledown", "-2.5e-141", "-1", NULL, "-2e-142"},
  {"scaledown", "5e-142", "-1", NULL, "0"},
  {"scaledown", "6e-142", "-1", NULL, "1e-142"},
  {"scaledown", "-1", "-255", NULL, "-0"},
  {"scaledown", "4.0031996687737742e128", "-255", NULL,
   "4.003199668773774e-127"},
  /* base ten to natural logarithms: the special values unchanged,
     ln 10, ln 100 and ln 2 from their logarithms in base ten, the
     subnormals, results at the top of a decade and in its gap, and
     the largest value next to the overflow */
  {"ln", "0", NULL, NULL, "0"}, {"ln", "-0", NULL, NULL, "-0"},
  {"ln", "inf", NULL, NULL, "inf"}, {"ln", "-inf", NULL, NULL, "-inf"},
  {"ln", "nan", NULL, NULL, "nan"}, {"ln", "-nan", NULL, NULL, "-nan"},
  {"ln", "1", NULL, NULL, "2.3025850929940457"},
  {"ln", "-1", NULL, NULL, "-2.3025850929940457"},
  {"ln", "2", NULL, NULL, "4.605170185988091"},
  {"ln", "0.3010299956639812", NULL, NULL, "0.6931471805599453"},
  {"ln", "-142", NULL, NULL, "-326.96708320515449"},
  {"ln", "1e-142", NULL, NULL, "2e-142"},
  {"ln", "-3e-142", NULL, NULL, "-7e-142"},
  {"ln", "1.7385675261053755", NULL, NULL, "4.003199668773774"},
  {"ln", "1.7385675261053757", NULL, NULL, "4.0031996687737742"},
  {"ln", "1.7385675261053758", NULL, NULL, "4.003199668773775"},
  {"ln", "1.7385675261053757e128", NULL, NULL,
   "4.0031996687737742e128"},
  {"ln", "1.7385675261053758e128", NULL, NULL, "inf"},
  /* ten to the x: exact for the integers, overflow and underflow at
     their thresholds, the least x of each last, subnormal results, and
     arguments too small to move the result from 1 */
  {"exp10", "0", NULL, NULL, "1"}, {"exp10", "-0", NULL, NULL, "1"},
  {"exp10", "1", NULL, NULL, "10"}, {"exp10", "-1", NULL, NULL, "0.1"},
  {"exp10", "128", NULL, NULL, "1e128"},
  {"exp10", "-142", NULL, NULL, "1e-142"},
  {"exp10", "-143", NULL, NULL, "0"},
  {"exp10", "0.5", NULL, NULL, "3.1622776601683793"},
  {"exp10", "-0.5", NULL, NULL, "0.31622776601683793"},
  {"exp10", "3.5", NULL, NULL, "3162.2776601683793"},
  {"exp10", "0.001", NULL, NULL, "1.0023052380778997"},
  {"exp10", "-0.001", NULL, NULL, "0.9977000638225533"},
  {"exp10", "0.3010299956639812", NULL, NULL, "2"},
  {"exp10", "1e-16", NULL, NULL, "1.0000000000000002"},
  {"exp10", "1e-17", NULL, NULL, "1"},
  {"exp10", "-1e-30", NULL, NULL, "1"},
  {"exp10", "128.60240716181945", NULL, NULL, "4.003198836781788e128"},
  {"exp10", "128.7", NULL, NULL, "inf"},
  {"exp10", "128.60240725207964", NULL, NULL, "4.0031996687737663e128"},
  {"exp10", "128.60240725207965", NULL, NULL, "inf"},
  {"exp10", "-127.5", NULL, NULL, "3.16227766016838e-128"},
  {"exp10", "-141.5", NULL, NULL, "3e-142"},
  {"exp10", "-142.3", NULL, NULL, "1e-142"},
  {"exp10", "-142.4", NULL, NULL, "0"},
  {"exp10", "-142.30102999566398", NULL, NULL, "1e-142"},
  {"exp10", "-142.30102999566399", NULL, NULL, "0"},
  {"exp10", "inf", NULL, NULL, "inf"}, {"exp10", "-inf", NULL, NULL, "0"},
  {"exp10", "nan", NULL, NULL, "nan"},
  {"exp10", "-nan", NULL, NULL, "-nan"},
  /* e to the x: exact for 0 only, overflow and underflow at their
     thresholds, the least x of each first, subnormal results, and
     arguments too small to move the result from 1, on both sides of
     4.0032e-17, below which the table of log10(e) 10^-16-t ends */
  {"exp", "0", NULL, NULL, "1"}, {"exp", "-0", NULL, NULL, "1"},
  {"exp", "1", NULL, NULL, "2.7182818284590452"},
  {"exp", "-1", NULL, NULL, "0.36787944117144232"},
  {"exp", "0.6931471805599453", NULL, NULL, "2"},
  {"exp", "2.302585092994046", NULL, NULL, "10.000000000000003"},
  {"exp", "-2.302585092994046", NULL, NULL, "0.09999999999999997"},
  {"exp", "0.001", NULL, NULL, "1.0010005001667083"},
  {"exp", "-0.001", NULL, NULL, "0.999000499833375"},
  {"exp", "10", NULL, NULL, "22026.465794806717"},
  {"exp", "-10", NULL, NULL, "4.539992976248485e-5"},
  {"exp", "100", NULL, NULL, "2.6881171418161354e43"},
  {"exp", "1e-16", NULL, NULL, "1.0000000000000001"},
  {"exp", "-1e-16", NULL, NULL, "0.9999999999999999"},
  {"exp", "4.0031996687737742e-17", NULL, NULL, "1"},
  {"exp", "-4.0031996687737742e-17", NULL, NULL, "1"},
  {"exp", "4.003199668773775e-17", NULL, NULL, "1"},
  {"exp", "-1e-142", NULL, NULL, "1"},
  {"exp", "296.11798586178793", NULL, NULL, "4.0031996687737545e128"},
  {"exp", "296.11798586178794", NULL, NULL, "inf"},
  {"exp", "-300", NULL, NULL, "5.14820022241e-131"},
  {"exp", "-320", NULL, NULL, "1.061e-139"},
  {"exp", "-327.66023038571443", NULL, NULL, "1e-142"},
  {"exp", "-327.66023038571444", NULL, NULL, "0"},
  {"exp", "inf", NULL, NULL, "inf"}, {"exp", "-inf", NULL, NULL, "0"},
  {"exp", "nan", NULL, NULL, "nan"}, {"exp", "-nan", NULL, NULL, "-nan"},
  /* the furthest found, 0.50048 unit in the last place off: the
     exact value is 0.00048 below the midpoint */
  {"exp", "-281.84645001198941", NULL, NULL, "3.9413228917322817e-123"},
  /* ten to the x less one: exact for the integers from -16 to 16,
     relative precision next to 0, down to the subnormals, both sides
     of 1/32, where the kernel takes over, and of the thresholds of -1
     and of overflow */
  {"exp10m1", "0", NULL, NULL, "0"}, {"exp10m1", "-0", NULL, NULL, "-0"},
  {"exp10m1", "1", NULL, NULL, "9"}, {"exp10m1", "2", NULL, NULL, "99"},
  {"exp10m1", "16", NULL, NULL, "9999999999999999"},
  {"exp10m1", "17", NULL, NULL, "1e17"},
  {"exp10m1", "-1", NULL, NULL, "-0.9"},
  {"exp10m1", "-16", NULL, NULL, "-0.9999999999999999"},
  {"exp10m1", "-17", NULL, NULL, "-1"},
  {"exp10m1", "1e-20", NULL, NULL, "2.3025850929940457e-20"},
  {"exp10m1", "1e-142", NULL, NULL, "2e-142"},
  {"exp10m1", "-4e-142", NULL, NULL, "-9e-142"},
  {"exp10m1", "0.0001", NULL, NULL, "0.00023028502082475268"},
  {"exp10m1", "-0.0001", NULL, NULL, "-0.00023023200184341365"},
  {"exp10m1", "0.031249999999999999", NULL, NULL,
   "0.07460782832131749"},
  {"exp10m1", "0.03125", NULL, NULL, "0.0746078283213175"},
  {"exp10m1", "-0.031249999999999999", NULL, NULL,
   "-0.06942795907030102"},
  {"exp10m1", "-0.03125", NULL, NULL, "-0.06942795907030102"},
  {"exp10m1", "0.5", NULL, NULL, "2.1622776601683793"},
  {"exp10m1", "-0.5", NULL, NULL, "-0.6837722339831621"},
  {"exp10m1", "0.3010299956639812", NULL, NULL, "1"},
  {"exp10m1", "3.5", NULL, NULL, "3161.2776601683793"},
  {"exp10m1", "-3.5", NULL, NULL, "-0.9996837722339832"},
  {"exp10m1", "-16.3", NULL, NULL, "-0.9999999999999999"},
  {"exp10m1", "-16.31", NULL, NULL, "-1"},
  {"exp10m1", "128.60240716181945", NULL, NULL, "4.003198836781788e128"},
  {"exp10m1", "128.7", NULL, NULL, "inf"},
  {"exp10m1", "inf", NULL, NULL, "inf"},
  {"exp10m1", "-inf", NULL, NULL, "-1"},
  {"exp10m1", "nan", NULL, NULL, "nan"},
  {"exp10m1", "-nan", NULL, NULL, "-nan"},
  /* e to the x less one: x itself up to 4.0032e-18, relative
     precision next to 0, a result in the decade of x, above it and
     below it, both sides of 1/16, where the kernel takes over, and
     of the thresholds of -1 and of overflow */
  {"expm1", "0", NULL, NULL, "0"}, {"expm1", "-0", NULL, NULL, "-0"},
  {"expm1", "1e-142", NULL, NULL, "1e-142"},
  {"expm1", "-4e-142", NULL, NULL, "-4e-142"},
  {"expm1", "4.0031996687737742e-18", NULL, NULL,
   "4.0031996687737742e-18"},
  {"expm1", "-4.003199668773775e-18", NULL, NULL,
   "-4.003199668773775e-18"},
  {"expm1", "1e-10", NULL, NULL, "1.00000000005e-10"},
  {"expm1", "-1e-10", NULL, NULL, "-9.9999999995e-11"},
  {"expm1", "0.0001", NULL, NULL, "0.00010000500016667083"},
  {"expm1", "-0.0001", NULL, NULL, "-9.99950001666625e-5"},
  {"expm1", "0.01", NULL, NULL, "0.010050167084168058"},
  {"expm1", "-0.01", NULL, NULL, "-0.009950166250831946"},
  {"expm1", "0.039", NULL, NULL, "0.039770483650157831"},
  {"expm1", "0.040031996687737742", NULL, NULL, "0.04084407722251462"},
  {"expm1", "-0.0041", NULL, NULL, "-0.004091606475068977"},
  {"expm1", "-0.004003199668773775", NULL, NULL,
   "-0.0039951975465719622"},
  {"expm1", "0.06249999999999999", NULL, NULL, "0.06449445891785942"},
  {"expm1", "0.0625", NULL, NULL, "0.06449445891785943"},
  {"expm1", "-0.06249999999999999", NULL, NULL, "-0.0605869371865242"},
  {"expm1", "-0.0625", NULL, NULL, "-0.06058693718652421"},
  {"expm1", "0.5", NULL, NULL, "0.6487212707001281"},
  {"expm1", "-0.5", NULL, NULL, "-0.39346934028736658"},
  {"expm1", "1", NULL, NULL, "1.7182818284590452"},
  {"expm1", "-1", NULL, NULL, "-0.6321205588285577"},
  {"expm1", "0.6931471805599453", NULL, NULL, "1"},
  {"expm1", "10", NULL, NULL, "22025.465794806717"},
  {"expm1", "-10", NULL, NULL, "-0.9999546000702375"},
  {"expm1", "-37", NULL, NULL, "-0.9999999999999999"},
  {"expm1", "-38", NULL, NULL, "-1"},
  {"expm1", "-38.99999999999999", NULL, NULL, "-1"},
  {"expm1", "-39", NULL, NULL, "-1"},
  {"expm1", "296.11798586178793", NULL, NULL, "4.0031996687737545e128"},
  {"expm1", "296.11798586178794", NULL, NULL, "inf"},
  {"expm1", "inf", NULL, NULL, "inf"}, {"expm1", "-inf", NULL, NULL, "-1"},
  {"expm1", "nan", NULL, NULL, "nan"},
  {"expm1", "-nan", NULL, NULL, "-nan"},
  /* the furthest found, 0.50156 unit in the last place off: the
     exact value is 0.00156 below the midpoint */
  {"expm1", "0.21978316641916474", NULL, NULL, "0.24580656859904625"},
  /* logarithm: exact for the powers of ten, the subnormal one
     included, next to 1 on both sides, at both ends of the zone
     around 1, and the special values */
  {"log10", "1", NULL, NULL, "0"}, {"log10", "10", NULL, NULL, "1"},
  {"log10", "0.001", NULL, NULL, "-3"},
  {"log10", "1e128", NULL, NULL, "128"},
  {"log10", "1e-142", NULL, NULL, "-142"},
  {"log10", "3e-142", NULL, NULL, "-141.52287874528034"},
  {"log10", "2", NULL, NULL, "0.3010299956639812"},
  {"log10", "0.5", NULL, NULL, "-0.3010299956639812"},
  {"log10", "40031996687737742e112", NULL, NULL, "128.60240725207964"},
  {"log10", "1.0000000000000001", NULL, NULL, "4.342944819032518e-17"},
  {"log10", "0.9999999999999999", NULL, NULL,
   "-4.342944819032518e-17"},
  {"log10", "1.1", NULL, NULL, "0.04139268515822504"},
  {"log10", "1.126", NULL, NULL, "0.05153839051532742"},
  {"log10", "0.9007199254740992", NULL, NULL, "-0.04541022980899665"},
  {"log10", "0.9007199254740991", NULL, NULL, "-0.0454102298089967"},
  {"log10", "0", NULL, NULL, "-inf"}, {"log10", "-0", NULL, NULL, "-inf"},
  {"log10", "-1", NULL, NULL, "nan"}, {"log10", "inf", NULL, NULL, "inf"},
  {"log10", "-inf", NULL, NULL, "nan"},
  {"log10", "nan", NULL, NULL, "nan"},
  {"log10", "-nan", NULL, NULL, "-nan"},
  /* log10(1 + x): exact where 1 + x is a power of ten, 1e16 being the
     last, precise next to 0 down to the subnormals, at both ends of
     the zone around 1, and the special values */
  {"log10p1", "9", NULL, NULL, "1"}, {"log10p1", "99", NULL, NULL, "2"},
  {"log10p1", "9999999999999999", NULL, NULL, "16"},
  {"log10p1", "-0.9", NULL, NULL, "-1"},
  {"log10p1", "-0.9999999999999999", NULL, NULL, "-16"},
  {"log10p1", "1e-20", NULL, NULL, "4.342944819032518e-21"},
  {"log10p1", "1e-16", NULL, NULL, "4.342944819032518e-17"},
  {"log10p1", "0.0001", NULL, NULL, "4.342727686266964e-5"},
  {"log10p1", "0.05", NULL, NULL, "0.021189299069938073"},
  {"log10p1", "-0.05", NULL, NULL, "-0.022276394711152234"},
  {"log10p1", "2", NULL, NULL, "0.4771212547196624"},
  {"log10p1", "3e-142", NULL, NULL, "1e-142"},
  {"log10p1", "-3e-142", NULL, NULL, "-1e-142"},
  {"log10p1", "1e-142", NULL, NULL, "0"},
  {"log10p1", "0.12589990684262399", NULL, NULL, "0.05149978319905976"},
  {"log10p1", "0.125899906842624", NULL, NULL, "0.05149978319905976"},
  {"log10p1", "-0.0992800745259008", NULL, NULL, "-0.04541022980899665"},
  {"log10p1", "-0.0992800745259009", NULL, NULL, "-0.0454102298089967"},
  {"log10p1", "1e128", NULL, NULL, "128"},
  {"log10p1", "40031996687737742e112", NULL, NULL, "128.60240725207964"},
  {"log10p1", "0", NULL, NULL, "0"}, {"log10p1", "-0", NULL, NULL, "-0"},
  {"log10p1", "-1", NULL, NULL, "-inf"},
  {"log10p1", "-1.5", NULL, NULL, "nan"},
  {"log10p1", "-inf", NULL, NULL, "nan"},
  {"log10p1", "inf", NULL, NULL, "inf"},
  {"log10p1", "nan", NULL, NULL, "nan"},
  {"log10p1", "-nan", NULL, NULL, "-nan"},
  /* ln x: 0 for 1 only, the largest results at the ends of the
     range, next to 1 the ln(1 + x) of x - 1, at both ends of the zone
     around 1, and the special values */
  {"log", "1", NULL, NULL, "0"},
  {"log", "10", NULL, NULL, "2.3025850929940457"},
  {"log", "2", NULL, NULL, "0.6931471805599453"},
  {"log", "0.5", NULL, NULL, "-0.6931471805599453"},
  {"log", "2.718281828459045", NULL, NULL, "0.9999999999999999"},
  {"log", "1e128", NULL, NULL, "294.73089190323785"},
  {"log", "1e-142", NULL, NULL, "-326.96708320515449"},
  {"log", "40031996687737742e112", NULL, NULL, "296.11798586178793"},
  {"log", "1.0000000000000001", NULL, NULL, "1e-16"},
  {"log", "0.9999999999999999", NULL, NULL, "-1.0000000000000001e-16"},
  {"log", "1.126", NULL, NULL, "0.11867152971749864"},
  {"log", "0.9007199254740992", NULL, NULL, "-0.10456091822762955"},
  {"log", "0.9007199254740991", NULL, NULL, "-0.10456091822762966"},
  {"log", "0", NULL, NULL, "-inf"}, {"log", "-0", NULL, NULL, "-inf"},
  {"log", "-1", NULL, NULL, "nan"}, {"log", "inf", NULL, NULL, "inf"},
  {"log", "-inf", NULL, NULL, "nan"},
  {"log", "nan", NULL, NULL, "nan"},
  {"log", "-nan", NULL, NULL, "-nan"},
  /* the furthest found, 0.50015 unit in the last place off: the
     exact value is 0.00015 below the midpoint */
  {"log", "0.018258957445759745", NULL, NULL, "-4.003099500420117"},
  /* ln(1 + x): x itself below 4.0032e-18, precise above it, at both
     ends of the zone around 1, where the result of the zone goes
     from one decade to the next, and the special values */
  {"log1p", "1e-10", NULL, NULL, "9.9999999995e-11"},
  {"log1p", "9", NULL, NULL, "2.3025850929940457"},
  {"log1p", "1.718281828459045", NULL, NULL, "0.9999999999999999"},
  {"log1p", "0.05", NULL, NULL, "0.048790164169432"},
  {"log1p", "-0.05", NULL, NULL, "-0.05129329438755053"},
  {"log1p", "1e-16", NULL, NULL, "1e-16"},
  {"log1p", "4.0032e-18", NULL, NULL, "4.0032e-18"},
  {"log1p", "4.0031996687737742e-18", NULL, NULL,
   "4.0031996687737742e-18"},
  {"log1p", "3e-142", NULL, NULL, "3e-142"},
  {"log1p", "-3e-142", NULL, NULL, "-3e-142"},
  {"log1p", "0.0400319966877377", NULL, NULL, "0.039251478725917848"},
  {"log1p", "-0.0400319966877377", NULL, NULL, "-0.04085532495876813"},
  {"log1p", "0.12589990684262399", NULL, NULL, "0.1185826330865802"},
  {"log1p", "0.125899906842624", NULL, NULL, "0.11858263308658021"},
  {"log1p", "-0.0992800745259008", NULL, NULL, "-0.10456091822762955"},
  {"log1p", "-0.0992800745259009", NULL, NULL, "-0.10456091822762966"},
  {"log1p", "-0.9999999999999999", NULL, NULL, "-36.841361487904731"},
  {"log1p", "40031996687737742e112", NULL, NULL, "296.11798586178793"},
  {"log1p", "0", NULL, NULL, "0"}, {"log1p", "-0", NULL, NULL, "-0"},
  {"log1p", "-1", NULL, NULL, "-inf"},
  {"log1p", "-1.5", NULL, NULL, "nan"},
  {"log1p", "-inf", NULL, NULL, "nan"},
  {"log1p", "inf", NULL, NULL, "inf"},
  {"log1p", "nan", NULL, NULL, "nan"},
  {"log1p", "-nan", NULL, NULL, "-nan"},
  /* the furthest found, 0.50015 unit in the last place off: the
     exact value is 0.00015 below the midpoint */
  {"log1p", "-0.9817410747950317", NULL, NULL, "-4.0031012661737207"},
  /* (1 + x)^n, n as the second operand: exact results, of positive
     and negative n, overflow, underflow, the largest n, x next to 0
     and to -1, and the special values, n = 0 and x = 0 first */
  {"compound", "0.05", "3", NULL, "1.157625"},
  {"compound", "0.05", "8", NULL, "1.4774554437890625"},
  {"compound", "0.00005", "2", NULL, "1.0001000025"},
  {"compound", "9", "3", NULL, "1000"},
  {"compound", "1", "-10", NULL, "0.0009765625"},
  {"compound", "1", "-23", NULL, "1.1920928955078125e-7"},
  {"compound", "-0.5", "-3", NULL, "8"},
  {"compound", "0.25", "-1", NULL, "0.8"},
  {"compound", "0.024", "-1", NULL, "0.9765625"},
  {"compound", "-0.9", "142", NULL, "1e-142"},
  {"compound", "-0.9", "143", NULL, "0"},
  {"compound", "-0.9999999999999999", "8", NULL, "1e-128"},
  {"compound", "0.05", "9", NULL, "1.5513282159785156"},
  {"compound", "0.05", "360", NULL, "42476396.40868002"},
  {"compound", "0.004166666666666667", "360", NULL, "4.467744314006133"},
  {"compound", "1e-20", "1000000000", NULL, "1.00000000001"},
  {"compound", "1e-27", "2147483647", NULL, "1"},
  {"compound", "0.01", "-2147483648", NULL, "0"},
  {"compound", "1e128", "1", NULL, "1e128"},
  {"compound", "1e128", "2", NULL, "inf"},
  {"compound", "1e-16", "-1", NULL, "0.9999999999999999"},
  {"compound", "nan", "0", NULL, "1"},
  {"compound", "nan", "1", NULL, "nan"},
  {"compound", "-nan", "-1", NULL, "-nan"},
  {"compound", "0", "5", NULL, "1"}, {"compound", "-0", "-5", NULL, "1"},
  {"compound", "-1", "0", NULL, "1"}, {"compound", "inf", "0", NULL, "1"},
  {"compound", "-nan", "0", NULL, "1"},
  {"compound", "-2", "0", NULL, "nan"},
  {"compound", "-1.0000000000000002", "0", NULL, "nan"},
  {"compound", "-inf", "0", NULL, "nan"},
  {"compound", "-1", "3", NULL, "0"},
  {"compound", "-1", "-3", NULL, "inf"},
  {"compound", "inf", "2", NULL, "inf"},
  {"compound", "inf", "-2", NULL, "0"},
  {"compound", "-2", "2", NULL, "nan"},
  {"compound", "-inf", "1", NULL, "nan"},
  /* rootn, n as the second operand: the zeros, infinities and NaN,
     exact results, of negative x and odd n too, n = 1 and -1 at the
     ends of the range, with its overflow, the largest n, and x next
     to 1 */
  {"rootn", "5", "0", NULL, "nan"}, {"rootn", "nan", "0", NULL, "nan"},
  {"rootn", "-nan", "3", NULL, "-nan"},
  {"rootn", "-8", "2", NULL, "nan"}, {"rootn", "-inf", "2", NULL, "nan"},
  {"rootn", "0", "3", NULL, "0"}, {"rootn", "-0", "3", NULL, "-0"},
  {"rootn", "-0", "2", NULL, "0"}, {"rootn", "-0", "-3", NULL, "-inf"},
  {"rootn", "-0", "-2", NULL, "inf"}, {"rootn", "0", "-2", NULL, "inf"},
  {"rootn", "inf", "2", NULL, "inf"}, {"rootn", "-inf", "3", NULL, "-inf"},
  {"rootn", "inf", "-2", NULL, "0"}, {"rootn", "-inf", "-3", NULL, "-0"},
  {"rootn", "8", "3", NULL, "2"}, {"rootn", "-8", "3", NULL, "-2"},
  {"rootn", "-0.001", "3", NULL, "-0.1"},
  {"rootn", "0.0016", "-4", NULL, "5"}, {"rootn", "1024", "10", NULL, "2"},
  {"rootn", "1e128", "128", NULL, "10"}, {"rootn", "1", "7", NULL, "1"},
  {"rootn", "0.25", "-1", NULL, "4"},
  {"rootn", "1e-142", "2", NULL, "1e-71"},
  {"rootn", "1e-142", "-2", NULL, "1e71"},
  {"rootn", "4e128", "2", NULL, "2e64"},
  {"rootn", "4e128", "1", NULL, "4e128"},
  {"rootn", "3e-142", "1", NULL, "3e-142"},
  {"rootn", "4e128", "-1", NULL, "2.5e-129"},
  {"rootn", "1e-142", "-1", NULL, "inf"},
  {"rootn", "-1e-142", "-1", NULL, "-inf"},
  {"rootn", "2", "2", NULL, "1.414213562373095"},
  {"rootn", "2", "3", NULL, "1.2599210498948732"},
  {"rootn", "3", "-1", NULL, "0.33333333333333333"},
  {"rootn", "2", "2147483647", NULL, "1.0000000003227718"},
  {"rootn", "2", "-2147483648", NULL, "0.9999999996772282"},
  {"rootn", "1e-142", "-2147483648", NULL, "1.0000001522559245"},
  {"rootn", "1.0000000000000001", "2", NULL, "1.0000000000000001"},
  {"rootn", "1.0000000000000001", "-1", NULL, "0.9999999999999999"},
  /* rootnm1: exact results, of integers, of decimals and of their
     inverses, the largest x and the largest u, 50.6; x on both sides
     of u = 1/32 and -1/32, where the kernel of ten to the x takes
     over; x next to 1 with a large n; u below -17, where the result
     rounds to -1, and the largest result below it; subnormal and
     underflowing results; a result 0.50003 unit in the last place
     off; and the special values */
  {"rootnm1", "99", "2", NULL, "9"}, {"rootnm1", "9999", "4", NULL, "9"},
  {"rootnm1", "3", "2", NULL, "1"}, {"rootnm1", "0.21", "2", NULL, "0.1"},
  {"rootnm1", "0.1025", "2", NULL, "0.05"},
  {"rootnm1", "-0.19", "2", NULL, "-0.1"},
  {"rootnm1", "2.0000000001e-10", "2", NULL, "1e-10"},
  {"rootnm1", "-0.271", "3", NULL, "-0.1"},
  {"rootnm1", "5.25", "2", NULL, "1.5"},
  {"rootnm1", "-0.9375", "4", NULL, "-0.5"},
  {"rootnm1", "-0.9375", "-4", NULL, "1"},
  {"rootnm1", "-0.99", "-1", NULL, "99"},
  {"rootnm1", "-0.5", "-1", NULL, "1"},
  {"rootnm1", "0.024", "-1", NULL, "-0.0234375"},
  {"rootnm1", "-0.9999999999999999", "2", NULL, "-0.99999999"},
  {"rootnm1", "1.56746304128319e32", "2", NULL, "12519836425781248"},
  {"rootnm1", "3.725271225012207e23", "4", NULL, "781248"},
  {"rootnm1", "0.07", "1", NULL, "0.07"},
  {"rootnm1", "1e128", "1", NULL, "1e128"},
  {"rootnm1", "40031996687737742e112", "1", NULL,
   "4.0031996687737742e128"},
  {"rootnm1", "40031996687737742e112", "2", NULL,
   "2.0007997572905126e64"},
  {"rootnm1", "1.6020736430218427e101", "2", NULL,
   "4.0025912144782443e50"},
  {"rootnm1", "0.05", "12", NULL, "0.004074123783648302"},
  {"rootnm1", "0.1547819846894581", "2", NULL, "0.07460782832131746"},
  {"rootnm1", "0.1547819846894582", "2", NULL, "0.07460782832131751"},
  {"rootnm1", "-0.1340432845326694", "2", NULL,
   "-0.06943204682982415"},
  {"rootnm1", "-0.1340432845326695", "2", NULL, "-0.0694320468298242"},
  {"rootnm1", "0.07460782832131749", "-1", NULL,
   "-0.06942795907030101"},
  {"rootnm1", "0.0746078283213175", "-1", NULL, "-0.06942795907030102"},
  {"rootnm1", "0.05", "2147483647", NULL, "2.2719690665931414e-11"},
  {"rootnm1", "-0.07", "-2147483648", NULL, "3.3793362246854992e-11"},
  {"rootnm1", "0.125", "-2147483648", NULL, "-5.484700000526078e-11"},
  {"rootnm1", "1e-20", "-1", NULL, "-1e-20"},
  {"rootnm1", "1e17", "-1", NULL, "-1"},
  {"rootnm1", "1e20", "-1", NULL, "-1"},
  {"rootnm1", "1e128", "-7", NULL, "-1"},
  {"rootnm1", "4e128", "-8", NULL, "-0.9999999999999999"},
  {"rootnm1", "9999999999999999", "-1", NULL, "-0.9999999999999999"},
  {"rootnm1", "3e-142", "1", NULL, "3e-142"},
  {"rootnm1", "3e-142", "2", NULL, "1e-142"},
  {"rootnm1", "1e-142", "2", NULL, "0"},
  {"rootnm1", "4.0031996687737742e-126", "3", NULL,
   "1.3343998895912581e-126"},
  {"rootnm1", "1e-135", "2147483647", NULL, "0"},
  {"rootnm1", "-1e-135", "2147483647", NULL, "-0"},
  {"rootnm1", "1e-135", "-2147483648", NULL, "-0"},
  {"rootnm1", "1e-10", "1000000", NULL, "9.9999999995e-17"},
  {"rootnm1", "0", "3", NULL, "0"}, {"rootnm1", "0", "-3", NULL, "-0"},
  {"rootnm1", "-0", "-3", NULL, "0"}, {"rootnm1", "nan", "2", NULL, "nan"},
  {"rootnm1", "-nan", "0", NULL, "-nan"},
  {"rootnm1", "0.5", "0", NULL, "inf"},
  {"rootnm1", "-0.5", "0", NULL, "-1"},
  {"rootnm1", "0", "0", NULL, "nan"}, {"rootnm1", "-0", "0", NULL, "nan"},
  {"rootnm1", "-1", "3", NULL, "-1"}, {"rootnm1", "-1", "-3", NULL, "inf"},
  {"rootnm1", "-1", "0", NULL, "-1"},
  {"rootnm1", "-1.5", "3", NULL, "nan"},
  {"rootnm1", "-inf", "3", NULL, "nan"},
  {"rootnm1", "inf", "2", NULL, "inf"},
  {"rootnm1", "inf", "-2", NULL, "-1"},
  {"rootnm1", "inf", "0", NULL, "inf"},
  /* powr: the zeros, infinities and NaN of y log10 x, the first NaN
     returned, then exact results, 10^(y log10 x) elsewhere, a y from
     4003.2 on, which is finite only next to 1, and a y that leaves
     1 as it is */
  {"powr", "2", "0", NULL, "1"}, {"powr", "2", "-0", NULL, "1"},
  {"powr", "1", "0", NULL, "1"}, {"powr", "1", "1e30", NULL, "1"},
  {"powr", "1", "-1e-142", NULL, "1"},
  {"powr", "0", "2", NULL, "0"}, {"powr", "-0", "2", NULL, "0"},
  {"powr", "0", "-2", NULL, "inf"}, {"powr", "-0", "-2", NULL, "inf"},
  {"powr", "0", "inf", NULL, "0"}, {"powr", "0", "-inf", NULL, "inf"},
  {"powr", "inf", "2", NULL, "inf"}, {"powr", "inf", "-2", NULL, "0"},
  {"powr", "inf", "inf", NULL, "inf"}, {"powr", "inf", "-inf", NULL, "0"},
  {"powr", "2", "inf", NULL, "inf"}, {"powr", "2", "-inf", NULL, "0"},
  {"powr", "0.5", "inf", NULL, "0"}, {"powr", "0.5", "-inf", NULL, "inf"},
  {"powr", "0", "0", NULL, "nan"}, {"powr", "-0", "-0", NULL, "nan"},
  {"powr", "inf", "0", NULL, "nan"}, {"powr", "1", "inf", NULL, "nan"},
  {"powr", "1", "-inf", NULL, "nan"}, {"powr", "-1", "2", NULL, "nan"},
  {"powr", "-1e-142", "0", NULL, "nan"},
  {"powr", "-inf", "1", NULL, "nan"},
  {"powr", "nan", "0", NULL, "nan"}, {"powr", "-nan", "nan", NULL, "-nan"},
  {"powr", "1", "-nan", NULL, "-nan"}, {"powr", "-1", "nan", NULL, "nan"},
  {"powr", "2", "3", NULL, "8"}, {"powr", "2", "-3", NULL, "0.125"},
  {"powr", "4", "0.5", NULL, "2"}, {"powr", "6.25", "1.5", NULL, "15.625"},
  {"powr", "0.0016", "-0.25", NULL, "5"},
  {"powr", "1024", "0.1", NULL, "2"},
  {"powr", "1e10", "0.3", NULL, "1000"},
  {"powr", "3", "30", NULL, "205891132094649"},
  {"powr", "1e-142", "0.5", NULL, "1e-71"},
  /* both sides of the thresholds of overflow and of underflow */
  {"powr", "1e53", "2.4264605141901819", NULL, "4.0031996687737727e128"},
  {"powr", "1e53", "2.426460514190182", NULL, "inf"},
  {"powr", "1e13", "-10.946233076589537", NULL, "1e-142"},
  {"powr", "1e13", "-10.946233076589538", NULL, "0"},
  /* 0.471 unit in the last place below the exact value, which the
     wrong sign for TL[2] in log.c would put at 0.510 */
  {"powr", "0.63", "-127", NULL, "3.0461425239649894e25"},
  {"powr", "1e-142", "1", NULL, "1e-142"},
  {"powr", "4e128", "1", NULL, "4e128"},
  {"powr", "0.1", "142", NULL, "1e-142"},
  {"powr", "0.1", "143", NULL, "0"},
  {"powr", "10", "128", NULL, "1e128"},
  {"powr", "10", "128.7", NULL, "inf"},
  {"powr", "1e128", "1.01", NULL, "inf"},
  {"powr", "1e-142", "-1", NULL, "inf"},
  {"powr", "2", "0.5", NULL, "1.414213562373095"},
  {"powr", "0.3", "0.7", NULL, "0.4305116202499342"},
  {"powr", "123456.789", "-2.5", NULL, "1.8672933780337504e-13"},
  {"powr", "1.2", "1000", NULL, "1.517910089172302e79"},
  {"powr", "1.2", "4004", NULL, "inf"}, {"powr", "0.5", "5000", NULL, "0"},
  {"powr", "1.0001", "4004", NULL, "1.4923916708936241"},
  {"powr", "1.0000000000000001", "1e16", NULL, "2.7182818284590451"},
  {"powr", "0.9999999999999999", "1e16", NULL, "0.3678794411714423"},
  {"powr", "1.0000000000000001", "4e18", NULL, "inf"},
  /* compatibility.c: pow, C's, beside powr: 1 for a zero y and
     for x = 1, even beside a NaN, and for x = -1 and an infinite y;
     the sign of a negative x, -0 and -inf included, for an odd y,
     NaN for a y that is no integer when x is finite and nonzero */
  {"pow", "-2", "3", NULL, "-8"}, {"pow", "-2", "-3", NULL, "-0.125"},
  {"pow", "-2", "2", NULL, "4"}, {"pow", "-2", "0.5", NULL, "nan"},
  {"pow", "-1e-142", "1e-142", NULL, "nan"},
  {"pow", "-10", "127", NULL, "-1e127"},
  {"pow", "-1.5", "1e17", NULL, "inf"},
  {"pow", "-0.5", "9007199254740993", NULL, "-0"},
  {"pow", "-nan", "0", NULL, "1"}, {"pow", "0", "-0", NULL, "1"},
  {"pow", "inf", "0", NULL, "1"}, {"pow", "1", "nan", NULL, "1"},
  {"pow", "1", "-inf", NULL, "1"}, {"pow", "-1", "inf", NULL, "1"},
  {"pow", "-1", "-inf", NULL, "1"}, {"pow", "-1", "nan", NULL, "nan"},
  {"pow", "-1", "1e30", NULL, "1"}, {"pow", "-1", "3", NULL, "-1"},
  {"pow", "-0", "-3", NULL, "-inf"}, {"pow", "-0", "-2", NULL, "inf"},
  {"pow", "-0", "3", NULL, "-0"}, {"pow", "-0", "0.5", NULL, "0"},
  {"pow", "-0", "-inf", NULL, "inf"}, {"pow", "-0", "inf", NULL, "0"},
  {"pow", "0", "-3", NULL, "inf"},
  {"pow", "-inf", "-3", NULL, "-0"}, {"pow", "-inf", "3", NULL, "-inf"},
  {"pow", "-inf", "-2", NULL, "0"}, {"pow", "-inf", "0.5", NULL, "inf"},
  {"pow", "-0.5", "inf", NULL, "0"}, {"pow", "-2", "-inf", NULL, "0"},
  {"pow", "-2", "inf", NULL, "inf"},
  {"pow", "-nan", "2", NULL, "-nan"}, {"pow", "-2", "-nan", NULL, "-nan"},
  {"pow", "2", "-nan", NULL, "-nan"},
  {"pow", "6.25", "1.5", NULL, "15.625"},
  /* fmod: the remainder of the quotient truncated, of the sign of x,
     exact, after a remainder of the other sign, a tie included */
  {"fmod", "5", "3", NULL, "2"}, {"fmod", "-5", "3", NULL, "-2"},
  {"fmod", "5", "-3", NULL, "2"}, {"fmod", "-5", "-3", NULL, "-2"},
  {"fmod", "7", "2", NULL, "1"}, {"fmod", "4.5", "3", NULL, "1.5"},
  {"fmod", "5.5", "1.5", NULL, "1"}, {"fmod", "-6", "3", NULL, "-0"},
  {"fmod", "6", "-3", NULL, "0"}, {"fmod", "-0", "3", NULL, "-0"},
  {"fmod", "1e128", "3", NULL, "1"}, {"fmod", "1e128", "7", NULL, "2"},
  {"fmod", "1e-142", "3e-142", NULL, "1e-142"},
  {"fmod", "5", "inf", NULL, "5"}, {"fmod", "-5", "-inf", NULL, "-5"},
  {"fmod", "inf", "3", NULL, "nan"}, {"fmod", "-inf", "3", NULL, "nan"},
  {"fmod", "5", "0", NULL, "nan"}, {"fmod", "-5", "-0", NULL, "nan"},
  {"fmod", "-nan", "3", NULL, "-nan"}, {"fmod", "3", "-nan", NULL, "-nan"},
  {"fmod", "inf", "-nan", NULL, "-nan"},
  /* ldexp, n as the second operand: exact products, a tie, products
     of 64 bits and more, both ways, and the ends of the range */
  {"ldexp", "3", "4", NULL, "48"}, {"ldexp", "-3", "-4", NULL, "-0.1875"},
  {"ldexp", "0", "1000", NULL, "0"}, {"ldexp", "-0", "-5", NULL, "-0"},
  {"ldexp", "-inf", "-5", NULL, "-inf"},
  {"ldexp", "-nan", "3", NULL, "-nan"},
  {"ldexp", "4.0031996687737741", "-1", NULL, "2.001599834386887"},
  {"ldexp", "4.0031996687737741", "-3", NULL, "0.5003999585967218"},
  {"ldexp", "1", "64", NULL, "1.8446744073709552e19"},
  {"ldexp", "1", "300", NULL, "2.0370359763344861e90"},
  {"ldexp", "1", "-300", NULL, "4.909093465297727e-91"},
  {"ldexp", "3e-142", "600", NULL, "1.2448546706642979e39"},
  {"ldexp", "1e-142", "898", NULL, "2.113178124542661e128"},
  {"ldexp", "1e-142", "899", NULL, "inf"},
  {"ldexp", "-1e-142", "2147483647", NULL, "-inf"},
  {"ldexp", "40031996687737742e112", "-898", NULL, "2e-142"},
  {"ldexp", "40031996687737742e112", "-899", NULL, "1e-142"},
  {"ldexp", "40031996687737742e112", "-900", NULL, "0"},
  {"ldexp", "-1", "-2147483648", NULL, "-0"},
  {"ldexp", "1e-142", "1", NULL, "2e-142"},
  {"ldexp", "3e-142", "-1", NULL, "2e-142"},
  {"ldexp", "5e-142", "-1", NULL, "2e-142"},
  /* just above a tie, which only the bits that da_ldexp drops tell:
     the remainder of a division by 10^19, the low bits of a word,
     and the words below that one */
  {"ldexp", "1.9874823112618299e20", "74", NULL,
   "3.7542479407996645e42"},
  {"ldexp", "3.8888683750743665e-25", "-54", NULL,
   "2.1587556048720905e-41"},
  {"ldexp", "29380792916254409", "-389", NULL,
   "2.3302107361146665e-101"},
  /* nextafter: y when equal, the zeros included, and the first NaN */
  {"nextafter", "1", "2", NULL, "1.0000000000000001"},
  {"nextafter", "1", "-inf", NULL, "0.9999999999999999"},
  {"nextafter", "1", "1", NULL, "1"}, {"nextafter", "0", "-0", NULL, "-0"},
  {"nextafter", "-0", "1", NULL, "1e-142"},
  {"nextafter", "0", "-1", NULL, "-1e-142"},
  {"nextafter", "40031996687737742e112", "inf", NULL, "inf"},
  {"nextafter", "inf", "0", NULL, "40031996687737742e112"},
  {"nextafter", "-nan", "1", NULL, "-nan"},
  {"nextafter", "1", "-nan", NULL, "-nan"},
  /* cbrt */
  {"cbrt", "-27", NULL, NULL, "-3"}, {"cbrt", "-0", NULL, NULL, "-0"},
  {"cbrt", "-inf", NULL, NULL, "-inf"},
  {"cbrt", "2", NULL, NULL, "1.2599210498948732"},
  {"powr", "0.9999999999999999", "1e30", NULL, "0"},
  {"powr", "1.05", "1e-12", NULL, "1.0000000000000488"},
  {"powr", "2", "1e-30", NULL, "1"},
  /* the furthest found, 0.50305, 0.50099, 0.50097 and 0.50086 unit in
     the last place off, then the three furthest found before the
     polynomial of the logarithm was centred, 0.50220, 0.50211 and
     0.50207 off then, and the two of before the centring of y log10 x,
     all now the nearest */
  {"powr", "1.1258663721992297", "2497.7645031695606", NULL,
   "3.9996358606034189e128"},
  {"powr", "0.999999999999998", "1.3976446845704838e17", NULL,
   "4.0006003252708702e-122"},
  {"powr", "1.0000000000049958", "59273383502857.06", NULL,
   "4.0031333805222082e128"},
  {"powr", "1.0000000000000383", "-6877570572060604", NULL,
   "4.0001536960698312e-115"},
  {"powr", "0.999999999999079", "-321517887351316.48", NULL,
   "4.0031531875356063e128"},
  {"powr", "1.0000000000000353", "-8049130924151877", NULL,
   "3.9997421986501733e-124"},
  {"powr", "0.9999999999999515", "5288743702475105", NULL,
   "3.9966673257689739e-112"},
  {"powr", "1.076724925591957", "4003.1996687736978", NULL,
   "3.3250027901403303e128"},
  {"powr", "1.0696208865976358", "3647.0030250603213", NULL,
   "3.9943121373330571e106"},
  /* remainder: ties to even, signs, money, the four ways of an
     exponent gap (two decades lower, one lower, equal, higher), gaps
     over the whole range with subnormal divisors, special values */
  {"rem", "5", "2", NULL, "1"}, {"rem", "7", "2", NULL, "-1"},
  {"rem", "-7", "2", NULL, "1"}, {"rem", "7", "-2", NULL, "-1"},
  {"rem", "6", "2", NULL, "0"}, {"rem", "-6", "2", NULL, "-0"},
  {"rem", "2.5", "1", NULL, "0.5"}, {"rem", "3.5", "1", NULL, "-0.5"},
  /* a tie at the quotient 1/2, x one exponent below y */
  {"rem", "2.5", "5", NULL, "2.5"}, {"rem", "-2.5", "5", NULL, "-2.5"},
  {"rem", "2.5000000000000001", "5", NULL, "-2.4999999999999999"},
  {"rem", "12.35", "0.05", NULL, "0"},
  {"rem", "12.37", "0.05", NULL, "0.02"},
  {"rem", "12.38", "0.05", NULL, "-0.02"},
  {"rem", "0.1", "0.03", NULL, "0.01"},
  {"rem", "1", "300", NULL, "1"}, {"rem", "3.9", "4.1", NULL, "-0.2"},
  {"rem", "1", "3", NULL, "1"}, {"rem", "2", "3", NULL, "-1"},
  {"rem", "180", "360", NULL, "180"},
  {"rem", "540", "360", NULL, "-180"},
  {"rem", "-540", "360", NULL, "180"},
  {"rem", "1e128", "360", NULL, "-80"},
  {"rem", "1e128", "7e-142", NULL, "1e-142"},
  {"rem", "40031996687737742e112", "3e-142", NULL, "-1e-142"},
  {"rem", "1", "3e-142", NULL, "1e-142"},
  {"rem", "1e-142", "2e-142", NULL, "1e-142"},
  {"rem", "3e-142", "2e-142", NULL, "-1e-142"},
  {"rem", "-0", "3", NULL, "-0"}, {"rem", "0", "0", NULL, "nan"},
  {"rem", "1", "0", NULL, "nan"}, {"rem", "inf", "1", NULL, "nan"},
  {"rem", "-1", "inf", NULL, "-1"}, {"rem", "inf", "inf", NULL, "nan"},
  /* results next to a midpoint: the exact value of each is within
     0.033 unit in the last place of the middle of two values. A
     directed search found them as the results the furthest from
     their exact value, before the constants of the sine, of ten to
     the x and of the logarithm were centred on their truncations:
     the nearest value is now returned, but by the tangent, 0.518
     unit off, still its furthest known. */
  {"sin", "20.000002326099886", NULL, NULL, "0.34202018147540508"},
  {"cos", "69.99985387402882", NULL, NULL, "0.3420225398971834"},
  {"tan", "88.56894477291725", NULL, NULL, "40.029108327406578"},
  {"exp10", "1.5987025164455447", NULL, NULL, "39.69195738858039"},
  {"log10", "1.0000092103453737", NULL, NULL, "3.9999837516334096e-6"},
  /* the furthest found of the sine and the cosine since, 0.50396 and
     0.50394 unit in the last place off, and of the arcsine, the
     arccosine and the arctangent, 0.50474, 0.50498 and 0.50351 off */
  {"sin", "8.506801566365325", NULL, NULL, "0.14792681589137195"},
  {"cos", "81.49319846235657", NULL, NULL, "0.14792681539559537"},
  {"asin", "-0.06920440490005753", NULL, NULL, "-3.9682921569271604"},
  {"acos", "0.9975625374023649", NULL, NULL, "4.0012424210264019"},
  {"atan2", "3.177170939598876e-6", "4.646365843129711", NULL,
   "3.9178681097565805e-5"},
  /* the furthest found of log10(1 + x), 0.500005 unit in the last
     place off: the exact value is 0.0000049 above the midpoint; and
     that of (1 + x)^n, 0.533 off before ten to the x shared its
     kernel with ten to the x less one, now the nearest */
  {"log10p1", "-0.0726479652231704", NULL, NULL, "-0.032755370776268166"},
  /* the same for the logarithm, next to 1 the log10(1 + x) of x - 1,
     the furthest found of the logarithm too, and the four next,
     0.5000048 unit in the last place off */
  {"log10", "0.9273520347768296", NULL, NULL, "-0.032755370776268166"},
  {"log10", "0.9262807200503043", NULL, NULL, "-0.033257375420612572"},
  {"log10", "0.9276850661918896", NULL, NULL, "-0.032599434587887539"},
  {"log10", "1.0792782853847583", NULL, NULL, "0.033133439330202477"},
  {"log10", "0.9227548609202185", NULL, NULL, "-0.034913658334670462"},
  {"compound", "0.14137206964754852", "-2114", NULL,
   "3.9702054456360776e-122"},
  /* the furthest found of ten to the x, of ten to the x less one and
     of (1 + x)^n with their shared kernel, 0.50049, 0.50211 and
     0.50674 unit in the last place off: the exact values are that
     much beyond the midpoint, on the other side of the result; and
     the furthest of ten to the x found before, 0.50034 off */
  {"exp10", "115.59558453641468", NULL, NULL,
   "3.9408012877830121e115"},
  {"exp10m1", "-0.016188810788167496", NULL, NULL,
   "-0.036589912771653346"},
  {"compound", "0.11202826290621188", "2420", NULL,
   "3.98379628264673e111"},
  {"exp10", "0.6024072520298856", NULL, NULL, "4.0031996683151447"},
  /* the furthest found of the n-th root, 0.50049 unit in the last
     place off, and the furthest found before, in the top 1% of a
     decade, 0.50044 off, and on random arguments, 0.50035 off */
  {"rootn", "1.6333302192279144e124", "-3", NULL,
   "3.9413227568102449e-42"},
  {"rootn", "2.5077143052276479e-84", "-1", NULL,
   "3.9876950811955469e83"},
  {"rootn", "2.4980018419706297e50", "-1", NULL,
   "4.0031996101776994e-51"},
  /* the furthest found of (1 + x)^(1/n) - 1, 0.50209 unit in the
     last place off, and the furthest with a positive result, 0.50204
     off */
  {"rootnm1", "-0.07171053626029002", "2", NULL,
   "-0.03652220381593122"},
  {"rootnm1", "0.16042616477914324", "4", NULL,
   "0.037897290338125023"},
  /* the furthest of (1 + x)^n found before, 0.50693, 0.50497 and
     0.50486 off then, now the nearest */
  {"compound", "0.12618549665288234", "-2391", NULL,
   "3.98710069798792e-124"},
  {"compound", "3.1346178646754917e-6", "94467153", NULL,
   "4.0031013872718991e128"},
  {"compound", "0.159404", "772", NULL, "3.8838393448358032e49"},
  /* the furthest found of the functions of hyperbolic.c, which round
     several times: 3.25005, 1.53673, 2.51265, 1.89846, 5.99170 and
     1.70843 units in the last place off */
  {"sinh", "10.597433572076314", NULL, NULL, "20015.983150251541"},
  {"cosh", "2.0637443799539239", NULL, NULL, "4.0011903995100554"},
  {"tanh", "0.04005299160434968", NULL, NULL, "0.040031587107168973"},
  {"asinh", "20.50382078030046", NULL, NULL, "3.7143525614408221"},
  {"acosh", "1.0000000801035229", NULL, NULL,
   "0.00040025872090579359"},
  {"atanh", "0.9730501007934201", NULL, NULL, "2.1466781707863834"},
};

static da apply(const char *op, da x, da y, da z) {
  switch (op[0]) {
  case '+': return da_add(x, y);
  case '-': return da_sub(x, y);
  case '*': return da_mul(x, y);
  case '/': return da_div(x, y);
  case 'f': return op[2] == 'o' ? da_fmod(x, y) : da_fma(x, y, z);
  case 'h': return da_half(x);
  case 'm': return da_muldiv(x, y, z);
  case 'a': return op[1] == 'b' ? da_abs(x)
                 : op[4] == 'h' ? (op[1] == 's' ? da_asinh(x)
                                   : op[1] == 'c' ? da_acosh(x)
                                   : da_atanh(x))
                 : op[1] == 't' ? da_atan2d(x, y)
                 : op[1] == 's' ? da_asind(x) : da_acosd(x);
  case 'c': return op[1] == 'b' ? da_cbrt(x)
                 : op[2] == 'p' ? da_copysign(x, y)
                 : op[2] == 'm' ? da_compound(x, (int32_t)int64_of_da(
                                    y, 0, DA_TIES_TO_EVEN))
                 : op[3] ? da_cosh(x) : da_cosd(x);
  case 'd': return op[1] == 'o' ? da_down_360ths(x, (int)int64_of_da(
                                    y, 0, DA_TIES_TO_EVEN))
                 : da_degrees_of_radians(x);
  case 'e': return !op[3] ? da_exp(x) : op[3] == 'm' ? da_expm1(x)
                 : op[5] == 'm' ? da_exp10m1(x) : da_exp10(x);
  case 'l': return op[1] == 'd' ? da_ldexp(x, (int)int64_of_da(
                                    y, 0, DA_TIES_TO_EVEN))
                 : op[1] == 'n' ? da_ln_of_log10(x)
                 : !op[3] ? da_log(x) : op[4] == 'p' ? da_log1p(x)
                 : op[5] == 'p' ? da_log10p1(x) : da_log10(x);
  case 'n': return op[2] == 'x' ? da_nextafter(x, y) : da_neg(x);
  case 'p': return op[1] == 'r' ? da_pred(x)
                 : op[3] ? da_powr(x, y) : da_pow(x, y);
  case 'r': return op[1] == 'a' ? da_radians_of_degrees(x)
                 : op[1] == 'o' ? (op[5] ? da_rootnm1 : da_rootn)(
                                    x, (int32_t)int64_of_da(
                                    y, 0, DA_TIES_TO_EVEN))
                 : da_remainder(x, y);
  case 't': return op[1] == 'w' ? da_twice(x)
                 : op[3] ? da_tanh(x) : da_tand(x);
  case 'u': return da_up_40ths(x, (int)int64_of_da(
                                    y, 0, DA_TIES_TO_EVEN));
  default: return op[1] == 'q' ? da_sqrt(x)
                : op[1] == 'u' ? da_succ(x)
                : op[1] == 'c' ? (op[5] == 'u' ? da_scaleup
                                  : da_scaledown)(x, (int)int64_of_da(
                                    y, 0, DA_TIES_TO_EVEN))
                : op[3] ? da_sinh(x) : da_sind(x);
  }
}

static void test_cases(void) {
  char what[200];
  for (unsigned i = 0; i < sizeof cases / sizeof *cases; i++) {
    const char *y = cases[i].y ? cases[i].y : "";
    const char *z = cases[i].z ? cases[i].z : "";
    snprintf(what, sizeof what, "%s %s %s %s", cases[i].op, cases[i].x,
             y, z);
    da x = val(cases[i].x), want = val(cases[i].want);
    expect(what, apply(cases[i].op, x, val(y), val(z)), want);
    /* da_sincosd must return the same sine and the same cosine */
    if (!strcmp(cases[i].op, "sin")) expect(what, da_sincosd(x).sin, want);
    if (!strcmp(cases[i].op, "cos")) expect(what, da_sincosd(x).cos, want);
  }
}

/* ---- quantize ---- */

/* the modes, short */
#define EVEN DA_TIES_TO_EVEN
#define TAWAY DA_TIES_TO_AWAY
#define ZERO DA_TOWARD_ZERO
#define POS DA_TOWARD_POSITIVE
#define NEG DA_TOWARD_NEGATIVE
#define AWAY DA_AWAY_FROM_ZERO

static const struct {
  const char *x; int e, mode; const char *want;
} quantized[] = {
  {"2.5", 0, EVEN, "2"},
  {"3.5", 0, EVEN, "4"},
  {"-2.5", 0, EVEN, "-2"},
  {"1.005", -2, EVEN, "1"},
  {"1.015", -2, EVEN, "1.02"},
  {"123.456", -2, EVEN, "123.46"},
  {"123.456", 2, EVEN, "100"},
  {"0.4", 0, EVEN, "0"},
  {"-0.5", 0, EVEN, "-0"},
  {"0.5", 0, EVEN, "0"},
  {"1.5", 0, EVEN, "2"},
  {"1e20", -2, EVEN, "1e20"},
  {"1e20", -200, EVEN, "1e20"},
  {"inf", 0, EVEN, "inf"},
  {"-inf", 3, EVEN, "-inf"},
  {"nan", 5, EVEN, "nan"},
  {"40031996687737742e112", 130, EVEN, "0"},
  {"40031996687737742e112", 120, EVEN, "inf"},
  {"40031996687737742e112", 112, EVEN, "40031996687737742e112"},
  {"40031996687737742e112", 113, EVEN, "40031996687737740e112"},
  {"1e-142", -142, EVEN, "1e-142"},
  {"1e-142", -141, EVEN, "0"},
  {"5e-142", -141, EVEN, "0"},
  {"15e-142", -141, EVEN, "2e-141"},
  {"4003199668773775", 1, EVEN, "4003199668773780"},
  {"4003199668773775", 0, EVEN, "4003199668773775"},
  {"2.5", 0, TAWAY, "3"},
  {"-2.5", 0, TAWAY, "-3"},
  {"2.4", 0, TAWAY, "2"},
  {"-0.5", 0, TAWAY, "-1"},
  {"1.005", -2, TAWAY, "1.01"},
  {"2.9", 0, ZERO, "2"},
  {"-2.9", 0, ZERO, "-2"},
  {"-0.5", 0, ZERO, "-0"},
  {"2.1", 0, POS, "3"},
  {"-2.9", 0, POS, "-2"},
  {"-0.5", 0, POS, "-0"},
  {"0.5", 0, POS, "1"},
  {"1e-142", -141, POS, "1e-141"},
  {"2.9", 0, NEG, "2"},
  {"-2.1", 0, NEG, "-3"},
  {"0.5", 0, NEG, "0"},
  {"2.1", 0, AWAY, "3"},
  {"-2.1", 0, AWAY, "-3"},
  {"2", 0, AWAY, "2"},
  {"0", 5, AWAY, "0"},
  {"-0", 5, POS, "-0"},
  {"1e-100", 3, AWAY, "1000"},
  {"-1e-100", 128, AWAY, "-1e128"},
  {"1e-100", 129, AWAY, "inf"},
  {"-1e-100", E_MAX, AWAY, "-inf"},
  {"1e-100", 3, POS, "1000"},
  {"1e-100", 3, NEG, "0"},
  {"-1e-100", 3, NEG, "-1000"},
  {"40031996687737742e112", 113, POS, "inf"},
  {"40031996687737742e112", 113, NEG, "40031996687737740e112"},
  {"-40031996687737742e112", 113, ZERO, "-40031996687737740e112"},
  {"-40031996687737742e112", 113, AWAY, "-inf"},
  {"40031996687737742", 1, POS, "40031996687737750"},
  {"4003199668773775", 1, NEG, "4003199668773770"},
  {"4003199668773775e-141", -140, NEG, "4003199668773770e-141"},
  {"4003199668773775e-142", -141, NEG, "4003199668773770e-142"},
};

static void test_quantize(void) {
  char what[100];
  for (unsigned i = 0; i < sizeof quantized / sizeof *quantized; i++) {
    snprintf(what, sizeof what, "quantize %s %d mode %d", quantized[i].x,
             quantized[i].e, quantized[i].mode);
    expect(what, da_quantize(val(quantized[i].x), quantized[i].e,
                             quantized[i].mode),
           val(quantized[i].want));
  }
}

/* ---- int64_of_da, with the inexact flag of each case ---- */

static const struct {
  const char *x; int e, mode; int64_t want; int inexact;
} converted[] = {
  {"2.5", 0, EVEN, 2, 1}, {"3.5", 0, EVEN, 4, 1}, {"-2.5", 0, EVEN, -2, 1},
  {"-2.5", 0, TAWAY, -3, 1}, {"0.5", 0, TAWAY, 1, 1},
  {"0.5", 0, EVEN, 0, 1}, {"2.9", 0, ZERO, 2, 1}, {"-2.9", 0, ZERO, -2, 1},
  {"2.1", 0, POS, 3, 1}, {"-2.1", 0, POS, -2, 1}, {"-2.1", 0, NEG, -3, 1},
  {"2.1", 0, AWAY, 3, 1}, {"-2.1", 0, AWAY, -3, 1}, {"7", 0, AWAY, 7, 0},
  /* cents */
  {"19.99", -2, EVEN, 1999, 0}, {"-19.99", -2, AWAY, -1999, 0},
  {"123.456", -2, EVEN, 12346, 1}, {"1.005", -2, EVEN, 100, 1},
  {"1.005", -2, TAWAY, 101, 1},
  /* hundreds */
  {"123.456", 2, EVEN, 1, 1}, {"150", 2, EVEN, 2, 1},
  {"250", 2, EVEN, 2, 1}, {"200", 2, EVEN, 2, 0},
  /* 10^e beyond twice the significand, or far beyond */
  {"40031996687737742", 16, EVEN, 4, 1},
  {"40031996687737742", 17, EVEN, 0, 1},
  {"40031996687737742", 17, AWAY, 1, 1},
  {"40031996687737742", 20, POS, 1, 1},
  {"-40031996687737742", 20, POS, 0, 1},
  {"40031996687737742e112", 128, EVEN, 4, 1},
  {"40031996687737742e112", E_MAX, AWAY, 1, 1},
  {"1e-100", 0, EVEN, 0, 1}, {"1e-100", 0, AWAY, 1, 1},
  {"-1e-100", 0, AWAY, -1, 1}, {"-1e-100", E_MAX, NEG, -1, 1},
  /* subnormals, and the multiplication by up to 10^19 */
  {"1e-142", -142, EVEN, 1, 0},
  {"-1e-142", -160, EVEN, -1000000000000000000, 0},
  {"1", -18, EVEN, 1000000000000000000, 0},
  {"1", -19, EVEN, INT64_MAX, 1}, {"-1", -19, EVEN, INT64_MIN, 1},
  {"1e-142", -E_MAX, EVEN, INT64_MAX, 1},
  /* the ends of int64_t: the largest da below 2^63 and the next one */
  {"9223372036854775000", 0, EVEN, INT64_C(9223372036854775000), 0},
  {"-9223372036854775000", 0, EVEN, -INT64_C(9223372036854775000), 0},
  {"9223372036854776000", 0, ZERO, INT64_MAX, 1},
  {"-9223372036854776000", 0, ZERO, INT64_MIN, 1},
  {"9223372036854775807", 0, EVEN, INT64_MAX, 1},
  {"9223372036854775", -3, EVEN, INT64_C(9223372036854775000), 0},
  {"9223372036854776", -3, EVEN, INT64_MAX, 1},
  {"1e20", 0, EVEN, INT64_MAX, 1},
  /* zeros and special values */
  {"0", 0, EVEN, 0, 0}, {"-0", -5, AWAY, 0, 0}, {"0", -E_MAX, AWAY, 0, 0},
  {"nan", 0, EVEN, -INT64_MAX, 1}, {"-nan", 3, AWAY, -INT64_MAX, 1},
  {"inf", 0, EVEN, INT64_MAX, 1}, {"-inf", 0, EVEN, INT64_MIN, 1},
};

static void test_int64_of_da(int arith) {
  char what[100];
  for (unsigned i = 0; i < sizeof converted / sizeof *converted; i++) {
    snprintf(what, sizeof what, "int64_of_da %s %d mode %d",
             converted[i].x, converted[i].e, converted[i].mode);
    checks++;
    da_inexact = 0;
    int64_t got = int64_of_da(val(converted[i].x), converted[i].e,
                              converted[i].mode);
    int flag = arith && converted[i].inexact;
    if (got == converted[i].want && da_inexact == flag) continue;
    failures++;
    printf("FAIL %s: %" PRId64 ", want %" PRId64
           ", inexact flag %d, want %d\n", what, got, converted[i].want,
           da_inexact, flag);
  }
  /* the three exceptional results, then their neighbours and 0 */
  static const int64_t ns[] = {INT64_MAX, INT64_MIN, -INT64_MAX,
                               INT64_MAX - 1, INT64_MIN + 2, 0};
  for (unsigned i = 0; i < sizeof ns / sizeof *ns; i++) {
    checks++;
    if (DA_INT64_EXCEPTIONAL(ns[i]) == (i < 3)) continue;
    failures++;
    printf("FAIL DA_INT64_EXCEPTIONAL(%" PRId64 ")\n", ns[i]);
  }
}

/* ---- int64_and_exp_of_da, da_ilogb and da_of_int64_and_exp: the
   significand keeping its trailing zeros, at both ends of a decade
   and in the subnormals, the logB of each, 15 or 16 above the exponent
   of a normal, and the special values. da_of_int64_and_exp gives each
   x back, but -0 as +0 and NaN as +-inf. ---- */

static const struct {
  const char *x; int64_t m; int e, logb;
} decomposed[] = {
  {"1", 10000000000000000, -16, 0}, {"-1", -10000000000000000, -16, 0},
  {"5", 5000000000000000, -15, 0}, {"4", 40000000000000000, -16, 0},
  {"999", 9990000000000000, -13, 2}, {"0.001", 10000000000000000, -19, -3},
  {"4003199668773775", 4003199668773775, 0, 15},
  {"9999999999999999", 9999999999999999, 0, 15},
  {"10000000000000000", 10000000000000000, 0, 16},
  {"40031996687737742", 40031996687737742, 0, 16},
  {"-40031996687737742e112", -40031996687737742, 112, 128},
  {"4003199668773775e-142", 4003199668773775, -142, -127},
  {"4003199668773774e-142", 4003199668773774, -142, -127},
  {"1e-142", 1, -142, -142}, {"-123e-142", -123, -142, -140},
  {"999e-142", 999, -142, -140}, {"1000e-142", 1000, -142, -139},
  {"0", 0, -142, INT_MIN}, {"-0", 0, -142, INT_MIN},
  {"inf", 4003199668773775, 113, INT_MAX},
  {"-inf", -4003199668773775, 113, INT_MAX},
  {"nan", 4003199668773776, 113, -INT_MAX},
  {"-nan", -4003199668773776, 113, -INT_MAX},
};

/* rounding, ties, overflow and underflow with the sign of m */
static const struct {
  int64_t m; int e; const char *want; int inexact;
} composed[] = {
  {-7, 0, "-7", 0}, {-25, -3, "-0.025", 0}, {0, E_MAX, "0", 0},
  {INT64_MIN, 0, "-9223372036854776000", 1},
  {INT64_MAX, -3, "9223372036854776", 1},
  {-100079991719344365, 0, "-100079991719344360", 1},
  {-100079991719344375, 0, "-100079991719344380", 1},
  {-4, 128, "-4e128", 0}, {-5, 128, "-inf", 1}, {-1, E_MAX, "-inf", 1},
  {-1, -142, "-1e-142", 0}, {-5, -143, "-0", 1}, {-6, -143, "-1e-142", 1},
  {-15, -143, "-2e-142", 1}, {7, -E_MAX, "0", 1},
};

static void test_int64_and_exp(int arith) {
  char what[100];
  for (unsigned i = 0; i < sizeof decomposed / sizeof *decomposed; i++) {
    const char *s = decomposed[i].x;
    da x = val(s);
    checks++;
    da_inexact = 0;
    da_int64_and_exp p = int64_and_exp_of_da(x);
    int flag = da_inexact;
    int logb = da_ilogb(x);
    int logb_flag = arith && (logb == INT_MIN || logb == INT_MAX
                              || logb == -INT_MAX);
    if (p.m != decomposed[i].m || p.e != decomposed[i].e || flag
        || logb != decomposed[i].logb || da_inexact != logb_flag) {
      failures++;
      printf("FAIL int64_and_exp_of_da and da_ilogb of %s: %" PRId64
             " %d, logb %d, inexact flags %d %d, want %" PRId64
             " %d, logb %d, inexact flags 0 %d\n", s, p.m, p.e, logb,
             flag, da_inexact, decomposed[i].m, decomposed[i].e,
             decomposed[i].logb, logb_flag);
    }
    uint64_t pos = x.r & ~SIGN;
    checks++;
    if (DA_INT64_AND_EXP_EXCEPTIONAL(p) != (pos >= INF)) {
      failures++;
      printf("FAIL DA_INT64_AND_EXP_EXCEPTIONAL of %s\n", s);
    }
    da back = pos == 0 ? (da){0}
            : pos > INF ? (da){INF | (x.r & SIGN)} : x;
    snprintf(what, sizeof what, "da_of_int64_and_exp back to %s", s);
    da_inexact = 0;
    expect(what, da_of_int64_and_exp(p.m, p.e), back);
    expect_flag(what, arith && pos >= INF);
  }
  for (unsigned i = 0; i < sizeof composed / sizeof *composed; i++) {
    snprintf(what, sizeof what, "da_of_int64_and_exp %" PRId64 " %d",
             composed[i].m, composed[i].e);
    da_inexact = 0;
    expect(what, da_of_int64_and_exp(composed[i].m, composed[i].e),
           val(composed[i].want));
    expect_flag(what, arith && composed[i].inexact);
  }
}

/* ---- mul_int64: x * y * 10^e, with the inexact flag of each case: the
   product by an integer, the signs of zero, y being a positive zero when
   0, the special values, ties inside a decade and at its top, the
   conversions between radians and degrees, the ends of y, overflow,
   subnormal results and underflow ---- */

static const struct {
  const char *x; int64_t y; int e; const char *want; int inexact;
} multiplied[] = {
  {"1", 3, 0, "3", 0}, {"0.1", 3, 0, "0.3", 0},
  {"-1.5", 7, 2, "-1050", 0}, {"1.5", -7, -2, "-0.105", 0},
  {"-1.5", -7, 0, "10.5", 0},
  {"0", -5, 0, "-0", 0}, {"-0", -5, 0, "0", 0}, {"-0", 5, 3, "-0", 0},
  {"-3", 0, 0, "-0", 0}, {"3", 0, 5, "0", 0}, {"0", 0, 0, "0", 0},
  {"inf", -2, 0, "-inf", 0}, {"-inf", INT64_MIN, -E_MAX, "inf", 0},
  {"inf", 0, 0, "nan", 0}, {"-inf", 0, 7, "nan", 0},
  {"nan", 0, 0, "nan", 0},
  {"20015998343868871", 5, 0, "100079991719344360", 1},
  {"20015998343868873", 5, 0, "100079991719344360", 1},
  {"20015998343868873", 2, 0, "40031996687737742", 1},
  {"20015998343868871", 2, 0, "40031996687737742", 0},
  {"3.1415926535897932", 5729577951308232088, -17, "180", 1},
  {"0.5235987755982989", 5729577951308232088, -17,
   "30.000000000000002", 1},
  {"180", 1745329251994329577, -20, "3.1415926535897932", 1},
  {"90", 1745329251994329577, -20, "1.5707963267948966", 1},
  {"1", INT64_MIN, 0, "-9223372036854776000", 1},
  {"1e-142", INT64_MAX, 0, "9223372036854776e-139", 1},
  {"40031996687737742", INT64_MIN, 0, "-36922999882914330e19", 1},
  {"1e128", 4, 0, "4e128", 0}, {"1e128", 5, 0, "inf", 1},
  {"1", 40031996687737746, 112, "40031996687737742e112", 1},
  {"1", 40031996687737747, 112, "inf", 1},
  {"-1e-142", 1, E_MAX, "-inf", 1},
  {"1e-10", 1, -132, "1e-142", 0}, {"1e-10", 1, -133, "0", 1},
  {"7", 1, -142, "7e-142", 0}, {"7", -1, -143, "-1e-142", 1},
  {"1e-142", 5, -1, "0", 1}, {"1e-142", 6, -1, "1e-142", 1},
  {"1e-142", 15, -1, "2e-142", 1},
  {"4003199668773775e-142", 9, -1, "3602879701896398e-142", 1},
  {"1e-142", 123456789012345678, -17, "1e-142", 1},
  {"1e128", -1, -E_MAX, "-0", 1},
};

static void test_mul_int64(void) {
  char what[100];
  for (unsigned i = 0; i < sizeof multiplied / sizeof *multiplied; i++) {
    snprintf(what, sizeof what, "mul_int64 %s %" PRId64 " %d",
             multiplied[i].x, multiplied[i].y, multiplied[i].e);
    expect(what, da_mul_int64(val(multiplied[i].x), multiplied[i].y,
                              multiplied[i].e),
           val(multiplied[i].want));
  }
}

/* ---- comparisons: -0 equals +0 numerically and precedes it in the total
   order; NaNs are unordered numerically and at the ends of the total order
   ---- */

static const struct { const char *x, *y; int cmp, total; } ordered[] = {
  {"1", "2", -1, -1}, {"2", "1", 1, 1}, {"1", "1", 0, 0},
  {"0", "-0", 0, 1}, {"-0", "0", 0, -1}, {"-1", "-2", 1, 1},
  {"-inf", "inf", -1, -1},
  {"inf", "inf", 0, 0}, {"1e-142", "0", 1, 1}, {"-1e-142", "-0", -1, -1},
  {"nan", "1", DA_UNORDERED, 1}, {"1", "nan", DA_UNORDERED, -1},
  {"nan", "nan", DA_UNORDERED, 0}, {"nan", "inf", DA_UNORDERED, 1},
  {"-nan", "-inf", DA_UNORDERED, -1}, {"-nan", "nan", DA_UNORDERED, -1},
  {"40031996687737742e112", "inf", -1, -1},
};

static void test_ordering(void) {
  char what[100];
  for (unsigned i = 0; i < sizeof ordered / sizeof *ordered; i++) {
    da x = val(ordered[i].x), y = val(ordered[i].y);
    snprintf(what, sizeof what, "compare %s %s", ordered[i].x,
             ordered[i].y);
    expect(what, (da){(uint64_t)da_compare(x, y)},
           (da){(uint64_t)ordered[i].cmp});
    snprintf(what, sizeof what, "total_order %s %s", ordered[i].x,
             ordered[i].y);
    expect(what, (da){(uint64_t)da_total_order(x, y)},
           (da){(uint64_t)ordered[i].total});
    if (ordered[i].cmp == DA_UNORDERED) continue;
    /* without NaN, minimum and maximum follow the total order */
    snprintf(what, sizeof what, "min %s %s", ordered[i].x, ordered[i].y);
    expect(what, da_min(x, y), ordered[i].total < 0 ? x : y);
    snprintf(what, sizeof what, "max %s %s", ordered[i].x, ordered[i].y);
    expect(what, da_max(x, y), ordered[i].total < 0 ? y : x);
  }
  /* NaNs of different payloads: the total order follows the
     representation, reversed on the negative side */
  da a = {NAN_R + 5}, b = {NAN_R + 9};
  expect("total_order nan payloads", (da){(uint64_t)da_total_order(a, b)},
         (da){(uint64_t)-1});
  expect("total_order -nan payloads",
         (da){(uint64_t)da_total_order(da_neg(a), da_neg(b))}, (da){1});
  /* minimum and maximum return the first NaN operand, of either sign,
     even against an infinity */
  da one = val("1");
  expect("min nan nan", da_min(a, da_neg(b)), a);
  expect("max -nan nan", da_max(da_neg(b), a), da_neg(b));
  expect("min -inf nan", da_min((da){DA_R_MINUS_INFINITY}, b), b);
  expect("max inf -nan", da_max((da){INF}, da_neg(a)), da_neg(a));
  expect("min nan 1", da_min(a, one), a);
  expect("max 1 -nan", da_max(one, da_neg(b)), da_neg(b));
}

/* ---- NaN propagation: the first NaN operand is returned unchanged,
   payload and sign included; an invalid operation on non-NaN operands
   gives DA_R_NAN ---- */

static void test_nan(void) {
  da a = {NAN_R + 5}, b = {(NAN_R + 9) | SIGN}, one = val("1");
  expect("add nan first", da_add(a, b), a);
  expect("add nan second", da_add(b, a), b);
  expect("add nan with number", da_add(one, b), b);
  expect("sub nan first", da_sub(a, b), a);
  expect("sub nan second", da_sub(b, a), b);
  expect("sub nan with number", da_sub(one, b), b);
  expect("sub number with nan", da_sub(b, one), b);
  expect("mul nan first", da_mul(a, b), a);
  expect("mul nan second", da_mul(b, a), b);
  expect("div nan first", da_div(a, b), a);
  expect("div nan second", da_div(one, b), b);
  expect("sqrt nan", da_sqrt(b), b);
  expect("fma nan x", da_fma(a, one, b), a);
  expect("fma nan y", da_fma(one, a, b), a);
  expect("fma nan z", da_fma(one, one, b), b);
  expect("fma nan z after inf*0", da_fma((da){DA_R_INFINITY}, (da){0}, b),
         b);
  expect("fma nan z after 0*inf", da_fma((da){0}, (da){DA_R_INFINITY}, b),
         b);
  expect("fma nan z after inf", da_fma((da){DA_R_INFINITY}, one, b), b);
  expect("fma nan x before inf*nan", da_fma(a, (da){DA_R_INFINITY}, b), a);
  expect("fma nan y before inf*nan", da_fma((da){DA_R_INFINITY}, a, b), a);
  expect("fma inf*0", da_fma((da){DA_R_INFINITY}, (da){0}, one),
         (da){DA_R_NAN});
  expect("muldiv nan x", da_muldiv(a, b, b), a);
  expect("muldiv nan y", da_muldiv(one, a, b), a);
  expect("muldiv nan z", da_muldiv(one, one, b), b);
  expect("muldiv nan z after 0*inf",
         da_muldiv((da){0}, (da){DA_R_INFINITY}, b), b);
  expect("muldiv nan x before 0/0", da_muldiv(a, (da){0}, (da){0}), a);
  expect("remainder nan first", da_remainder(a, b), a);
  expect("remainder nan second", da_remainder(one, b), b);
  expect("remainder nan by 0", da_remainder(b, (da){0}), b);
  expect("remainder inf by nan", da_remainder((da){DA_R_INFINITY}, b), b);
  expect("quantize nan", da_quantize(b, 3, AWAY), b);
  expect("mul_int64 nan", da_mul_int64(b, -3, 2), b);
  expect("mul_int64 nan by 0", da_mul_int64(a, 0, 0), a);
  expect("succ nan", da_succ(b), b);
  expect("neg nan", da_neg(b), (da){b.r ^ SIGN});
  expect("abs nan", da_abs(b), (da){b.r ^ SIGN});
  expect("copysign nan", da_copysign(a, b), (da){a.r | SIGN});
  expect("copysign to nan", da_copysign(b, a), (da){b.r ^ SIGN});
}

/* ---- the accumulator: specials, zeros, the exits at their edges,
   and the inexact flag. Some cases set the fields as acc.c lays
   them out: the sign at bit 63, E + 284 in bits 1 to 30, the sticky
   bit at bit 0. ---- */

static da_acc acc_raw(uint64_t hi, uint64_t lo, int e, int s) {
  return (da_acc){{lo, hi}, (uint64_t)(e + 284) << 1 | (uint64_t)s};
}

/* the three words of an accumulator, m being compared even where the
   ex of an infinity or NaN makes it ignored */
static void expect_acc(const char *what, const da_acc *got,
                       da_acc want) {
  checks++;
  if (got->m[0] == want.m[0] && got->m[1] == want.m[1]
      && got->ex == want.ex)
    return;
  failures++;
  printf("FAIL %s\n", what);
  printf("   got m = 0x%016" PRIx64 "%016" PRIx64 ", ex = 0x%016"
         PRIx64 "\n", got->m[1], got->m[0], got->ex);
  printf("  want m = 0x%016" PRIx64 "%016" PRIx64 ", ex = 0x%016"
         PRIx64 "\n", want.m[1], want.m[0], want.ex);
}

static void test_acc(int arith) {
  da a = {NAN_R + 5}, b = {(NAN_R + 9) | SIGN}, one = val("1");
  da inf = {DA_R_INFINITY}, minf = {DA_R_MINUS_INFINITY};
  da_acc r = {0}, p;
  expect("acc +0", da_of_acc(&r), (da){0});
  expect("acc sqrt +0", da_acc_sqrt(&r), (da){0});
  da_acc_mul(&r, (da){SIGN}, one);
  da_acc_add_da(&r, (da){SIGN});
  expect("acc -0 + -0", da_of_acc(&r), (da){SIGN});
  expect("acc sqrt -0", da_acc_sqrt(&r), (da){SIGN});
  da_acc_add_da(&r, (da){0});
  expect("acc -0 + +0", da_of_acc(&r), (da){0});
  /* da_acc_set_da keeps -0, a NaN's payload and sign, and the
     infinities */
  da_acc_set_da(&r, (da){SIGN});
  expect("acc set -0", da_of_acc(&r), (da){SIGN});
  expect("acc set -0 sqrt", da_acc_sqrt(&r), (da){SIGN});
  da_acc_add_da(&r, (da){SIGN});
  expect("acc set -0 + -0", da_of_acc(&r), (da){SIGN});
  da_acc_set_da(&r, b);
  expect("acc set nan", da_of_acc(&r), b);
  da_acc_set_da(&r, minf);
  expect("acc set -inf", da_of_acc(&r), minf);
  da_acc_add_da(&r, val("1E100"));
  expect("acc set -inf + 1e100", da_of_acc(&r), minf);
  da_acc_mul(&r, val("-3"), val("7"));
  da_acc_add_da(&r, val("21"));
  expect("acc -21 + 21", da_of_acc(&r), (da){0});
  da_acc_add_da(&r, val("-2"));
  expect("acc sqrt -2", da_acc_sqrt(&r), (da){DA_R_NAN});
  r = (da_acc){{0}, 0};
  da_acc_add_da(&r, a);
  da_acc_add_da(&r, b);
  expect("acc nan first", da_of_acc(&r), a);
  da_acc_mul(&r, one, b);
  da_acc_mul(&p, a, one);
  da_acc_add(&r, &p);
  expect("acc nan of r first", da_of_acc(&r), b);
  expect("acc sqrt nan", da_acc_sqrt(&r), b);
  da_acc_mul(&r, inf, (da){0});
  da_acc_add_da(&r, b);
  expect("acc inf * 0 before nan", da_of_acc(&r), (da){DA_R_NAN});
  da_acc_mul(&r, inf, val("-2"));
  expect("acc inf * -2", da_of_acc(&r), minf);
  expect("acc sqrt -inf", da_acc_sqrt(&r), (da){DA_R_NAN});
  da_acc_add_da(&r, val("1E100"));
  expect("acc -inf + 1e100", da_of_acc(&r), minf);
  da_acc_add_da(&r, inf);
  expect("acc -inf + inf", da_of_acc(&r), (da){DA_R_NAN});
  da_acc_mul(&r, val("1E100"), val("1E100"));
  da_acc_add_da(&r, inf);
  expect("acc 1e200 + inf", da_acc_sqrt(&r), inf);
  da_acc_mul(&r, val("1E100"), val("1E100"));
  expect("acc 1e200", da_of_acc(&r), inf);
  expect("acc sqrt 1e200", da_acc_sqrt(&r), val("1E100"));
  /* da_acc_mul_int64: m the product of the significands, at E = e_x
     + e, the field from 0 to 538 */
  da_acc_mul_int64(&r, val("-3"), 7, 2);
  p = acc_raw(0, 21 * UINT64_C(10000000000000000), -14, 0);
  p.ex |= SIGN;
  expect_acc("acc mul_int64 -3 7 2", &r, p);
  da_acc_mul_int64(&r, one, INT64_MIN, -5);
  p = acc_raw(UINT64_C(5000000000000000), 0, -21, 0);
  p.ex |= SIGN;
  expect_acc("acc mul_int64 1 INT64_MIN -5", &r, p);
  da_acc_mul_int64(&r, (da){1 | SIGN}, INT64_MAX, -142);
  p = acc_raw(0, INT64_MAX, -284, 0);
  p.ex |= SIGN;
  expect_acc("acc mul_int64 -subnormal INT64_MAX -142", &r, p);
  expect("acc mul_int64 -subnormal INT64_MAX -142 rounded",
         da_of_acc(&r), (da){SIGN});
  da_acc_mul_int64(&r, (da){DA_R_MAX}, -1, 142);
  p = acc_raw(0, DA_DECADE_HI, 254, 0);
  p.ex |= SIGN;
  expect_acc("acc mul_int64 max -1 142", &r, p);
  expect("acc mul_int64 max -1 142 rounded", da_of_acc(&r), minf);
  /* zero products: the sign of x, flipped by a negative y, 0 like +0 */
  da_acc_mul_int64(&r, (da){0}, -3, 4);
  p = acc_raw(0, 0, -138, 0);
  p.ex |= SIGN;
  expect_acc("acc mul_int64 +0 -3", &r, p);
  da_acc_mul_int64(&r, (da){SIGN}, -3, 4);
  expect("acc mul_int64 -0 -3", da_of_acc(&r), (da){0});
  da_acc_mul_int64(&r, (da){SIGN}, 0, 4);
  expect("acc mul_int64 -0 0", da_of_acc(&r), (da){SIGN});
  da_acc_mul_int64(&r, val("-5"), 0, 4);
  expect("acc mul_int64 -5 0", da_of_acc(&r), (da){SIGN});
  /* the infinities and NaN in ex, through da_mul_int64 */
  da_acc_mul_int64(&r, inf, 0, 0);
  expect("acc mul_int64 inf 0", (da){r.ex}, (da){DA_R_NAN});
  da_acc_mul_int64(&r, inf, -2, -142);
  expect("acc mul_int64 inf -2", (da){r.ex}, minf);
  da_acc_mul_int64(&r, minf, INT64_MIN, 142);
  expect("acc mul_int64 -inf INT64_MIN", (da){r.ex}, inf);
  da_acc_mul_int64(&r, b, -7, 3);
  expect("acc mul_int64 nan", (da){r.ex}, b);
  /* hypotenuses and fma, exact */
  da_inexact = 0;
  da_acc_mul(&r, val("3"), val("3"));
  da_acc_mul(&p, val("-4"), val("-4"));
  da_acc_add(&r, &p);
  expect("acc hypot 3 4", da_acc_sqrt(&r), val("5"));
  da_acc_mul(&p, val("12"), val("12"));
  da_acc_add(&r, &p);
  expect("acc hypot 3 4 12", da_acc_sqrt(&r), val("13"));
  da_acc_add(&r, &r);
  expect("acc 2 * 169", da_of_acc(&r), val("338"));
  expect_flag("acc exact", 0);
  /* a cancellation down to m = 0 with s set: below one unit of
     10^-38, taken as one unit by da_acc_sqrt */
  da_inexact = 0;
  da_acc_mul(&r, one, one);
  da_acc_add_da(&r, val("1E-100"));
  da_acc_mul(&p, val("-1"), one);
  da_acc_add(&r, &p);
  expect("acc 1 + 1e-100 - 1", da_of_acc(&r), val("1E-38"));
  expect("acc sqrt 1 + 1e-100 - 1", da_acc_sqrt(&r), val("1E-19"));
  expect_flag("acc 1 + 1e-100 - 1", arith);
  /* M shifted beyond (2^64 - 1)^2, whose root is 2^64 - 1 all the
     same */
  da_inexact = 0;
  r = acc_raw(UINT64_C(0x3fffffffffffffff), UINT64_MAX, 0, 0);
  expect("acc sqrt 2^126 - 1", da_acc_sqrt(&r),
         val("9.2233720368547758E18"));
  r = acc_raw(UINT64_C(0x0fffffffffffffff), UINT64_MAX, 0, 0);
  expect("acc sqrt 2^124 - 1", da_acc_sqrt(&r),
         val("4.6116860184273879E18"));
  r = acc_raw(UINT64_C(0x03ffffffffffffff), UINT64_MAX, 0, 0);
  expect("acc sqrt 2^122 - 1", da_acc_sqrt(&r),
         val("2.3058430092136940E18"));
  expect_flag("acc sqrt 2^122 - 1", arith);
  /* 10^40 + 10^-10 - 10^-10: exact, but the digits dropped by the
     first addition leave the accumulator marked inexact */
  da_inexact = 0;
  r = (da_acc){{0}, 0};
  da_acc_add_da(&r, val("1E40"));
  da_acc_add_da(&r, val("1E-10"));
  da_acc_add_da(&r, val("-1E-10"));
  expect("acc 1e40 + 1e-10 - 1e-10", da_of_acc(&r), val("1E40"));
  expect_flag("acc 1e40 + 1e-10 - 1e-10", arith);
  /* da_acc_set_da replaces m, high word included, and the sticky
     bit: exact again */
  da_inexact = 0;
  da_acc_set_da(&r, val("7E-130"));
  expect("acc set over inexact", da_of_acc(&r), val("7E-130"));
  da_acc_add_da(&r, val("-3E-130"));
  expect("acc set over inexact - 3e-130", da_of_acc(&r),
         val("4E-130"));
  expect_flag("acc set over inexact", 0);
  /* amounts in cents, exact */
  da_inexact = 0;
  r = (da_acc){{0}, 0};
  da_acc_add_da(&r, val("1512365.00"));
  da_acc_mul(&p, val("5.11"), val("6.55957"));
  da_acc_add(&r, &p);
  da_acc_add_da(&r, val("-0.01"));
  expect("acc amounts", da_of_acc(&r), val("1512398.5094027"));
  expect_flag("acc amounts", 0);
  /* a carry: 2^128 + d is divided by 10, any remainder going into the
     sticky bit, 2^128 being 6 modulo 10 */
  for (int d = 0; d < 10; d++) {
    r = acc_raw(SIGN, 0, 0, 0);
    p = acc_raw(SIGN, (uint64_t)d, 0, 0);
    da_acc_add(&r, &p);
    expect_acc("acc carry", &r,
               acc_raw(UINT64_MAX / 10,
                       UINT64_C(0x9999999999999999) + (d >= 4), 1,
                       d != 4));
  }
  /* E reaching 2^30 - 284 overflows */
  da_inexact = 0;
  r = acc_raw(UINT64_MAX, UINT64_MAX, (1 << 30) - 285, 0);
  da_acc_add(&r, &r);
  expect("acc overflow of E", da_of_acc(&r), inf);
  expect_flag("acc overflow of E", arith);
  r = acc_raw(UINT64_MAX, UINT64_MAX, (1 << 30) - 286, 1);
  r.ex |= SIGN;
  da_acc_add(&r, &r);
  expect("acc below the overflow of E", da_of_acc(&r), minf);
  expect("acc sqrt below the overflow of E", da_acc_sqrt(&r),
         (da){DA_R_NAN});
  /* da_hypot: an infinity wins over a NaN, -0 squares to +0 */
  expect("hypot -inf nan", da_hypot(minf, b), inf);
  expect("hypot nan inf", da_hypot(a, inf), inf);
  expect("hypot nan nan", da_hypot(a, b), a);
  expect("hypot 1 nan", da_hypot(one, b), b);
  expect("hypot -0 -0", da_hypot((da){SIGN}, (da){SIGN}), (da){0});
  expect("hypot -3 0", da_hypot(val("-3"), (da){0}), val("3"));
  da_inexact = 0;
  expect("hypot 5 -12", da_hypot(val("5"), val("-12")), val("13"));
  expect_flag("hypot 5 -12", 0);
  /* squares beyond the largest da, a result within range */
  expect("hypot 1e120 1e120", da_hypot(val("1E120"), val("1E120")),
         val("1.4142135623730950E120"));
  expect_flag("hypot 1e120 1e120", arith);
  /* da_hypot3: the same specials in every position, the first NaN
     kept, and exact results whatever the largest */
  expect("hypot3 nan nan -inf", da_hypot3(a, b, minf), inf);
  expect("hypot3 nan inf nan", da_hypot3(a, inf, b), inf);
  expect("hypot3 inf 1 nan", da_hypot3(inf, one, b), inf);
  expect("hypot3 1 nan nan", da_hypot3(one, b, a), b);
  expect("hypot3 nan 1 nan", da_hypot3(a, one, b), a);
  expect("hypot3 -0 -0 -0",
         da_hypot3((da){SIGN}, (da){SIGN}, (da){SIGN}), (da){0});
  da_inexact = 0;
  expect("hypot3 2 -3 6", da_hypot3(val("2"), val("-3"), val("6")),
         val("7"));
  expect("hypot3 -8 1 4", da_hypot3(val("-8"), val("1"), val("4")),
         val("9"));
  expect("hypot3 0 -12 5", da_hypot3((da){0}, val("-12"), val("5")),
         val("13"));
  expect_flag("hypot3 exact", 0);
  expect("hypot3 1e120 1e120 1e120",
         da_hypot3(val("1E120"), val("1E120"), val("1E120")),
         val("1.7320508075688773E120"));
  expect_flag("hypot3 1e120 1e120 1e120", arith);
  /* sums of squares just above (n + 1/2)^2, by 1e-8 at most, where
     two fractions meet if the largest square is added first, which
     then rounds down to n */
  expect("hypot3 1e16 above a midpoint",
         da_hypot3(val("1E16"), val("70710678.80427860"),
                   val("70710677.43303090")),
         val("10000000000000001"));
  expect("hypot3 1e16 + 1 above a midpoint",
         da_hypot3(val("70710677.60584556"), val("70710678.63146395"),
                   val("10000000000000001")),
         val("10000000000000002"));
}

/* ---- the sine, the cosine and the tangent in radians, with the
   results MPFR rounds correctly, and the inexact flag, raised unless
   x is a zero, an infinity or NaN ---- */

static const struct { const char *op, *x, *want; } radian_cases[] = {
  {"sin", "0", "0"}, {"cos", "0", "1"}, {"tan", "0", "0"},
  {"sin", "-0", "-0"}, {"cos", "-0", "1"}, {"tan", "-0", "-0"},
  {"sin", "inf", "nan"}, {"cos", "-inf", "nan"}, {"tan", "inf", "nan"},
  /* the smallest subnormal and the smallest normal value */
  {"sin", "-1e-142", "-1e-142"}, {"cos", "1e-142", "1"},
  {"tan", "1e-142", "1e-142"},
  {"sin", "4.003199668773775e-127", "4.003199668773775e-127"},
  {"tan", "-4.003199668773775e-127", "-4.003199668773775e-127"},
  /* θ taken as 0 below 4e-11, and the first value above */
  {"sin", "3.9e-11", "3.9e-11"}, {"tan", "-3.9e-11", "-3.9e-11"},
  {"sin", "-4e-11", "-4e-11"}, {"cos", "4e-11", "1"},
  {"tan", "4e-11", "4e-11"},
  /* the tangent above the top of the decade of x */
  {"sin", "4.0031996687737742e-8", "4.0031996687737731e-8"},
  {"cos", "4.0031996687737742e-8", "0.9999999999999992"},
  {"tan", "-4.0031996687737742e-8", "-4.003199668773776e-8"},
  {"sin", "0.040031996687737742", "0.040021305259958753"},
  {"cos", "0.040031996687737742", "0.9991988266232548"},
  {"tan", "0.040031996687737742", "0.04005339497365991"},
  {"tan", "0.04003199668773775", "0.04005339497365992"},
  {"sin", "0.01", "0.009999833334166665"},
  {"cos", "0.01", "0.9999500004166653"},
  {"tan", "0.01", "0.010000333346667206"},
  /* the largest x below 0.07 */
  {"sin", "-0.06999999999999999", "-0.06994284733753275"},
  {"cos", "-0.06999999999999999", "0.9975510002532796"},
  {"tan", "0.06999999999999999", "0.0701145578720027"},
  /* case T from 0.07, 4.01 degrees, on */
  {"sin", "0.07", "0.06994284733753276"},
  {"cos", "0.07", "0.9975510002532796"},
  {"tan", "-0.07", "-0.07011455787200271"},
  /* pi/4 and its neighbours */
  {"sin", "0.7853981633974482", "0.7071067811865474"},
  {"cos", "0.7853981633974482", "0.7071067811865476"},
  {"tan", "0.7853981633974482", "0.9999999999999998"},
  {"sin", "0.7853981633974483", "0.7071067811865475"},
  {"cos", "0.7853981633974483", "0.7071067811865475"},
  {"tan", "0.7853981633974483", "1"},
  {"sin", "0.7853981633974484", "0.7071067811865476"},
  {"cos", "0.7853981633974484", "0.7071067811865475"},
  {"tan", "0.7853981633974484", "1.0000000000000002"},
  /* each fold, x = 90 q + r degrees: q mod 4 0 to 3, r >= 0 then
     r < 0 */
  {"sin", "0.5", "0.479425538604203"},
  {"cos", "0.5", "0.8775825618903727"},
  {"tan", "0.5", "0.5463024898437905"},
  {"sin", "6", "-0.27941549819892587"},
  {"cos", "6", "0.960170286650366"},
  {"tan", "6", "-0.29100619138474916"},
  {"sin", "2", "0.9092974268256817"},
  {"cos", "2", "-0.4161468365471424"},
  {"tan", "-2", "2.185039863261519"},
  {"sin", "1", "0.8414709848078965"},
  {"cos", "1", "0.5403023058681397"},
  {"tan", "1", "1.5574077246549022"},
  {"sin", "3.5", "-0.35078322768961985"},
  {"cos", "3.5", "-0.9364566872907963"},
  {"tan", "3.5", "0.37458564015859467"},
  {"sin", "3", "0.14112000805986722"},
  {"cos", "3", "-0.9899924966004455"},
  {"tan", "3", "-0.14254654307427781"},
  {"sin", "5", "-0.9589242746631385"},
  {"cos", "5", "0.28366218546322626"},
  {"tan", "5", "-3.3805150062465856"},
  {"sin", "-4.5", "0.9775301176650971"},
  {"cos", "4.5", "-0.21079579943077971"},
  {"tan", "4.5", "4.637332054551184"},
  /* large arguments */
  {"sin", "1e22", "-0.8522008497671888"},
  {"cos", "1e22", "0.5232147853951389"},
  {"tan", "1e22", "-1.6287782256068989"},
  {"sin", "-1e100", "0.37237612366127669"},
  {"cos", "-1e100", "-0.9280819050746553"},
  {"tan", "-1e100", "-0.4012319619908144"},
  /* case N, below 4.0032 degrees from a multiple of 90: next to pi/2,
     the cotangent then, pi, 3 pi/2 and 2 pi */
  {"sin", "1.5707963267948966", "1"},
  {"cos", "1.5707963267948966", "1.9231321691639751e-17"},
  {"tan", "1.5707963267948966", "51998506188720270"},
  {"cos", "1.5707963267948967", "-8.076867830836025e-17"},
  {"tan", "1.5707963267948967", "-12381037067143532"},
  {"tan", "1.5707963267948965", "8387057912401871"},
  {"sin", "3.1415926535897932", "3.8462643383279503e-17"},
  {"cos", "3.1415926535897932", "-1"},
  {"tan", "3.1415926535897932", "-3.8462643383279503e-17"},
  {"sin", "3.1415926535897933", "-6.15373566167205e-17"},
  {"tan", "3.1415926535897931", "-1.384626433832795e-16"},
  {"cos", "4.71238898038469", "1.4230603492508075e-16"},
  {"tan", "4.71238898038469", "-7027108868056550"},
  {"cos", "4.712388980384689", "-8.576939650749193e-16"},
  {"tan", "4.712388980384689", "1165917029523054.1"},
  {"sin", "6.283185307179586", "-4.76925286766559e-16"},
  {"tan", "6.283185307179587", "5.23074713233441e-16"},
  /* θ not 0, r from 1e-13 to 2.4 degrees */
  {"cos", "1.5707963", "2.6794896619231318e-8"},
  {"tan", "1.5707963", "37320539.586716541"},
  {"sin", "3.14159265359", "-2.0676153735661672e-13"},
  {"sin", "-6.2831853", "7.179586476925287e-9"},
  {"sin", "355", "-3.0144353359488449e-5"},
  {"tan", "355", "3.0144353373184265e-5"},
  {"sin", "-103993", "1.912933577842375e-5"},
  {"sin", "1.6", "0.9995736030415052"},
  {"cos", "1.6", "-0.029199522301288726"},
  {"tan", "1.6", "-34.232532735557417"},
  {"sin", "3.1", "0.04158066243329058"},
  {"tan", "3.1", "-0.04161665458563599"},
  {"cos", "-1.5", "0.07073720166770291"},
  {"tan", "-1.5", "-14.101419947171719"},
  {"tan", "11", "-225.95084645419514"},
  /* closest approaches, r 1.8e-17 to 1.1e-16 degree */
  {"sin", "34313236956574075e80", "-1"},
  {"cos", "34313236956574075e80", "-3.1857824551406416e-19"},
  {"tan", "34313236956574075e80", "3.1389462842523356e18"},
  {"sin", "6862647391314815e81", "6.371564910281283e-19"},
  {"tan", "6862647391314815e81", "-6.371564910281283e-19"},
  {"sin", "27440869351310767e-11", "-3.488400685261574e-18"},
  {"cos", "36485106647049996e9", "-1.8340785525644824e-18"},
  {"tan", "36485106647049996e9", "-5.452329174242618e17"},
  {"cos", "32986722862692829e-15", "3.8577555244347803e-18"},
  {"tan", "32986722862692829e-15", "2.5921808514460365e17"},
  /* the furthest found of the sine, the cosine and the tangent in
     radians, 0.50722, 0.50714 and 0.51471 unit in the last place
     off: the exact values are that much beyond the midpoint */
  {"sin", "15.856435074849448", "-0.14792692542649028"},
  {"cos", "73.9759012868492", "0.14792902268464183"},
  {"tan", "124.33770093273113", "-4.00319069593531"},
};

static da radian(const char *op, da x) {
  return op[0] == 's' ? da_sin(x) : op[0] == 'c' ? da_cos(x)
                                                : da_tan(x);
}

static void test_radians(int arith) {
  char what[200];
  for (size_t i = 0; i < sizeof radian_cases / sizeof *radian_cases;
       i++) {
    snprintf(what, sizeof what, "%s %s radians", radian_cases[i].op,
             radian_cases[i].x);
    da x = val(radian_cases[i].x);
    da_inexact = 0;
    expect(what, radian(radian_cases[i].op, x),
           val(radian_cases[i].want));
    uint64_t pos = x.r & ~SIGN;
    expect_flag(what, arith && pos != 0 && pos < INF);
  }
  /* NaN is returned as it is, payload and sign included */
  da a = {NAN_R + 5}, b = {(NAN_R + 9) | SIGN};
  const char *ops[] = {"sin", "cos", "tan"};
  for (int k = 0; k < 3; k++) {
    snprintf(what, sizeof what, "%s nan radians", ops[k]);
    da_inexact = 0;
    expect(what, radian(ops[k], a), a);
    expect(what, radian(ops[k], b), b);
    expect_flag(what, 0);
  }
  /* the medium range: the results of the full range below
     DECADE_LO 10^-13, the largest x below it included, and NaN from
     it on, without the flag */
  static const char *const meds[] = {
    "0", "-1e-142", "0.07", "-1.5707963267948966",
    "-400.31996687737742", "400.3199668773775", "1e100", "-inf"};
  da (*const med[])(da) = {da_sin_medrange, da_cos_medrange,
                           da_tan_medrange};
  for (int k = 0; k < 3; k++)
    for (size_t i = 0; i < sizeof meds / sizeof *meds; i++) {
      snprintf(what, sizeof what, "%s_medrange %s", ops[k], meds[i]);
      da x = val(meds[i]);
      uint64_t pos = x.r & ~SIGN;
      int below = pos < val("400.3199668773775").r;
      da want = below ? radian(ops[k], x) : (da){NAN_R};
      da_inexact = 0;
      expect(what, med[k](x), want);
      expect_flag(what, arith && below && pos != 0);
    }
  for (int k = 0; k < 3; k++) {
    snprintf(what, sizeof what, "%s_medrange nan", ops[k]);
    da_inexact = 0;
    expect(what, med[k](a), a);
    expect(what, med[k](b), b);
    expect_flag(what, 0);
  }
}

/* ---- the arctangent, the arcsine and the arccosine in radians, with
   the results MPFR rounds correctly, and the inexact flag, raised
   unless the result is a zero that the arguments give exactly: the
   cases of da_atan2d, with π/4, π/2, 3π/4 and π rounded for 45, 90,
   135 and 180 degrees, 30 and 60 degrees inexact too ---- */

static const struct {
  const char *op, *x, *y, *want; int inexact;
} inverse_radian_cases[] = {
  {"atan2", "0", "1", "0", 0}, {"atan2", "-0", "1", "-0", 0},
  {"atan2", "0", "-1", "3.1415926535897932", 1},
  {"atan2", "-0", "-1", "-3.1415926535897932", 1},
  {"atan2", "0", "0", "0", 0}, {"atan2", "-0", "0", "-0", 0},
  {"atan2", "0", "-0", "3.1415926535897932", 1},
  {"atan2", "-0", "-0", "-3.1415926535897932", 1},
  {"atan2", "1", "0", "1.5707963267948966", 1},
  {"atan2", "-1", "-0", "-1.5707963267948966", 1},
  {"atan2", "inf", "inf", "0.7853981633974483", 1},
  {"atan2", "inf", "-inf", "2.3561944901923449", 1},
  {"atan2", "-inf", "inf", "-0.7853981633974483", 1},
  {"atan2", "-inf", "-inf", "-2.3561944901923449", 1},
  {"atan2", "1", "inf", "0", 0}, {"atan2", "-1", "inf", "-0", 0},
  {"atan2", "-1", "-inf", "-3.1415926535897932", 1},
  {"atan2", "inf", "-1", "1.5707963267948966", 1},
  {"atan2", "2", "2", "0.7853981633974483", 1},
  {"atan2", "-3", "3", "-0.7853981633974483", 1},
  {"atan2", "1e128", "-1e128", "2.3561944901923449", 1},
  {"atan2", "nan", "1", "nan", 0}, {"atan2", "1", "-nan", "-nan", 0},
  {"atan2", "-nan", "nan", "-nan", 0},
  {"atan2", "1", "2", "0.4636476090008061", 1},
  {"atan2", "2", "1", "1.1071487177940905", 1},
  {"atan2", "3", "-4", "2.4980915447965089", 1},
  {"atan2", "0.0703125", "1", "0.07019697107187052", 1},
  {"atan2", "1e-142", "3e-142", "0.32175055439664219", 1},
  {"atan2", "-1", "1e-5", "-1.570786326794897", 1},
  {"atan2", "1e-5", "-1", "3.1415826535897936", 1},
  {"atan2", "1e-20", "-1", "3.1415926535897932", 1},
  /* on either side of 0.40032 radian, 22.94 degrees */
  {"atan2", "0.4", "1", "0.38050637711236489", 1},
  {"atan2", "0.40032", "1", "0.38078220873774111", 1},
  {"atan2", "1", "0.40032", "1.1900141180571555", 1},
  /* subnormal results, the smallest normal one, and underflows */
  {"atan2", "1e-130", "1e10", "1e-140", 1},
  {"atan2", "5e-128", "3", "1.66666666666667e-128", 1},
  {"atan2", "-4.003199668773775e-127", "1.0000000000000001",
   "-4.003199668773775e-127", 1},
  {"atan2", "1e-142", "3", "0", 1},
  {"atan2", "1e-142", "1e128", "0", 1},
  {"atan2", "-1e-142", "1e128", "-0", 1},
  /* da_atan(x), da_atan2(x, 1) */
  {"atan", "0", NULL, "0", 0}, {"atan", "-0", NULL, "-0", 0},
  {"atan", "inf", NULL, "1.5707963267948966", 1},
  {"atan", "-inf", NULL, "-1.5707963267948966", 1},
  {"atan", "-nan", NULL, "-nan", 0},
  {"atan", "1", NULL, "0.7853981633974483", 1},
  {"atan", "-1", NULL, "-0.7853981633974483", 1},
  {"atan", "0.5", NULL, "0.4636476090008061", 1},
  {"atan", "10", NULL, "1.4711276743037346", 1},
  {"atan", "-1e20", NULL, "-1.5707963267948966", 1},
  {"atan", "0.01", NULL, "0.009999666686665238", 1},
  {"atan", "0.0703125", NULL, "0.07019697107187052", 1},
  {"atan", "1e-142", NULL, "1e-142", 1},
  {"asin", "0", NULL, "0", 0}, {"asin", "-0", NULL, "-0", 0},
  {"asin", "0.5", NULL, "0.5235987755982989", 1},
  {"asin", "-0.5", NULL, "-0.5235987755982989", 1},
  {"asin", "1", NULL, "1.5707963267948966", 1},
  {"asin", "-1", NULL, "-1.5707963267948966", 1},
  {"asin", "1.0000000000000002", NULL, "nan", 0},
  {"asin", "-inf", NULL, "nan", 0},
  {"asin", "-nan", NULL, "-nan", 0},
  {"asin", "0.25", NULL, "0.25268025514207865", 1},
  {"asin", "0.7071067811865476", NULL, "0.7853981633974484", 1},
  {"asin", "0.9999999999999999", NULL, "1.570796312652761", 1},
  {"asin", "-0.001", NULL, "-0.0010000001666667417", 1},
  {"asin", "1e-142", NULL, "1e-142", 1},
  {"acos", "0", NULL, "1.5707963267948966", 1},
  {"acos", "-0", NULL, "1.5707963267948966", 1},
  {"acos", "0.5", NULL, "1.0471975511965977", 1},
  {"acos", "-0.5", NULL, "2.0943951023931955", 1},
  {"acos", "1", NULL, "0", 0},
  {"acos", "-1", NULL, "3.1415926535897932", 1},
  {"acos", "2", NULL, "nan", 0},
  {"acos", "-0.3", NULL, "1.8754889808102941", 1},
  {"acos", "0.9", NULL, "0.4510268117962624", 1},
  {"acos", "0.9999999999999999", NULL, "1.4142135623730951e-8", 1},
  {"acos", "1e-20", NULL, "1.5707963267948966", 1},
  /* the furthest found of the arcsine, the arccosine and the
     arctangent in radians, 0.50468, 0.50572 and 0.50402 unit in the
     last place off */
  {"asin", "0.0039833178361544862", NULL, "0.0039833283699948701", 1},
  {"acos", "0.9999923351944822", NULL, "0.0039153072189447963", 1},
  {"atan2", "-1.5428488654156496e-28", "3.875058821547361e-20",
   "-3.9814850211733563e-9", 1},
};

static void test_inverse_radians(int arith) {
  char what[200];
  for (size_t i = 0; i < sizeof inverse_radian_cases
                         / sizeof *inverse_radian_cases; i++) {
    const char *op = inverse_radian_cases[i].op;
    const char *y = inverse_radian_cases[i].y;
    snprintf(what, sizeof what, "%s %s %s radians", op,
             inverse_radian_cases[i].x, y ? y : "");
    da x = val(inverse_radian_cases[i].x);
    da_inexact = 0;
    da got = op[1] == 's' ? da_asin(x) : op[1] == 'c' ? da_acos(x)
           : op[4] ? da_atan2(x, val(y)) : da_atan(x);
    expect(what, got, val(inverse_radian_cases[i].want));
    expect_flag(what, arith && inverse_radian_cases[i].inexact);
  }
}

/* ---- da_snprintf and da_asprintf: the conversions of printf on exact
   decimals, with ties to even, truncation and invalid specifications.
   ---- */

static const struct { const char *spec, *in, *out; } prints[] = {
  {"f", "1", "1.000000"}, {".2f", "0.125", "0.12"},
  {".2f", "0.375", "0.38"},
  {".0f", "0.5", "0"}, {".0f", "1.5", "2"}, {".0f", "2.5", "2"},
  {".0f", "-2.5", "-2"}, {".3f", "-0", "-0.000"}, {"+.1f", "0", "+0.0"},
  {" .1f", "0", " 0.0"}, {"#.0f", "5", "5."}, {".f", "0.5", "0"},
  {"8.2f", "3.14159", "    3.14"}, {"-8.2f|", NULL, NULL},
  {"-8.2f", "3.14159", "3.14    "}, {"08.2f", "-3.14159", "-0003.14"},
  {"-08.2f", "3.14159", "3.14    "}, {"+08.2f", "3.14159", "+0003.14"},
  {".20f", "1e-20", "0.00000000000000000001"},
  {".19f", "5e-20", "0.0000000000000000000"},
  {".19f", "15e-20", "0.0000000000000000002"},
  {"f", "4.0031996687737742E128",
   "400319966877377420000000000000000000000000000000000000000000000000"
   "000000000000000000000000000000000000000000000000000000000000000.00"
   "0000"},
  {".144f", "1E-142",
   "0.0000000000000000000000000000000000000000000000000000000000000000"
   "000000000000000000000000000000000000000000000000000000000000000000"
   "00000000000100"},
  {"e", "0", "0.000000e+00"}, {"E", "-0", "-0.000000E+00"},
  {"e", "1", "1.000000e+00"}, {".2e", "1.125", "1.12e+00"},
  {".2e", "1.135", "1.14e+00"}, {".2e", "9.995", "1.00e+01"},
  {".0e", "5", "5e+00"}, {"#.0e", "5", "5.e+00"},
  {".0e", "-9.5", "-1e+01"},
  {"e", "1E-142", "1.000000e-142"}, {".3E", "4.0031996687737742E128",
   "4.003E+128"}, {"12.3e", "123456", "   1.235e+05"},
  {"012.3e", "-123456", "-001.235e+05"}, {".16e", "40031996687737742E-7",
   "4.0031996687737742e+09"}, {".15e", "40031996687737742E-7",
   "4.003199668773774e+09"}, {".15e", "40031996687737745E-7",
   "4.003199668773774e+09"}, {".15e", "40031996687737755E-7",
   "4.003199668773776e+09"},
  {"g", "0", "0"}, {"#g", "0", "0.00000"}, {"g", "-0", "-0"},
  {"g", "1", "1"}, {"#g", "1", "1.00000"}, {"g", "100000", "100000"},
  {"g", "1000000", "1e+06"}, {"g", "999999.5", "1e+06"},
  {"g", "999999.4", "999999"}, {"g", "0.0001", "0.0001"},
  {"g", "0.00001", "1e-05"}, {"g", "0.000123456789", "0.000123457"},
  {"g", "1234567", "1.23457e+06"}, {"G", "1234567", "1.23457E+06"},
  {".3g", "9.995", "10"}, {".3g", "9.985", "9.98"},
  {".3g", "9.9851", "9.99"},
  {".0g", "123", "1e+02"}, {".1g", "0.000099", "0.0001"},
  {".1g", "0.00009", "9e-05"}, {"#.3g", "1.5", "1.50"},
  {".3g", "1.5", "1.5"},
  {".17g", "4.0031996687737742E128", "4.0031996687737742e+128"},
  {".20g", "4.0031996687737742E128", "4.0031996687737742e+128"},
  {"#.20g", "4.0031996687737742E128", "4.0031996687737742000e+128"},
  {"g", "1E-142", "1e-142"}, {"10g", "1E-142", "    1e-142"},
  {"-10g", "-1E-142", "-1e-142   "}, {"010g", "-1E-142", "-0001e-142"},
  {"f", "inf", "inf"}, {"F", "-inf", "-INF"}, {"+e", "inf", "+inf"},
  {" g", "inf", " inf"}, {"06f", "inf", "   inf"},
  {"-6G", "-inf", "-INF  "},
  {"f", "nan", "nan"}, {"E", "-nan", "-NAN"}, {"+g", "nan", "+nan"},
  {"#08.3g", "nan", "     nan"},
  /* precisions of g without # beyond 129, and outputs beyond INT_MAX */
  {".999999999999999999999999999999999999999999999999999999999999999g",
   "1", "1"},
  {".999999999999g", "1E128",
   "1000000000000000000000000000000000000000000000000000000000000000"
   "0000000000000000000000000000000000000000000000000000000000000000"
   "0"},
  {".999999999999g", "1.5E-5", "1.5e-05"},
  /* from a precision of 142 on, only zeros are appended */
  {".145f", "1E-142",
   "0.00000000000000000000000000000000000000000000000000000000000000"
   "0000000000000000000000000000000000000000000000000000000000000000"
   "0000000000000001000"},
  {"#.140g", "1E128",
   "1000000000000000000000000000000000000000000000000000000000000000"
   "0000000000000000000000000000000000000000000000000000000000000000"
   "0.00000000000"},
  {"#.999999999999g", "1", NULL}, {".2147483642e", "1", NULL},
  {".2147483646f", "0", NULL}, {"2147483648f", "1", NULL},
  {"99999999999999999999f", "1", NULL},
  /* not a specification */
  {"", "1", NULL}, {"%f", "1", NULL}, {"f ", "1", NULL}, {"5", "1", NULL},
  {"*f", "1", NULL}, {"lf", "1", NULL}, {"a", "1", NULL}, {"d", "1", NULL},
};

static void test_printing(void) {
  for (size_t i = 0; i < sizeof prints / sizeof *prints; i++) {
    const char *spec = prints[i].spec, *in = prints[i].in,
      *out = prints[i].out;
    if (!in) continue;
    da d = strtoda(in, NULL);
    char buf[256];
    if (out && (d.r & ~SIGN) < INF) { // .17G is da_to_string when finite
      char s[DA_STRING_SIZE];
      da_to_string(s, d);
      da_snprintf(buf, sizeof buf, ".17G", d);
      checks++;
      if (strcmp(s, buf)) {
        failures++;
        printf("FAIL to_string \"%s\" differs from .17G \"%s\"\n", s, buf);
      }
    }
    int n = da_snprintf(buf, sizeof buf, spec, d);
    char *s = NULL;
    int m = da_asprintf(&s, spec, d);
    checks++;
    if (!out ? n == -1 && m == -1
        : n == (int)strlen(out) && !strcmp(buf, out) && m == n
          && !strcmp(s, out)) {
      free(s);
      continue;
    }
    failures++;
    printf("FAIL \"%s\" of %s: want %s, snprintf %d \"%s\", asprintf %d "
           "\"%s\"\n", spec, in, out ? out : "an error", n, buf, m,
           m < 0 ? "" : s);
    free(s);
  }
  /* truncation: the length of the whole output is returned, size - 1
     characters are stored and terminated, and a size of 0 stores
     nothing */
  da pi = strtoda("3.14159", NULL);
  char buf[8] = "XXXXXXX";
  int n = da_snprintf(buf, 4, ".3f", pi);
  checks++;
  if (n != 5 || strcmp(buf, "3.1") || buf[4] != 'X') {
    failures++;
    printf("FAIL truncation to 4: %d \"%s\"\n", n, buf);
  }
  n = da_snprintf(buf, 0, ".3f", pi);
  checks++;
  if (n != 5 || buf[0] != '3') {
    failures++;
    printf("FAIL size 0: %d \"%s\"\n", n, buf);
  }
  n = da_snprintf(NULL, 0, "12.3e", pi);
  checks++;
  if (n != 12) {
    failures++;
    printf("FAIL NULL, 0: %d\n", n);
  }
  /* errors set errno and write nothing */
  strcpy(buf, "XXXXXXX");
  errno = 0;
  n = da_snprintf(buf, sizeof buf, "2147483648f", pi);
  checks++;
  if (n != -1 || errno != EOVERFLOW || strcmp(buf, "XXXXXXX")) {
    failures++;
    printf("FAIL too long: %d, errno %d, \"%s\"\n", n, errno, buf);
  }
  errno = 0;
  n = da_snprintf(buf, sizeof buf, "d", pi);
  checks++;
  if (n != -1 || errno != EINVAL || strcmp(buf, "XXXXXXX")) {
    failures++;
    printf("FAIL invalid: %d, errno %d, \"%s\"\n", n, errno, buf);
  }
}

/* ---- da_to_string: the canonical text of a value, its length, its bound,
   and its round trip through strtoda. ---- */

static const struct { const char *in, *out; } strings[] = {
  {"0", "0"}, {"-0", "-0"}, {"1", "1"}, {"-1", "-1"}, {"0.1", "0.1"},
  {"1000", "1000"}, {"1e16", "10000000000000000"}, {"1e17", "1E+17"},
  {"12345678901234567", "12345678901234567"},
  {"123456789012345678", "1.2345678901234568E+17"},
  {"123.456", "123.456"}, {"1234567.5", "1234567.5"}, {"0.0001", "0.0001"},
  {"0.000123", "0.000123"}, {"0.00001", "1E-05"}, {"2.5e-5", "2.5E-05"},
  {"1.5e20", "1.5E+20"}, {"1e100", "1E+100"}, {"1e-100", "1E-100"},
  {"1e-142", "1E-142"}, {"-1e-142", "-1E-142"},
  // the largest subnormal, and a rounding to the subnormal step of 1E-142
  {"4.003199668773774E-127", "4.003199668773774E-127"},
  {"4.0031996687737742E-142", "4E-142"},
  {"4.0031996687737742E128", "4.0031996687737742E+128"},
  /* the longest outputs: 24 and 23 characters */
  {"-4.0031996687737742E128", "-4.0031996687737742E+128"},
  {"-4.0031996687737742E-4", "-0.00040031996687737742"},
  {"inf", "inf"}, {"-inf", "-inf"}, {"nan", "NaN"}, {"-nan", "-NaN"},
};

static void test_to_string(void) {
  for (size_t i = 0; i < sizeof strings / sizeof *strings; i++) {
    const char *in = strings[i].in, *out = strings[i].out;
    da d = strtoda(in, NULL);
    char buf[DA_STRING_SIZE];
    int n = da_to_string(buf, d);
    char *end;
    da back = strtoda(buf, &end);
    checks++;
    if (!strcmp(buf, out) && n == (int)strlen(out) && n < DA_STRING_SIZE
        && back.r == d.r && !*end)
      continue;
    failures++;
    printf("FAIL to_string of %s: want %s, got %d \"%s\"\n", in, out, n,
           buf);
  }
}

/* With an argument, the lines that make check compares with cmp: the value
   of each of the strings above by da_print, or the text it should be. */
/* ---- the inexact flag: raised on every rounded result and on no other
   when the library was built with DA_INEXACT and, for da_snprintf,
   DA_INEXACT_PRINTF, and never touched otherwise. A probe for each
   macro tells which build this is. ---- */

static const struct {
  const char *op, *x, *y, *z; int inexact;
} flagged[] = {
  {"/", "1", "3", NULL, 1}, {"/", "1", "10", NULL, 0},
  {"/", "inf", "3", NULL, 0}, {"/", "1", "0", NULL, 0},
  {"/", "1e-142", "10", NULL, 1},
  {"+", "1", "3", NULL, 0}, {"+", "nan", "3", NULL, 0},
  {"+", "1", "1e-17", NULL, 1}, {"+", "1", "-1e-18", NULL, 1},
  {"+", "1e128", "0", NULL, 0}, {"+", "1e128", "-1", NULL, 1},
  {"+", "40031996687737742e112", "5e112", NULL, 1},
  {"*", "1e128", "1e128", NULL, 1}, {"*", "1e-142", "1e-142", NULL, 1},
  {"*", "1e-142", "1", NULL, 0}, {"*", "1e-142", "0.1", NULL, 1},
  {"*", "20015998343868871", "2", NULL, 0},
  {"*", "20015998343868873", "2", NULL, 1},
  {"*", "7", "1.1111111111111111", NULL, 1},
  {"sqrt", "4", NULL, NULL, 0}, {"sqrt", "2", NULL, NULL, 1},
  {"sqrt", "0.04", NULL, NULL, 0}, {"sqrt", "0.4", NULL, NULL, 1},
  {"sqrt", "-1", NULL, NULL, 0}, {"sqrt", "inf", NULL, NULL, 0},
  {"fma", "1", "3", "1", 0}, {"fma", "0.1", "0.1", "1e128", 1},
  {"fma", "7", "1.1111111111111111", "inf", 0},
  {"muldiv", "2", "3", "4", 0}, {"muldiv", "1", "1", "3", 1},
  {"muldiv", "4", "1.1111111111111111", "4", 0},
  {"muldiv", "1e100", "1e100", "1e100", 0},
  {"muldiv", "20015998343868873", "6", "3", 1},
  {"muldiv", "40031996687737742e112", "10", "1", 1},
  {"muldiv", "1e-142", "1", "2", 1}, {"muldiv", "2e-142", "1", "2", 0},
  {"muldiv", "1", "1", "0", 0}, {"muldiv", "inf", "1", "3", 0},
  {"neg", "0.1", NULL, NULL, 0}, {"succ", "1", NULL, NULL, 0},
  {"pred", "1", NULL, NULL, 0},
  {"sin", "0", NULL, NULL, 0}, {"sin", "30", NULL, NULL, 0},
  {"cos", "60", NULL, NULL, 0}, {"cos", "30", NULL, NULL, 1},
  {"cos", "90", NULL, NULL, 0}, {"sin", "1e-142", NULL, NULL, 1},
  {"cos", "1e-142", NULL, NULL, 1},
  {"tan", "0", NULL, NULL, 0}, {"tan", "45", NULL, NULL, 0},
  {"tan", "-135", NULL, NULL, 0}, {"tan", "90", NULL, NULL, 0},
  {"tan", "180", NULL, NULL, 0}, {"tan", "30", NULL, NULL, 1},
  {"tan", "44", NULL, NULL, 1}, {"tan", "1e-142", NULL, NULL, 1},
  {"exp10", "0", NULL, NULL, 0}, {"exp10", "-142", NULL, NULL, 0},
  {"exp10", "128", NULL, NULL, 0}, {"exp10", "0.5", NULL, NULL, 1},
  {"exp10", "1e-30", NULL, NULL, 1}, {"exp10", "-143", NULL, NULL, 1},
  {"exp10", "129", NULL, NULL, 1}, {"exp10", "inf", NULL, NULL, 0},
  {"exp10", "-inf", NULL, NULL, 0}, {"exp10", "nan", NULL, NULL, 0},
  {"exp", "0", NULL, NULL, 0}, {"exp", "-0", NULL, NULL, 0},
  {"exp", "1", NULL, NULL, 1}, {"exp", "1e-142", NULL, NULL, 1},
  {"exp", "1e-30", NULL, NULL, 1}, {"exp", "296.2", NULL, NULL, 1},
  {"exp", "-327.7", NULL, NULL, 1}, {"exp", "inf", NULL, NULL, 0},
  {"exp", "-inf", NULL, NULL, 0}, {"exp", "nan", NULL, NULL, 0},
  {"exp10m1", "0", NULL, NULL, 0}, {"exp10m1", "16", NULL, NULL, 0},
  {"exp10m1", "-16", NULL, NULL, 0}, {"exp10m1", "17", NULL, NULL, 1},
  {"exp10m1", "-17", NULL, NULL, 1}, {"exp10m1", "0.5", NULL, NULL, 1},
  {"exp10m1", "1e-142", NULL, NULL, 1},
  {"exp10m1", "128.7", NULL, NULL, 1},
  {"exp10m1", "-inf", NULL, NULL, 0}, {"exp10m1", "inf", NULL, NULL, 0},
  {"exp10m1", "nan", NULL, NULL, 0},
  {"expm1", "0", NULL, NULL, 0}, {"expm1", "-0", NULL, NULL, 0},
  {"expm1", "1e-142", NULL, NULL, 1}, {"expm1", "1e-30", NULL, NULL, 1},
  {"expm1", "0.01", NULL, NULL, 1}, {"expm1", "1", NULL, NULL, 1},
  {"expm1", "-39", NULL, NULL, 1}, {"expm1", "296.2", NULL, NULL, 1},
  {"expm1", "-inf", NULL, NULL, 0}, {"expm1", "inf", NULL, NULL, 0},
  {"expm1", "nan", NULL, NULL, 0},
  {"log10", "1", NULL, NULL, 0}, {"log10", "1e-142", NULL, NULL, 0},
  {"log10", "1000", NULL, NULL, 0}, {"log10", "2", NULL, NULL, 1},
  {"log10", "0", NULL, NULL, 0}, {"log10", "-1", NULL, NULL, 0},
  {"log10", "inf", NULL, NULL, 0},
  {"log10p1", "9", NULL, NULL, 0}, {"log10p1", "-0.9", NULL, NULL, 0},
  {"log10p1", "9999999999999999", NULL, NULL, 0},
  {"log10p1", "1", NULL, NULL, 1}, {"log10p1", "0.05", NULL, NULL, 1},
  {"log10p1", "1e-142", NULL, NULL, 1}, {"log10p1", "1e34", NULL, NULL, 1},
  {"log10p1", "0", NULL, NULL, 0}, {"log10p1", "-1", NULL, NULL, 0},
  {"log10p1", "inf", NULL, NULL, 0}, {"log10p1", "nan", NULL, NULL, 0},
  {"compound", "0.05", "3", NULL, 0}, {"compound", "0.05", "9", NULL, 1},
  {"compound", "0.00005", "2", NULL, 0},
  {"compound", "9", "3", NULL, 0}, {"compound", "4", "-1", NULL, 0},
  {"compound", "1", "-10", NULL, 0}, {"compound", "1", "-23", NULL, 0},
  {"compound", "1", "-24", NULL, 1}, {"compound", "-0.5", "-3", NULL, 0},
  {"compound", "0.25", "-1", NULL, 0}, {"compound", "0.25", "-2", NULL, 0},
  {"compound", "-0.9", "142", NULL, 0},
  {"compound", "-0.9", "143", NULL, 1},
  {"compound", "1e128", "1", NULL, 1}, {"compound", "1e128", "2", NULL, 1},
  {"compound", "1e-27", "2147483647", NULL, 1},
  {"compound", "0.5", "-1", NULL, 1}, {"compound", "1", "56", NULL, 1},
  {"compound", "1", "55", NULL, 0},
  {"compound", "nan", "0", NULL, 0}, {"compound", "0", "7", NULL, 0},
  {"compound", "-2", "0", NULL, 0},
  {"compound", "-1", "-3", NULL, 0}, {"compound", "inf", "-2", NULL, 0},
  {"powr", "2", "3", NULL, 0}, {"powr", "2", "-3", NULL, 0},
  {"powr", "4", "0.5", NULL, 0}, {"powr", "6.25", "1.5", NULL, 0},
  {"powr", "0.0016", "-0.25", NULL, 0}, {"powr", "1024", "0.1", NULL, 0},
  {"powr", "1e-142", "0.5", NULL, 0}, {"powr", "3", "30", NULL, 0},
  {"powr", "7", "20", NULL, 1}, {"powr", "3", "-1", NULL, 1},
  {"powr", "9", "-0.5", NULL, 1}, {"powr", "2", "0.5", NULL, 1},
  {"powr", "1", "1e30", NULL, 0}, {"powr", "2", "1e-30", NULL, 1},
  {"powr", "10", "128", NULL, 0}, {"powr", "10", "128.7", NULL, 1},
  {"powr", "0.1", "143", NULL, 1}, {"powr", "1.2", "4004", NULL, 1},
  {"powr", "0", "-2", NULL, 0}, {"powr", "2", "inf", NULL, 0},
  {"powr", "0", "0", NULL, 0}, {"powr", "nan", "1", NULL, 0},
  {"pow", "-2", "3", NULL, 0}, {"pow", "-3", "-1", NULL, 1},
  {"pow", "-2", "0.5", NULL, 0}, {"pow", "-3", "inf", NULL, 0},
  {"rootn", "8", "3", NULL, 0}, {"rootn", "-0.001", "3", NULL, 0},
  {"rootn", "0.0016", "-4", NULL, 0}, {"rootn", "4e128", "-1", NULL, 0},
  {"rootn", "1", "-5", NULL, 0}, {"rootn", "2", "2", NULL, 1},
  {"rootn", "3", "-1", NULL, 1}, {"rootn", "1e-142", "-1", NULL, 1},
  {"rootn", "0", "-3", NULL, 0}, {"rootn", "-8", "2", NULL, 0},
  {"rootn", "inf", "2", NULL, 0},
  {"rootnm1", "9999", "4", NULL, 0}, {"rootnm1", "3", "2", NULL, 0},
  {"rootnm1", "0.1025", "2", NULL, 0},
  {"rootnm1", "2.0000000001e-10", "2", NULL, 0},
  {"rootnm1", "2.0000000001e-10", "3", NULL, 1},
  {"rootnm1", "0.21", "2", NULL, 0}, {"rootnm1", "0.21", "-2", NULL, 1},
  {"rootnm1", "-0.99", "-1", NULL, 0}, {"rootnm1", "0.024", "-1", NULL, 0},
  {"rootnm1", "-0.9375", "-4", NULL, 0},
  {"rootnm1", "0.5", "-1", NULL, 1}, {"rootnm1", "2", "2", NULL, 1},
  {"rootnm1", "1.56746304128319e32", "2", NULL, 0},
  {"rootnm1", "3.725271225012207e23", "4", NULL, 0},
  {"rootnm1", "1e128", "1", NULL, 0}, {"rootnm1", "1e128", "2", NULL, 1},
  {"rootnm1", "3e-142", "1", NULL, 0}, {"rootnm1", "3e-142", "2", NULL, 1},
  {"rootnm1", "1e-135", "2147483647", NULL, 1},
  {"rootnm1", "9999999999999999", "-1", NULL, 0},
  {"rootnm1", "1e20", "-1", NULL, 1}, {"rootnm1", "0", "3", NULL, 0},
  {"rootnm1", "0.5", "0", NULL, 0}, {"rootnm1", "-1", "-3", NULL, 0},
  {"rootnm1", "inf", "-2", NULL, 0}, {"rootnm1", "nan", "2", NULL, 0},
  {"atan2", "1", "1", NULL, 0}, {"atan2", "0", "-5", NULL, 0},
  {"atan2", "-inf", "-inf", NULL, 0}, {"atan2", "1", "inf", NULL, 0},
  {"atan2", "1", "2", NULL, 1}, {"atan2", "1e-142", "1e128", NULL, 1},
  {"asin", "0", NULL, NULL, 0}, {"asin", "0.5", NULL, NULL, 0},
  {"asin", "-1", NULL, NULL, 0}, {"asin", "0.25", NULL, NULL, 1},
  {"asin", "2", NULL, NULL, 0}, {"asin", "1e-142", NULL, NULL, 1},
  {"acos", "-0.5", NULL, NULL, 0}, {"acos", "0", NULL, NULL, 0},
  {"acos", "0.3", NULL, NULL, 1}, {"acos", "nan", NULL, NULL, 0},
  {"degrees", "0", NULL, NULL, 0}, {"degrees", "-inf", NULL, NULL, 0},
  {"degrees", "nan", NULL, NULL, 0}, {"degrees", "1", NULL, NULL, 1},
  {"degrees", "3.1415926535897932", NULL, NULL, 1},
  {"degrees", "1e-142", NULL, NULL, 1},
  {"degrees", "1e128", NULL, NULL, 1},
  {"radians", "-0", NULL, NULL, 0}, {"radians", "inf", NULL, NULL, 0},
  {"radians", "nan", NULL, NULL, 0}, {"radians", "180", NULL, NULL, 1},
  {"radians", "1e-142", NULL, NULL, 1},
  {"twice", "1.5", NULL, NULL, 0}, {"twice", "nan", NULL, NULL, 0},
  {"twice", "1e-142", NULL, NULL, 0},
  {"twice", "2.0015998343868871", NULL, NULL, 0},
  {"twice", "2.0015998343868872", NULL, NULL, 1},
  {"twice", "3.0000000000000001", NULL, NULL, 1},
  {"twice", "3.0000000000000005", NULL, NULL, 0},
  {"twice", "4e128", NULL, NULL, 1},
  {"half", "3", NULL, NULL, 0}, {"half", "nan", NULL, NULL, 0},
  {"half", "8.006399337547548", NULL, NULL, 0},
  {"half", "8.006399337547549", NULL, NULL, 1},
  {"half", "8.00639933754755", NULL, NULL, 0},
  {"half", "9.000000000000001", NULL, NULL, 1},
  {"half", "1e-142", NULL, NULL, 1}, {"half", "2e-142", NULL, NULL, 0},
  {"half", "4.003199668773775e-127", NULL, NULL, 1},
  {"half", "8.006399337547549e-126", NULL, NULL, 1},
  {"up", "nan", "50", NULL, 0}, {"up", "100", "42", NULL, 0},
  {"up", "-7", "80", NULL, 0},
  {"up", "2.0015998343868873", "80", NULL, 1},
  {"up", "1.0000000000000001", "60", NULL, 1},
  {"up", "1e-142", "50", NULL, 1}, {"up", "1e-142", "60", NULL, 1},
  {"up", "4.0031996687737742e127", "400", NULL, 0},
  {"up", "4.003199668773775e127", "400", NULL, 1},
  {"down", "-0", "360", NULL, 0}, {"down", "-inf", "36", NULL, 0},
  {"down", "3", "240", NULL, 0}, {"down", "1", "240", NULL, 1},
  {"down", "1", "36", NULL, 0},
  {"down", "8.006399337547549", "180", NULL, 1},
  {"down", "8.00639933754755", "180", NULL, 0},
  {"down", "1e-142", "180", NULL, 1}, {"down", "5e-142", "36", NULL, 1},
  {"down", "4.003199668773775e-127", "360", NULL, 0},
  {"down", "4.003199668773775e-127", "359", NULL, 1},
  {"scaleup", "1.5", "2", NULL, 0}, {"scaleup", "1e-142", "254", NULL, 0},
  {"scaleup", "4e128", "1", NULL, 1},
  {"scaleup", "4.003199668773775e127", "1", NULL, 1},
  {"scaledown", "1", "-2", NULL, 0},
  {"scaledown", "4.003199668773775e-126", "-1", NULL, 0},
  {"scaledown", "4.003199668773775e-127", "-1", NULL, 1},
  {"scaledown", "6e-141", "-1", NULL, 0},
  {"scaledown", "5e-142", "-1", NULL, 1},
  {"rem", "1e128", "7e-142", NULL, 0}, {"rem", "1", "3", NULL, 0},
  {"rem", "1", "0", NULL, 0},
};

static const struct {
  const char *x; int e, mode, inexact;
} flagged_q[] = {
  {"0.333", -2, EVEN, 1}, {"1.25", -2, EVEN, 0}, {"1.25", 2, EVEN, 1},
  {"0", 2, EVEN, 0}, {"-1.5", 0, EVEN, 1}, {"1e128", 130, EVEN, 1},
  {"4e128", 128, EVEN, 0}, {"inf", 0, EVEN, 0}, {"0.333", -2, ZERO, 1},
  {"1.25", -2, AWAY, 0}, {"1e-100", 3, AWAY, 1}, {"0", 3, AWAY, 0},
  {"4e128", 127, POS, 0}, {"4e128", 128, AWAY, 0}, {"1e128", 129, NEG, 1},
};

static const struct { const char *in; int inexact; } flagged_n[] = {
  {"0.1", 0}, {"0.12345678901234567890", 1}, {"40031996687737745", 1},
  {"40031996687737742", 0}, {"40031996687737750", 0}, {"1e-200", 1},
  {"1e999999999999", 1}, {"1e-999999999999", 1}, {"-0e5", 0},
  {"nan", 0}, {"12345678901234567890123", 1},
  {"1000000000000000000000", 0},
};

static const struct { const char *spec, *in; int inexact; } flagged_p[] = {
  {".2f", "0.125", 1}, {".3f", "0.125", 0}, {".0f", "2.5", 1},
  {".0f", "2", 0}, {".2e", "1.23e5", 0}, {".1e", "1.23e5", 1},
  {"g", "0.1", 0}, {"g", "1234567", 1}, {".0f", "1e-142", 1},
  {"f", "inf", 0}, {"#.0f", "5", 0}, {".0e", "9.9e127", 1},
  {".17g", "0.1", 0}, {"e", "nan", 0},
};

static void test_inexact(void) {
  char what[200], buf[32];
  da_inexact = 0;
  da_div(val("1"), val("3"));
  int arith = da_inexact;
  da_inexact = 0;
  da_snprintf(buf, sizeof buf, ".0f", val("0.5"));
  int print = da_inexact;
  printf("DA_INEXACT %s, DA_INEXACT_PRINTF %s\n",
         arith ? "on" : "off", print ? "on" : "off");
  for (size_t i = 0; i < sizeof flagged / sizeof *flagged; i++) {
    const char *y = flagged[i].y ? flagged[i].y : "";
    const char *z = flagged[i].z ? flagged[i].z : "";
    da dx = val(flagged[i].x), dy = val(y), dz = val(z);
    snprintf(what, sizeof what, "%s %s %s %s", flagged[i].op,
             flagged[i].x, y, z);
    da_inexact = 0;
    apply(flagged[i].op, dx, dy, dz);
    expect_flag(what, arith && flagged[i].inexact);
  }
  for (size_t i = 0; i < sizeof flagged_q / sizeof *flagged_q; i++) {
    da x = val(flagged_q[i].x);
    snprintf(what, sizeof what, "quantize %s %d mode %d", flagged_q[i].x,
             flagged_q[i].e, flagged_q[i].mode);
    da_inexact = 0;
    da_quantize(x, flagged_q[i].e, flagged_q[i].mode);
    expect_flag(what, arith && flagged_q[i].inexact);
  }
  test_int64_of_da(arith);
  test_int64_and_exp(arith);
  test_acc(arith);
  test_radians(arith);
  test_inverse_radians(arith);
  for (size_t i = 0; i < sizeof multiplied / sizeof *multiplied; i++) {
    da x = val(multiplied[i].x);
    snprintf(what, sizeof what, "mul_int64 %s %" PRId64 " %d",
             multiplied[i].x, multiplied[i].y, multiplied[i].e);
    da_inexact = 0;
    da_mul_int64(x, multiplied[i].y, multiplied[i].e);
    expect_flag(what, arith && multiplied[i].inexact);
  }
  for (size_t i = 0; i < sizeof flagged_n / sizeof *flagged_n; i++) {
    da_inexact = 0;
    strtoda(flagged_n[i].in, NULL);
    expect_flag(flagged_n[i].in, arith && flagged_n[i].inexact);
  }
  for (size_t i = 0; i < sizeof flagged_p / sizeof *flagged_p; i++) {
    da x = val(flagged_p[i].in);
    snprintf(what, sizeof what, "%s of %s", flagged_p[i].spec,
             flagged_p[i].in);
    da_inexact = 0;
    da_snprintf(buf, sizeof buf, flagged_p[i].spec, x);
    expect_flag(what, print && flagged_p[i].inexact);
  }
}

static int print_strings(const char *what) {
  int print = !strcmp(what, "print");
  if (!print && strcmp(what, "strings")) {
    fputs("usage: test-fixed [print | strings]\n", stderr);
    return 2;
  }
  for (size_t i = 0; i < sizeof strings / sizeof *strings; i++) {
    if (print)
      da_print(strtoda(strings[i].in, NULL));
    else
      fputs(strings[i].out, stdout);
    putchar('\n');
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc > 1) return print_strings(argv[1]);
  if (INF != DA_R_INFINITY || NAN_R != DA_R_NAN) {
    puts("constants out of sync with dec-alpha.h");
    return 1;
  }
  test_constants();
  test_numerals();
  test_cases();
  test_quantize();
  test_mul_int64();
  test_ordering();
  test_nan();
  test_printing();
  test_to_string();
  test_inexact();
  printf("fixed: %ld checks, %ld failures\n", checks, failures);
  return failures != 0;
}
