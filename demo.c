#include <stdio.h>
#include <stdlib.h>
#include "dec-alpha.h"

static int by_total_order(const void *a, const void *b) {
  return da_total_order(*(const da *)a, *(const da *)b);
}

int main(void)
{
  da_print((da){0});puts("");
  da_print((da){1});puts("");
  da_print((da){2});puts("");
  puts("...");
  da_print((da){DA_DECADE_LO-2});puts("");
  da_print((da){DA_DECADE_LO-1});puts("");
  da_print((da){DA_DECADE_LO});puts("");
  da_print((da){DA_DECADE_LO+1});puts("");
  da_print((da){DA_DECADE_LO+2});puts("");
  puts("...");
  da_print((da){DA_DECADE_HI-2});puts("");
  da_print((da){DA_DECADE_HI-1});puts("");
  da_print((da){DA_DECADE_HI});puts("");
  da_print((da){DA_DECADE_HI+1});puts("");
  da_print((da){DA_DECADE_HI+2});puts("");
  puts("...");
  da one = {DA_R(1, 0)}, zero = {0}, max = {DA_R_MAX};
  da inf = {DA_R_INFINITY}, nan = {DA_R_NAN};
  da_print(da_pred(one));puts("");
  da_print(one);puts("");
  da_print(da_succ(one));puts("");
  puts("...");
  da two = da_add(one, one);
  da_print(two);puts("");
  puts("...");
  da three = da_add(two, one);
  da_print(three);puts(" (2+1)");
  puts("...");
  da five = da_add(two, three);
  da_print(five);puts(" (2+3)");
  puts("...");
  da eight = da_add(five, three);
  da_print(eight);puts(" (5+3)");
  puts("...");
  da eleven = da_add(eight, three);
  da_print(eleven);puts(" (8+3)");
  puts("...");
  da_print((da){0x4000000000000000});puts("\n...");
  da_print(da_pred(max));puts("");
  da_print(max);puts(" max");
  da_print(inf);puts("");
  da_print((da){DA_R_INFINITY + 1});puts("");
  puts("\nSuccessor and predecessor:");
  da_print(da_succ(zero));puts(" (succ(0))");
  da_print(da_succ(da_neg(zero)));puts(" (succ(-0))");
  da_print(da_pred(zero));puts(" (pred(0))");
  da_print(da_succ(da_neg((da){1})));puts(" (succ(-1E-142))");
  da_print(da_succ(da_neg(one)));puts(" (succ(-1))");
  da_print(da_pred(da_neg(one)));puts(" (pred(-1))");
  da_print(da_succ(max));puts(" (succ(max))");
  da_print(da_succ(inf));puts(" (succ(inf))");
  da_print(da_pred(da_neg(inf)));puts(" (pred(-inf))");
  da_print(da_succ(da_neg(inf)));puts(" (succ(-inf))");
  da_print(da_pred(da_neg(max)));puts(" (pred(-max))");
  da_print(da_succ(nan));puts(" (succ(NaN))");
  puts("\nCountdown:");
  da x = eleven;
  for (int i = 11; i>0; i--) {
    x = da_sub(x, one);
    da_print(x);puts("");
  }
  puts("\nMultiplication:");
  x = da_mul(five, eight);
  da_print(x);puts(" (8*5)");
  x = da_mul(eight, eight);
  da_print(x);puts(" (8*8)");
  x = da_mul(five, five);
  da_print(x);puts(" (5*5)");
  da third = da_of_uint64_and_exp(333333333333333333,-18);
  da_print(da_mul(third, three));puts(" (3*.333...)");
  da ninth = da_mul(third, third);
  da_print(ninth);puts(" (.333...*.333...)");
  da_print(da_mul(ninth, eleven));puts(" (11*.111...)");
  puts("\nMultiplication of subnormal operand:");
  da_print(da_mul((da){1}, max));puts(" (1E-142*max)");
  da_print(da_mul((da){9}, max));puts(" (9E-142*max)");
  da_print(da_mul((da){987654321}, max));
  puts(" (987654321E-142*max)");
  puts("\nSubnormal result of multiplication:");
  da_print(da_mul((da){1001}, da_of_uint64(999)));
  puts(" (1001E-142*999)");
  da_print(da_mul(da_of_uint64_and_exp(99999, -70),
                  da_of_uint64_and_exp(10000001, -70)));
  puts(" (99999E-70*10000001E-70)");
  da_print(da_mul(da_of_uint64_and_exp(1234567899999, -71),
                  da_of_uint64_and_exp(1001, -71)));
  puts(" (1234567899999E-71*1001E-71)");
  da_print(da_mul(da_of_uint64_and_exp(123456, -71),
                  da_of_uint64_and_exp(10000001, -80)));
  puts(" (123456E-71*10000001E-80)");
  da_print(da_mul(da_of_uint64_and_exp(523456, -72),
                  da_of_uint64_and_exp(10000001, -81)));
  puts(" (523456E-72*10000001E-81)");
  da_print(da_mul(da_of_uint64_and_exp(423456, -72),
                  da_neg(da_of_uint64_and_exp(10000001, -81))));
  puts(" (423456E-72*(-10000001E-81))");
  puts("\nDivision:");
  da_print(da_div(one, three));puts(" (1/3)");
  da_print(da_div(two, three));puts(" (2/3)");
  da_print(da_div(eleven, da_neg(five)));puts(" (11/-5)");
  da_print(da_div(one, da_of_uint64(7)));puts(" (1/7)");
  da_print(da_div(da_of_uint64(20015998343868873), da_of_uint64(5)));
  puts(" (20015998343868873/5, tie at the end of a decade)");
  puts("\nDivision with subnormals:");
  da_print(da_div(one, (da){3}));puts(" (1/3E-142)");
  da_print(da_div((da){3}, one));puts(" (3E-142/1)");
  da_print(da_div((da){1}, three));puts(" (1E-142/3)");
  da_print(da_div((da){2}, three));puts(" (2E-142/3)");
  puts("\nDivision with zero and inf:");
  da_print(da_div(one, zero));puts(" (1/0)");
  da_print(da_div(da_neg(zero), one));puts(" (-0/1)");
  da_print(da_div(one, da_neg(inf)));puts(" (1/-inf)");
  da_print(da_div(inf, zero));puts(" (inf/0)");
  da_print(da_div(zero, zero));puts(" (0/0)");
  da_print(da_div(inf, inf));puts(" (inf/inf)");
  puts("\nSquare root:");
  da_print(da_sqrt(two));puts(" (sqrt(2))");
  da_print(da_sqrt(eight));puts(" (sqrt(8))");
  da_print(da_sqrt(da_of_uint64(9)));puts(" (sqrt(9))");
  da_print(da_sqrt(ninth));puts(" (sqrt(.111...))");
  da_print(da_sqrt(da_of_uint64_and_exp(16025607588070461,1)));
  puts(" (sqrt(16025607588070461E1), rounds up to the next decade)");
  da_print(da_sqrt(max));puts(" (sqrt(max))");
  da_print(da_sqrt((da){1}));puts(" (sqrt(1E-142))");
  da_print(da_sqrt((da){2}));puts(" (sqrt(2E-142))");
  puts("\nSquare root of zero, inf and negative numbers:");
  da_print(da_sqrt(da_neg(zero)));puts(" (sqrt(-0))");
  da_print(da_sqrt(inf));puts(" (sqrt(inf))");
  da_print(da_sqrt(da_neg(one)));puts(" (sqrt(-1))");
  da_print(da_sqrt(da_neg(inf)));puts(" (sqrt(-inf))");
  puts("\nParsing with strtoda:");
  const char *numerals[] = {
    "0.1", "123.45E67", "-1e-142", "1e400", "0.99999999999999999",
    "40031996687737746", "4003199668773774600000000000000001", "-INFINITY",
    "nan", "12.5abc", "abc"};
  for (unsigned i = 0; i < sizeof numerals / sizeof *numerals; i++) {
    char *end;
    da d = strtoda(numerals[i], &end);
    printf("%-36s -> ", numerals[i]);
    da_print(d);
    if (*end) printf(" (stopping at \"%s\")", end);
    puts("");
  }
  puts("\nQuantize, to a multiple of a power of ten:");
  da pi = strtoda("3.14159265358979323846", NULL);
  da_print(pi);puts(" (pi, rounded to DEC alpha)");
  da_print(da_quantize(pi, -2, DA_TIES_TO_EVEN));
  puts(" (pi to hundredths)");
  da_print(da_quantize(pi, 0, DA_TIES_TO_EVEN));puts(" (pi to units)");
  da_print(da_quantize(strtoda("2.5", NULL), 0, DA_TIES_TO_EVEN));
  puts(" (2.5 to units, tie to even)");
  da_print(da_quantize(strtoda("3.5", NULL), 0, DA_TIES_TO_EVEN));
  puts(" (3.5 to units, tie to even)");
  da_print(da_quantize(strtoda("2.5", NULL), 0, DA_TIES_TO_AWAY));
  puts(" (2.5 to units, tie away from zero)");
  da_print(da_quantize(strtoda("1.005", NULL), -2, DA_TIES_TO_EVEN));
  puts(" (1.005 to hundredths, tie to even)");
  da_print(da_quantize(strtoda("1.005", NULL), -2, DA_TIES_TO_AWAY));
  puts(" (1.005 to hundredths, tie away from zero)");
  da_print(da_quantize(strtoda("123456.789", NULL), 3, DA_TIES_TO_EVEN));
  puts(" (123456.789 to thousands)");
  da_print(da_quantize(strtoda("-0.4", NULL), 0, DA_TIES_TO_EVEN));
  puts(" (-0.4 to units)");
  da_print(da_quantize(strtoda("-0.4", NULL), 0, DA_TOWARD_NEGATIVE));
  puts(" (-0.4 to units, towards -inf)");
  da_print(da_quantize(strtoda("1.001", NULL), -2, DA_TOWARD_POSITIVE));
  puts(" (1.001 to hundredths, towards +inf)");
  da_print(da_quantize(strtoda("-1.999", NULL), 0, DA_TOWARD_ZERO));
  puts(" (-1.999 to units, towards zero)");
  da_print(da_quantize(strtoda("0.001", NULL), 6, DA_AWAY_FROM_ZERO));
  puts(" (0.001 to millions, away from zero)");
  da_print(da_quantize(max, -2, DA_TIES_TO_EVEN));
  puts(" (max to hundredths, unchanged)");
  puts("\nFormatting with da_snprintf, as printf's f, e and g:");
  const char *formats[][2] = {
    {"3.14159265358979323846", ".2f"}, {"3.14159265358979323846", "+.3e"},
    {"3.14159265358979323846", "g"}, {"3.14159265358979323846", ".20f"},
    {"0.1", ".25f"}, {"2.5", ".0f"}, {"3.5", ".0f"},
    {"-1234567.125", "15.2f"}, {"-1234567.125", "-15.2f"},
    {"-1234567.125", "015.2f"}, {"1e-142", ".3G"}, {"100", "#.3g"},
    {"-0", "f"}, {"inf", "+10f"}, {"nan", "E"}};
  for (unsigned i = 0; i < sizeof formats / sizeof *formats; i++) {
    char buf[64];
    da d = strtoda(formats[i][0], NULL);
    da_snprintf(buf, sizeof buf, formats[i][1], d);
    printf("%-22s %-8s -> \"%s\"\n", formats[i][0], formats[i][1], buf);
  }
  char small[8];
  int len = da_snprintf(small, sizeof small, ".10f", pi);
  printf("\"%s\" %d", small, len);
  puts(" (pi with .10f in 8 bytes: truncated, the full length"
       " returned)");
  puts("\nFused multiply-add:");
  x = strtoda("1.0000000000000001", NULL);
  da_print(da_mul(x, x));puts(" (x*x for x = 1.0000000000000001)");
  da_print(da_sub(da_mul(x, x), one));
  puts(" (x*x-1 in two roundings)");
  da_print(da_fma(x, x, da_neg(one)));
  puts(" (x*x-1 fused: the exact value)");
  da_print(da_fma(da_of_uint64(20015998343868873), five, zero));
  puts(" (20015998343868873*5+0, a tie, to even)");
  da_print(da_fma(da_of_uint64(20015998343868873), five, (da){1}));
  puts(" (20015998343868873*5+1E-142, the tie broken upward)");
  da_print(da_fma(inf, zero, one));puts(" (inf*0+1)");
  puts("\nProduct by an integer and a power of ten:");
  da_print(da_mul_int64(three, 7, 0));puts(" (3*7)");
  da_print(da_mul_int64(three, -25, -3));puts(" (3*-25*10^-3)");
  da_print(da_mul_int64(two, 2302585092994045684, -18));
  puts(" (2 times ln 10 to 19 digits: ln 100)");
  da_print(da_ln_of_log10(two));
  puts(" (the same by da_ln_of_log10)");
  da_print(da_log(da_of_uint64(100)));
  puts(" (ln 100 by da_log, rounded once)");
  puts("\nProduct by a prepared constant:");
  da seven = da_of_uint64(7);
  da_print(da_mul(seven, pi));
  puts(" (7*pi, with pi as a da, of 17 digits)");
  da_print(da_mul_q64_prepared(seven, 1 * 256 + 111, 0xb97bf1d2eab2bf27,
                               0x3e18d73d47ecf008));
  puts(" (7*pi, with pi to 21 digits)");
  puts("21.99114857512855266... (7 pi)");
  da_print(da_degrees_of_radians(pi));
  puts(" (pi radians in degrees: such a product, by 180/pi)");
  da_print(da_radians_of_degrees(da_of_uint64(180)));
  puts(" (180 degrees in radians: by pi/180)");
  puts("\nRemainder, exact:");
  da_print(da_remainder(da_of_uint64(10), three));puts(" (10 rem 3)");
  da_print(da_remainder(eleven, three));
  puts(" (11 rem 3: 11 - 4*3, 4 being the integer nearest 11/3)");
  da_print(da_remainder(strtoda("7.5", NULL), three));
  puts(" (7.5 rem 3: 7.5/3 = 2.5, a tie, to even)");
  da_print(da_remainder(da_neg(da_of_uint64(6)), three));
  puts(" (-6 rem 3, a zero with the sign of x)");
  da_print(da_remainder(da_of_uint64_and_exp(1, 30), seven));
  puts(" (1E30 rem 7, exact however far the exponents)");
  da full_turn = da_of_uint64(360);
  da_print(da_remainder(da_of_uint64(350), full_turn));
  puts(" (350 rem 360: an angle brought within -180..180)");
  da_print(da_remainder(five, inf));puts(" (5 rem inf)");
  da_print(da_remainder(inf, five));puts(" (inf rem 5)");
  puts("\nSignificand and exponent:");
  da amount = strtoda("-123.45", NULL);
  da_int64_and_exp p = int64_and_exp_of_da(amount);
  printf("%lld %d", (long long)p.m, p.e);
  puts(" (-123.45 as m*10^e, m keeping its trailing zeros)");
  printf("%d", da_ilogb(amount));
  puts(" (logB(-123.45), floor(log10(123.45)), not e)");
  da_print(da_of_int64_and_exp(p.m, p.e + 3));
  puts(" (back from m and e+3)");
  p = int64_and_exp_of_da(da_of_uint64(5));
  printf("%lld %d", (long long)p.m, p.e);puts(" (5 as m*10^e)");
  puts("\nTo an integer count of a power of ten:");
  printf("%lld", (long long)int64_of_da(amount, -2, DA_TIES_TO_AWAY));
  puts(" (-123.45 in cents)");
  da cost = strtoda("2.665", NULL);
  printf("%lld", (long long)int64_of_da(cost, -2, DA_TIES_TO_EVEN));
  puts(" (2.665 in cents, tie to even)");
  printf("%lld", (long long)int64_of_da(cost, -2, DA_TIES_TO_AWAY));
  puts(" (2.665 in cents, tie away from zero)");
  printf("%lld", (long long)int64_of_da(da_of_uint64(123456), 3,
                                        DA_TOWARD_ZERO));
  puts(" (123456 in thousands, towards zero)");
  int64_t n = int64_of_da(da_of_uint64_and_exp(1, 30), 0,
                          DA_TIES_TO_EVEN);
  printf("%lld %d", (long long)n, DA_INT64_EXCEPTIONAL(n));
  puts(" (1E30: saturated, and DA_INT64_EXCEPTIONAL)");
  n = int64_of_da(nan, 0, DA_TIES_TO_EVEN);
  printf("%lld %d", (long long)n, DA_INT64_EXCEPTIONAL(n));
  puts(" (NaN)");
  puts("\nCompound interest:");
  da rate = strtoda("0.05", NULL);
  da_print(da_compound(rate, 3));puts(" (1.05^3, exact)");
  da_print(da_compound(rate, 10));puts(" (1.05^10)");
  da_print(da_compound(strtoda("0.25", NULL), -1));
  puts(" (1/1.25, exact)");
  da monthly = strtoda("0.00375", NULL);
  da loan = da_of_uint64(200000);
  da payment = da_div(da_mul(loan, monthly),
                      da_sub(one, da_compound(monthly, -360)));
  da_print(da_quantize(payment, -2, DA_TIES_TO_AWAY));
  puts(" (monthly payment of a loan of 200000 at 4.5% a year over 30"
       " years)");
  puts("\nPowers:");
  da_print(da_powr(strtoda("6.25", NULL), strtoda("1.5", NULL)));
  puts(" (6.25^1.5, exact)");
  da_print(da_powr(da_of_uint64(2), strtoda("0.5", NULL)));
  puts(" (2^0.5)");
  da_print(da_powr(da_compound(rate, 1), strtoda("0.25", NULL)));
  puts(" (what a unit grows to in a quarter at 5% a year)");
  da_print(da_rootn(strtoda("-0.008", NULL), 3));
  puts(" (cube root of -0.008, exact)");


  puts("Microtonal music divides the octave more finely than twelve\n"
       "semitones. Three examples are Arabic maqam quarter tones, the 31\n"
       "equal steps of Fokker's organ, and the 53 of Turkish theory. The\n"
       "unit is the cent, a ratio of 2^(1/1200). How far a cent moves a\n"
       "pitch is 2^(1/1200) − 1, which starts with three zeros, so\n"
       "rounding 2^(1/1200) first keeps only 13 digits.\n"
       "cent_factor = da_rootn(two, 1200):");
  da cent_factor = da_rootn(two, 1200);
  da_print(cent_factor);
  puts("\nComputed this way, the last digits are gone and cannot "
       "be recovered:\nda_sub(cent_factor, one):");
  da_print(da_sub(cent_factor, one));
  puts("\nThe function da_rootnm1 allows to get 16 digits of accuracy.\n"
       "da_rootnm1(one, 1200):");
  da cent = da_rootnm1(one, 1200);
  da_print(cent);
  puts("\nThis lets us say more accurately that a pitch one cent higher\n"
       "corresponds to adding:");
  da_print(da_mul((da){DA_R(100, 0)}, cent));
  puts("% to the frequency of the pitch.\n");

  da_print(da_exp(one));
  puts(" (exp(1))");
  da first_exp = da_of_uint64_and_exp(499956676280168, -31);
  da_print(da_exp(da_pred(first_exp)));
  printf(" (exp(");da_print(da_pred(first_exp));puts("))");
  da_print(da_exp(first_exp));
  printf(" (exp(");da_print(first_exp);
  puts("), the first positive argument not giving 1)");
  da_print(da_exp(rate));
  puts(" (what a unit grows to in a year at 5%, compounded"
       " continuously)");
  puts("\nlog10(1 + x), ln(1 + x), 10^x - 1 and e^x - 1 next to 0:");
  da tiny = strtoda("1e-20", NULL);
  da_print(da_log10(da_add(one, tiny)));
  puts(" (log10(1 + 1e-20), 1 + 1e-20 rounded first)");
  da_print(da_log10p1(tiny));puts(" (log10p1(1e-20))");
  da_print(da_exp10m1(tiny));puts(" (exp10m1(1e-20))");
  da_print(da_exp10m1(da_div(da_log10p1(strtoda("0.045", NULL)),
                             da_of_uint64(12))));
  puts(" (monthly rate of 4.5% a year, exp10m1(log10p1(0.045) / 12))");
  da little = strtoda("1e-10", NULL);
  da_print(da_sub(da_exp(little), one));
  puts(" (exp(1e-10) - 1, exp(1e-10) rounded first)");
  da_print(da_expm1(little));puts(" (expm1(1e-10))");
  da_print(da_log1p(little));puts(" (log1p(1e-10))");
  puts("\nTrigonometry, in degrees:");
  da thirty = da_of_uint64(30), half = strtoda("0.5", NULL);
  da_print(da_sind(thirty));puts(" (sin(30), exact)");
  da_print(da_cosd(da_of_uint64(90)));puts(" (cos(90), exact)");
  da first = da_of_uint64_and_exp(5729598284199867, -22);
  da_print(da_cosd(da_pred(first)));
  printf(" (cos(");da_print(da_pred(first));puts("))");
  da_print(da_cosd(first));
  printf(" (cos(");da_print(first);
  puts("), the first positive argument not giving 1)");
  da_print(da_sind(da_neg(da_of_uint64(180))));
  puts(" (sin(-180), a zero with the sign of the argument)");
  da_print(da_sind(one));puts(" (sin(1))");
  da_print(da_sind(da_of_uint64_and_exp(1, 22)));
  puts(" (sin(1E22), reduced exactly...)");
  da_print(da_sind(da_of_uint64(280)));
  puts(" (...to sin(280), as 1E22 = 280 modulo 360)");
  da_pair sc = da_sincosd(da_of_uint64(60));
  da_print(sc.sin);printf(" ");da_print(sc.cos);
  puts(" (sincos(60), cos exact)");
  da_print(da_tand(da_of_uint64(45)));puts(" (tan(45), exact)");
  da_print(da_tand(thirty));puts(" (tan(30))");
  da_print(da_tand(da_of_uint64(90)));puts(" (tan(90))");
  da_print(da_atan2d(one, one));puts(" (atan2(1, 1), exact)");
  da_print(da_atan2d(zero, da_neg(one)));puts(" (atan2(0, -1))");
  da_print(da_atan2d(da_neg(zero), da_neg(one)));
  puts(" (atan2(-0, -1))");
  da_print(da_atan2d(one, two));puts(" (atan2(1, 2))");
  da_print(da_asind(half));puts(" (asin(0.5), exact)");
  da_print(da_acosd(da_neg(half)));puts(" (acos(-0.5), exact)");
  da_print(da_acosd(da_sqrt(half)));puts(" (acos(sqrt(0.5)))");
  da_print(da_acosd(two));puts(" (acos(2))");
  puts("\nComparison:");
  printf("%d (compare(1, 2))\n", da_compare(one, two));
  printf("%d (compare(2, 1))\n", da_compare(two, one));
  printf("%d (compare(0, -0))\n", da_compare(zero, da_neg(zero)));
  printf("%d (compare(1, NaN), DA_UNORDERED)\n", da_compare(one, nan));
  printf("%d (total_order(0, -0))\n",
         da_total_order(zero, da_neg(zero)));
  printf("%d (total_order(inf, NaN))\n",
         da_total_order(inf, nan));
  printf("%d (total_order(-NaN, -inf))\n",
         da_total_order(da_neg(nan), da_neg(inf)));
  puts("\nSorting with total_order:");
  da values[] = {three, da_neg(zero), nan, da_neg(inf),
                 zero, (da){1}, da_neg(two), max, da_neg(nan),
                 inf};
  qsort(values, sizeof values / sizeof *values, sizeof *values,
        by_total_order);
  for (unsigned i = 0; i < sizeof values / sizeof *values; i++) {
    da_print(values[i]);
    printf("%s", i + 1 < sizeof values / sizeof *values ? " < " : "\n");
  }
}
