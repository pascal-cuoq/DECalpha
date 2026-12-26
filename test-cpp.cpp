/* Tests of dec-alpha.hpp: the literals at compile time, the operators
   and comparisons at run time, which operand types they take, the
   stream operators, std::format where the library has it, the
   support of generic code, the accumulator, and da_exactly from C++17
   on, which needs the library objects that raise the inexact flag.

   Build: c++ -std=c++14 test-cpp.cpp dec-alpha-cpp.o
             compatibility.o hyperbolic.o dec-alpha.o x86-64.o
             printing.o
             direct_deg.o direct_rad.o inv_trig.o trig.o
             log.o acc.o
          and with -std=c++20 for <=>, with the objects that raise
          the inexact flag for da_exactly: c++ -std=c++20
             test-cpp.cpp dec-alpha-cpp.o compatibility.o
             hyperbolic.o dec-alpha-inexact.o printing-inexact.o
             direct_deg-inexact.o direct_rad-inexact.o
             inv_trig-inexact.o trig.o log-inexact.o
             acc-inexact.o
          as make test-cpp14 and test-cpp20 do. With
          -DBAD_LITERAL=l, the literal l_da must fail to compile with
          a message from the static assertions of _da, and with
          -DBAD_EXPONENT=n, rootn and compoundn of n, which is not an
          int32_t. */

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <iomanip>
#include <iterator>
#include <math.h>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
#include "dec-alpha.hpp"

#ifdef BAD_LITERAL
#define PASTE(l) l##_da
#define LITERAL(l) PASTE(l)
da bad = LITERAL(BAD_LITERAL);
#endif
#ifdef BAD_EXPONENT
da bad_root = rootn(2_da, BAD_EXPONENT);
da bad_compound = compoundn(2_da, BAD_EXPONENT);
#endif

/* The literals: representations, a constant expression each */
static_assert(DA_R(110, -2) == (1.10_da).r, "");
static_assert(DA_R(11, -1) == (1.1_da).r, "");
static_assert(DA_R(1, 0) == (1_da).r, "");
static_assert(DA_R(1, 0) == (1._da).r, "");
static_assert(DA_R(5, -1) == (.5_da).r, "");
static_assert(DA_R(1000, 0) == (1e3_da).r, "");
static_assert(DA_R(1000, 0) == (1E+3_da).r, "");
static_assert(DA_R(100025, -2) == (1'000.25_da).r, "");
static_assert(DA_R(25, 1'0) == (2.5e1'1_da).r, "");
static_assert(DA_R(1, -30) ==
              (0.000000000000000000000000000001_da).r, "");
static_assert(DA_R(12345678901234567, 5) ==
              (1234567890123456700000_da).r, "");
static_assert(DA_R(1234567890123456, -15) ==
              (1.234567890123456000_da).r, "");
static_assert(0 == (0_da).r && 0 == (0._da).r && 0 == (0e999999_da).r
              && 0 == (00.000_da).r, "");
static_assert(DA_R_MINUS_ZERO == (-0._da).r, "");
static_assert(DA_R(-110, -2) == (-1.10_da).r, "");
static_assert(DA_R_TRUE_MIN == (1e-142_da).r, "");
static_assert(DA_R_TRUE_MIN == (10e-143_da).r, "");
static_assert(DA_R_TRUE_MIN + 1 == (2e-142_da).r, "");
static_assert(DA_R_MIN == (4.003199668773775e-127_da).r, "");
static_assert(DA_R_MIN - 1 == (4.003199668773774e-127_da).r, "");
static_assert(DA_R_MAX == (4.0031996687737742e128_da).r, "");
static_assert(DA_R(4, 128) == (4e128_da).r, "");
static_assert(DA_R(1, 16) == (10000000000000000_da).r, "");

/* The limits, constant expressions */
typedef std::numeric_limits<da> limits;
static_assert(limits::is_specialized && limits::radix == 10, "");
static_assert(limits::digits10 == 16 && limits::max_digits10 == 17, "");
static_assert(limits::min().r == DA_R_MIN, "");
static_assert(limits::max().r == DA_R_MAX, "");
static_assert(limits::lowest().r == (-4.0031996687737742e128_da).r, "");
static_assert(limits::epsilon().r == (1e-16_da).r, "");
static_assert(limits::round_error().r == (0.5_da).r, "");
static_assert(limits::denorm_min().r == (1e-142_da).r, "");
static_assert(limits::infinity().r == DA_R_INFINITY, "");
static_assert(isnan(limits::quiet_NaN()), "");
static_assert((1e-126_da).r >= DA_R_MIN && (1e-127_da).r < DA_R_MIN,
              "");
static_assert(limits::max_exponent10 == 128
              && limits::min_exponent10 == -126, "");
static_assert(isfinite(limits::max()) && !isfinite(limits::infinity())
              && isinf(-limits::infinity()) && !isinf(limits::max())
              && signbit(-0._da) && !signbit(0._da), "");
static_assert(abs(-0._da).r == 0 && fabs(-1.5_da).r == (1.5_da).r
              && copysign(1.5_da, -0._da).r == (-1.5_da).r, "");
static_assert(isnormal(limits::min()) && isnormal(-limits::max())
              && !isnormal(4.003199668773774e-127_da)
              && !isnormal(-0._da) && !isnormal(limits::infinity())
              && !isnormal(limits::quiet_NaN()), "");
static_assert(fpclassify(-0._da) == FP_ZERO
              && fpclassify(4.003199668773774e-127_da) == FP_SUBNORMAL
              && fpclassify(-limits::min()) == FP_NORMAL
              && fpclassify(limits::max()) == FP_NORMAL
              && fpclassify(-limits::infinity()) == FP_INFINITE
              && fpclassify(limits::quiet_NaN()) == FP_NAN, "");

/* Generic code, which finds the functions for da as for double */
template <class T> T norm(T x, T y)
{
  using std::sqrt;
  return sqrt(x * x + y * y);
}
template <class T> bool usable(T x)
{
  using std::abs;
  using std::isfinite;
  using std::isnan;
  return !isnan(x) && isfinite(abs(x));
}
template <class T> std::string text_of(T x)
{
  using std::to_string;
  return to_string(x);
}

/* Which operand types each operator takes */
template <class X, class Y, class = void>
struct can_add : std::false_type {};
template <class X, class Y>
struct can_add<X, Y, decltype(void(std::declval<X>()
                                   + std::declval<Y>()))>
  : std::true_type {};
template <class X, class Y, class = void>
struct can_mul : std::false_type {};
template <class X, class Y>
struct can_mul<X, Y, decltype(void(std::declval<X>()
                                   * std::declval<Y>()))>
  : std::true_type {};
template <class X, class Y, class = void>
struct can_less : std::false_type {};
template <class X, class Y>
struct can_less<X, Y, decltype(void(std::declval<X>()
                                    < std::declval<Y>()))>
  : std::true_type {};
template <class X, class Y, class = void>
struct can_add_to : std::false_type {};
template <class X, class Y>
struct can_add_to<X, Y, decltype(void(std::declval<X &>()
                                      += std::declval<Y>()))>
  : std::true_type {};
template <class X, class Y, class = void>
struct can_mul_to : std::false_type {};
template <class X, class Y>
struct can_mul_to<X, Y, decltype(void(std::declval<X &>()
                                      *= std::declval<Y>()))>
  : std::true_type {};

static_assert(can_add<da, da>::value, "");
static_assert(can_add<da, int>::value && can_add<int, da>::value, "");
static_assert(can_add<da, unsigned>::value, "");
static_assert(can_add<da, short>::value, "");
static_assert(!can_add<da, int64_t>::value, "");
static_assert(!can_add<uint64_t, da>::value, "");
static_assert(!can_add<da, bool>::value, "");
static_assert(!can_add<da, double>::value, "");
static_assert(can_mul<da, int64_t>::value, "");
static_assert(can_mul<uint64_t, da>::value, "");
static_assert(!can_mul<da, bool>::value, "");
static_assert(!can_mul<da, double>::value, "");
static_assert(can_less<int, da>::value, "");
static_assert(!can_less<da, int64_t>::value, "");
static_assert(!can_less<da, double>::value, "");
static_assert(can_add_to<da, int>::value, "");
static_assert(!can_add_to<da, int64_t>::value, "");
static_assert(can_mul_to<da, int64_t>::value, "");
static_assert(!can_add_to<int, da>::value, "");

static long checks, failures;

static void same(int line, da got, da want)
{
  checks++;
  if (got.r == want.r) return;
  failures++;
  char g[DA_STRING_SIZE], w[DA_STRING_SIZE];
  da_to_string(g, got);
  da_to_string(w, want);
  std::printf("FAIL line %d: %s, want %s\n", line, g, w);
}
#define SAME(got, want) same(__LINE__, got, want)

static void truth(int line, bool b, const char *what)
{
  checks++;
  if (b) return;
  failures++;
  std::printf("FAIL line %d: %s\n", line, what);
}
#define TRUE(b) truth(__LINE__, b, #b)

static void text(int line, const std::string &got, const char *want)
{
  checks++;
  if (got == want) return;
  failures++;
  std::printf("FAIL line %d: \"%s\", want \"%s\"\n", line,
              got.c_str(), want);
}

/* What o << ... writes, on a fresh stream o */
#define OUT(want, ...) \
  do { \
    std::ostringstream o; \
    o __VA_ARGS__; \
    text(__LINE__, o.str(), want); \
  } while (0)

/* What is >> x reads from in, x being 7 before: the value, whether
   failbit and eofbit are set, and what is left of in */
static void in(int line, const char *in, da want, bool fail, bool eof,
               const char *rest)
{
  std::istringstream is(in);
  da x = 7._da;
  is >> x;
  checks++;
  bool f = is.fail(), e = is.eof();
  is.clear();
  std::string r((std::istreambuf_iterator<char>(is)),
                std::istreambuf_iterator<char>());
  if (x.r == want.r && f == fail && e == eof && r == rest) return;
  failures++;
  char g[DA_STRING_SIZE];
  da_to_string(g, x);
  std::printf("FAIL line %d: \"%s\" gives %s, fail %d, eof %d, "
              "rest \"%s\"\n", line, in, g, f, e, r.c_str());
}
#define IN(...) in(__LINE__, __VA_ARGS__)

int main()
{
  const da nan = {DA_R_NAN}, inf = {DA_R_INFINITY};

  SAME(0.1_da + 0.2_da, 0.3_da);
  SAME(2._da - 0.5_da, 1.5_da);
  SAME(1.5_da * 3._da, 4.5_da);
  SAME(1._da / 4._da, 0.25_da);
  SAME(1._da / 3._da, 0.33333333333333333_da);
  SAME(-(1._da), -1._da);
  SAME(-(-1._da), 1._da);
  SAME(+(2._da), 2._da);
  SAME(-nan, da{DA_R_NAN | DA_R_MINUS_ZERO});
  SAME(0._da * -1._da, -0._da);
  SAME(1._da / 0._da, inf);

  SAME(0.25_da + 1, 1.25_da);
  SAME(1u + 0.25_da, 1.25_da);
  SAME(0.25_da + (short)-2, -1.75_da);
  SAME(1 - 0.25_da, 0.75_da);
  SAME(10._da / 4, 2.5_da);
  SAME(1 / 4._da, 0.25_da);
  SAME(1.5_da * 3, 4.5_da);
  SAME(3 * 1.5_da, 4.5_da);
  SAME(1.5_da * INT64_C(-2), -3._da);
  SAME(1.5_da * UINT64_C(18446744073709551615),
       2.7670116110564327e19_da);
  SAME(0.1_da * INT64_C(9223372036854775807), 922337203685477600_da);
  SAME(1._da * 0, 0._da);
  SAME(-1._da * 0, -0._da);

  da x = 1._da;
  x += 0.5_da;
  x *= 4;
  x -= 1;
  x /= 2._da;
  SAME(x, 2.5_da);
  x *= UINT64_C(10000000000000000000);
  SAME(x, 2.5e19_da);
  x /= -5;
  SAME(x, -5e18_da);
  SAME(x += 1, -5e18_da);
  SAME(x -= 1000u, -5.000000000000001e18_da);

  TRUE(1._da < 2);
  TRUE(2 > 1._da);
  TRUE(1.10_da == 1.1_da);
  TRUE(1.10_da <= 1.1_da && 1.10_da >= 1.1_da);
  TRUE(2 >= 2._da && 2 <= 2._da && !(2 < 2._da) && !(2 > 2._da));
  TRUE(0._da == -0._da && !(0._da != -0._da));
  TRUE(-0._da == 0 && 0 == -0._da);
  TRUE(-inf < -1e128_da && 4e128_da < inf);
  TRUE(!(nan == nan) && nan != nan);
  TRUE(!(nan < 0) && !(nan <= 0) && !(nan > 0) && !(nan >= 0));
  TRUE(!(0 < nan) && !(0 <= nan) && !(0 > nan) && !(0 >= nan));
  TRUE(!(nan == 0) && nan != 0 && 0 != nan);

#ifdef __cpp_impl_three_way_comparison
  TRUE((1._da <=> 2._da) == std::partial_ordering::less);
  TRUE((2._da <=> 1) == std::partial_ordering::greater);
  TRUE((1 <=> 2._da) == std::partial_ordering::less);
  TRUE((0._da <=> -0._da) == std::partial_ordering::equivalent);
  TRUE((nan <=> 1._da) == std::partial_ordering::unordered);
  TRUE((1 <=> nan) == std::partial_ordering::unordered);
  struct order { da price; long quantity;
                 auto operator<=>(const order &) const = default; };
  TRUE((order{1._da, 2} < order{1.1_da, 1}));
  TRUE((order{1._da, 2} == order{1.00_da, 2}));
  TRUE(!(order{nan, 2} == order{nan, 2}));
#endif
#ifdef __cpp_lib_three_way_comparison
  TRUE(std::strong_order(-0._da, 0._da) == std::strong_ordering::less);
  TRUE(std::strong_order(1._da, 1.0_da) == std::strong_ordering::equal);
  TRUE(std::strong_order(nan, inf) == std::strong_ordering::greater);
  TRUE(std::strong_order(-nan, -inf) == std::strong_ordering::less);
#endif

  /* << as num_put formats a double */
  OUT("1.1", << 1.10_da);
  OUT("0.3", << 0.1_da + 0.2_da);
  OUT("1.23457e+06", << 1234567.89_da);
  OUT("1234567.89", << std::setprecision(17) << 1234567.89_da);
  OUT("1234567.89", << std::hexfloat << std::setprecision(2)
                    << 1234567.89_da);
  OUT("1.00 1.02", << std::fixed << std::setprecision(2) << 1.005_da
                   << ' ' << 1.015_da);
  OUT("1.5E+03", << std::scientific << std::uppercase
                 << std::setprecision(1) << 1500_da);
  OUT("+1.1 1.10000", << std::showpos << 1.1_da << std::noshowpos
                      << ' ' << std::showpoint << 1.1_da);
  OUT("inf INF nan -0", << inf << ' ' << std::uppercase << inf
                        << std::nouppercase << ' ' << nan << ' '
                        << -0._da);
  OUT("     1.1|1.1*****|-001.5|0001.5|    12",
      << std::setw(8) << 1.1_da << '|' << std::left
      << std::setfill('*') << std::setw(8) << 1.1_da << '|'
      << std::internal << std::setfill('0') << std::setw(6)
      << -1.5_da << '|' << std::setw(6) << 1.5_da << '|'
      << std::right << std::setfill(' ') << std::setw(5) << 1_da
      << 2_da);
  OUT("+001.5", << std::internal << std::showpos << std::setfill('0')
                << std::setw(6) << 1.5_da);
  /* a negative precision is 6, as for a double */
  OUT("1.500000", << std::fixed << std::setprecision(-1) << 1.5_da);
  {
    std::ostringstream o;
    o << std::fixed << std::setprecision(100) << 4e128_da;
    std::string t = o.str();
    TRUE(t.size() == 230 && t.compare(0, 2, "40") == 0
         && t.find_first_not_of('0', 1) == 129 && t[129] == '.'
         && t.find_first_not_of('0', 130) == std::string::npos);
    /* the least length that DA_FORMAT_SIZE_ does not hold */
    o.str("");
    o << std::setprecision(158) << 1_da;
    TRUE(o.str() == "1." + std::string(158, '0'));
  }

  /* >> as strtoda reads */
  const da strtoda_nan = strtoda("nan", nullptr);
  IN("1.10", 1.1_da, false, true, "");
  IN("  -0 x", -0._da, false, false, " x");
  IN(".5,", 0.5_da, false, false, ",");
  IN("1.", 1_da, false, true, "");
  IN("1.e5", 1e5_da, false, true, "");
  IN("1E+5x", 1e5_da, false, false, "x");
  IN("12345678901234567890123", 1.2345678901234568e22_da, false,
     true, "");
  IN("1e999 ", inf, false, false, " ");
  IN("-1e-999", -0._da, false, true, "");
  IN("inf", inf, false, true, "");
  IN("-Infinity;", -inf, false, false, ";");
  IN("NaN", strtoda_nan, false, true, "");
  IN("1e", 0_da, true, true, "");
  IN("1ex", 0_da, true, false, "x");
  IN("-", 0_da, true, true, "");
  IN(".", 0_da, true, true, "");
  IN("infin", 0_da, true, true, "");
  IN("nanx", strtoda_nan, false, false, "x");
  IN("abc", 0_da, true, false, "abc");
  IN("", 7_da, true, true, "");
  IN("   ", 7_da, true, true, "");
  {
    std::istringstream is("1.5 -2 3x");
    da a, b, c;
    is >> a >> b >> c;
    SAME(a, 1.5_da);
    SAME(b, -2_da);
    SAME(c, 3_da);
    TRUE(is.good());
  }

#ifdef __cpp_lib_format
  /* std::format as printf, but for {} */
  text(__LINE__, std::format("{}", 1.10_da), "1.1");
  text(__LINE__, std::format("{}", 1234567.89_da), "1234567.89");
  text(__LINE__, std::format("{}", 1e17_da), "1e+17");
  text(__LINE__, std::format("{}", 0.1_da + 0.2_da), "0.3");
  text(__LINE__, std::format("{:g}", 1234567.89_da), "1.23457e+06");
  text(__LINE__, std::format("{:.3}", 1234567.89_da), "1.23e+06");
  text(__LINE__, std::format("{:.2f} {:.2f}", 1.005_da, 1.015_da),
       "1.00 1.02");
  text(__LINE__, std::format("{:+.1E}", 1500_da), "+1.5E+03");
  text(__LINE__, std::format("{: } {:#g}", 1.1_da, 1.1_da),
       " 1.1 1.10000");
  /* without a type, # adds the point but no trailing zero */
  text(__LINE__, std::format("{:#} {:#} {:#} {:#} {:#}", 1_da, 1200_da,
                             0.5_da, 1e17_da, -0._da),
       "1. 1200. 0.5 1.e+17 -0.");
  text(__LINE__, std::format("{:#.3} {:#.3} {:#.3} {:#.0} {:#.3}", 1_da,
                             99.96_da, 1234_da, 1.5_da, 0.0001_da),
       "1. 100. 1.23e+03 2. 0.0001");
  text(__LINE__, std::format("{:+#06} {:#} {:#.3g}", 1_da, inf, 1_da),
       "+0001. inf 1.00");
  text(__LINE__, std::format("{} {:F} {} {}", inf, inf, nan, -0._da),
       "inf INF nan -0");
  text(__LINE__, std::format("{:8}|{:<8}|{:*^9}|{:08}|{:<08}|{:08}",
                             1.1_da, 1.1_da, 1.1_da, -1.5_da, 1.5_da,
                             -inf),
       "     1.1|1.1     |***1.1***|-00001.5|1.5     |    -inf");
  text(__LINE__, std::format("{:*^6}|{:-}|{:-}", 1.1_da, 1.5_da,
                             -1.5_da), "*1.1**|1.5|-1.5");
  text(__LINE__, std::format("{:\u00b7>6}", 1.5_da), "\u00b7\u00b7"
       "\u00b7" "1.5");
  text(__LINE__, std::format("{:{}.{}f}|{:{}}|{:.{}f}", 1.5_da, 6, 2,
                             2_da, 3u, 2.25_da, 1LL), "  1.50|  2|2.2");
  text(__LINE__, std::format("{1:.{0}f}", 3, 1.5_da), "1.500");
  /* text that reads as an alignment, after an empty specification */
  text(__LINE__, std::format("<{}>{:}^{}<", 1.5_da, 2_da, 3_da),
       "<1.5>2^3<");
  {
    std::string t = std::format("{:.100f}", 4e128_da);
    TRUE(t.size() == 230 && t.compare(0, 2, "40") == 0
         && t[129] == '.');
    t = std::format("{:.158f}", 1_da);
    TRUE(t == "1." + std::string(158, '0'));
  }
  TRUE(std::formatted_size("{:1000}", 1_da) == 1000);
  /* make_format_args takes lvalues */
  da one = 1_da;
  for (const char *f : {"{:{}}", "{:.{}}"})
    for (int bad : {-1})
      try {
        (void)std::vformat(f, std::make_format_args(one, bad));
        truth(__LINE__, false, f);
      }
      catch (const std::format_error &) {
        truth(__LINE__, true, f);
      }
  try {
    double d = 1.5;
    (void)std::vformat("{:{}}", std::make_format_args(one, d));
    TRUE(false);
  }
  catch (const std::format_error &) {
    TRUE(true);
  }
  for (const char *f : {"{:a}", "{:L}", "{:.}", "{:00}", "{:{>5}",
                        "{:5d}", "{:5x}"})
    try {
      (void)std::vformat(f, std::make_format_args(one));
      truth(__LINE__, false, f);
    }
    catch (const std::format_error &) {
      truth(__LINE__, true, f);
    }
#endif

  /* Generic code */
  SAME(norm(3._da, 4._da), 5._da);
  TRUE(norm(3., 4.) == 5.);
  TRUE(usable(1._da) && !usable(nan) && !usable(-inf));
  TRUE(std::max(1._da, 2._da) == 2 && std::min({3._da, 1._da}) == 1);
  {
    const int &d = limits::digits10;
    TRUE(std::max(d, limits::max_exponent10) == 128);
  }
  SAME(1 + limits::epsilon(), da_succ(1_da));

  std::hash<da> h;
  TRUE(h(0._da) == h(-0._da) && h(1.10_da) == h(1.1_da));
  {
    std::unordered_set<da> set = {1.10_da, 1.1_da, 0._da, -0._da,
                                  0.1_da + 0.2_da, 0.3_da};
    TRUE(set.size() == 3);
  }

  SAME(sqrt(2.25_da), 1.5_da);
  SAME(fma(1.0000000000000001_da, 1.0000000000000001_da,
           -1.0000000000000002_da), 1e-32_da);
  SAME(1.0000000000000001_da * 1.0000000000000001_da
       - 1.0000000000000002_da, 0._da);
  SAME(hypot(3._da, 4._da), 5._da);
  SAME(hypot(2._da, 3._da, 6._da), 7._da);
  SAME(hypot(1._da, 4._da, 5._da), 6.48074069840786_da);
  SAME(exp(0._da), 1._da);
  SAME(exp(1._da), 2.7182818284590452_da);
  SAME(expm1(-0._da), -0._da);
  SAME(expm1(1._da), 1.7182818284590452_da);
  SAME(log(1._da), 0._da);
  SAME(log(2._da), 0.6931471805599453_da);
  SAME(log1p(0._da), 0._da);
  SAME(log1p(-0.5_da), -0.6931471805599453_da);
  SAME(log10(1000._da), 3._da);
  SAME(exp10(2._da), 100._da);
  SAME(exp10m1(-1._da), -0.9_da);
  SAME(log10p1(9._da), 1._da);
  SAME(powr(6.25_da, 1.5_da), 15.625_da);
  TRUE(isnan(powr(-1._da, 2._da)) && isnan(powr(0._da, 0._da)));
  SAME(pow(-2._da, 3._da), -8._da);
  SAME(pow(-2._da, -2._da), 0.25_da);
  SAME(pow(-0._da, -1._da), -inf);
  SAME(pow(-inf, 0.5_da), inf);
  SAME(pow(-1._da, inf), 1._da);
  SAME(pow(nan, 0._da), 1._da);
  SAME(pow(0._da, 0._da), 1._da);
  TRUE(isnan(pow(-8._da, 0.5_da)));
  SAME(rootn(8._da, 3), 2._da);
  SAME(rootn(-0.001_da, 3), -0.1_da);
  TRUE(isnan(rootn(-4._da, 2)) && isnan(rootn(4._da, 0)));
  SAME(compoundn(0.05_da, 3), 1.157625_da);
  SAME(compoundn(0.25_da, -1), 0.8_da);
  SAME(compoundn(nan, 0), 1._da);
  TRUE(isnan(compoundn(-2._da, 1)));
  TRUE(isnan(compoundn(-2._da, 0)));
  SAME(remainder(5._da, 3._da), -1._da);
  SAME(fmod(5._da, 3._da), 2._da);
  SAME(fmod(-5._da, 3._da), -2._da);
  SAME(fmod(-6._da, 3._da), -0._da);
  SAME(fmod(5.5_da, inf), 5.5_da);
  TRUE(isnan(fmod(inf, 3._da)) && isnan(fmod(5._da, 0._da)));
  TRUE(ilogb(999._da) == 2 && ilogb(0.001_da) == -3);
  TRUE(ilogb(-0._da) == FP_ILOGB0 && ilogb(nan) == FP_ILOGBNAN
       && ilogb(-inf) == INT_MAX);
  SAME(logb(999._da), 2._da);
  SAME(logb(-0.001_da), -3._da);
  SAME(logb(1e-142_da), -142._da);
  SAME(logb(-0._da), -inf);
  SAME(logb(-inf), inf);
  SAME(logb(nan), nan);
  SAME(logb(-nan), -nan);
  SAME(scalbn(1.5_da, 2), 150._da);
  SAME(scalbn(150._da, -2), 1.5_da);
  SAME(scalbn(1e-142_da, 270), 1e128_da);
  SAME(scalbn(1e128_da, -270), 1e-142_da);
  SAME(scalbn(1._da, 1000), inf);
  SAME(scalbn(-1._da, INT_MIN), -0._da);
  SAME(scalbn(-1._da, INT_MAX), -inf);
  SAME(ldexp(3._da, 4), 48._da);
  SAME(ldexp(-3._da, -4), -0.1875_da);
  SAME(ldexp(1._da, 64), 1.8446744073709552e19_da);
  SAME(ldexp(1._da, 100), 1.2676506002282294e30_da);
  SAME(ldexp(1._da, -100), 7.888609052210118e-31_da);
  SAME(ldexp(1e-142_da, 900), inf);
  SAME(ldexp(-limits::max(), INT_MIN), -0._da);
  SAME(cbrt(-27._da), -3._da);
  SAME(cbrt(0.001_da), 0.1_da);
  SAME(cbrt(-0._da), -0._da);
  SAME(trunc(-2.5_da), -2._da);
  SAME(trunc(2.5_da), 2._da);
  SAME(floor(-2.5_da), -3._da);
  SAME(floor(2.5_da), 2._da);
  SAME(ceil(-2.5_da), -2._da);
  SAME(ceil(2.5_da), 3._da);
  SAME(round(-2.5_da), -3._da);
  SAME(round(2.5_da), 3._da);
  SAME(round(2.25_da), 2._da);
  SAME(roundeven(-2.5_da), -2._da);
  SAME(roundeven(3.5_da), 4._da);
  SAME(nearbyint(2.5_da), 2._da);
  SAME(rint(0.5_da), 0._da);
  SAME(ceil(-0.5_da), -0._da);
  SAME(trunc(-0.5_da), -0._da);
  SAME(floor(-inf), -inf);
  SAME(round(1e20_da), 1e20_da);
  TRUE(isnan(floor(nan)));
  TRUE(llround(-2.5_da) == -3 && llround(2.5_da) == 3);
  TRUE(llround(2.25_da) == 2);
  TRUE(llrint(2.5_da) == 2 && llrint(3.5_da) == 4);
  TRUE(llround(1e30_da) == INT64_MAX && llrint(-inf) == INT64_MIN);
  TRUE(llrint(nan) == -INT64_MAX);
  SAME(fminimum(-0._da, 0._da), -0._da);
  SAME(fmaximum(-0._da, 0._da), 0._da);
  TRUE(isnan(fminimum(nan, 1._da)) && isnan(fmaximum(1._da, nan)));
  SAME(fminimum_num(2._da, 1._da), 1._da);
  SAME(fmaximum_num(2._da, 1._da), 2._da);
  SAME(fminimum_num(-0._da, 0._da), -0._da);
  SAME(fmaximum_num(0._da, -0._da), 0._da);
  SAME(fminimum_num(nan, 1._da), 1._da);
  SAME(fmaximum_num(-inf, nan), -inf);
  TRUE(isnan(fminimum_num(nan, nan)) && isnan(fmaximum_num(nan, nan)));
  SAME(fmin(1._da, nan), 1._da);
  SAME(fmax(nan, -1._da), -1._da);
  SAME(fmin(0._da, -0._da), -0._da);
  SAME(fmax(-0._da, 0._da), 0._da);
  SAME(nextup(1._da), 1.0000000000000001_da);
  SAME(nextdown(1._da), 0.9999999999999999_da);
  SAME(nextafter(1._da, 2._da), 1.0000000000000001_da);
  SAME(nextafter(1._da, -inf), 0.9999999999999999_da);
  SAME(nextafter(1._da, 1._da), 1._da);
  SAME(nextafter(0._da, -0._da), -0._da);
  SAME(nextafter(limits::max(), inf), inf);
  TRUE(isnan(nextafter(nan, 1._da)) && isnan(nextafter(1._da, nan)));
  /* erf and tgamma go through long double, whose results C leaves
     to the library: only those that no error of it can change */
  SAME(erf(-0._da), -0._da);
  SAME(erf(10._da), 1._da);
  SAME(erf(-inf), -1._da);
  SAME(erf(-nan), -nan);
  SAME(tgamma(1._da), 1._da);
  SAME(tgamma(5._da), 24._da);
  SAME(tgamma(-0._da), -inf);
  SAME(tgamma(inf), inf);
  SAME(tgamma(87._da), inf);
  SAME(tgamma(-100.5_da), -0._da);
  SAME(tgamma(-99.5_da), 0._da);
  SAME(tgamma(-nan), -nan);
  TRUE(isnan(tgamma(-inf)) && isnan(tgamma(-2._da)));
  SAME(sin(1._da), 0.8414709848078965_da);
  SAME(cos(3._da), -0.9899924966004455_da);
  SAME(tan(-0._da), -0._da);
  SAME(tan(1._da), 1.5574077246549022_da);
  SAME(asin(1._da), 1.5707963267948966_da);
  SAME(acos(0.5_da), 1.0471975511965977_da);
  SAME(atan(-0._da), -0._da);
  SAME(atan(1._da), 0.7853981633974483_da);
  SAME(atan2(-0._da, -1._da), -3.1415926535897932_da);
  SAME(sind(30._da), 0.5_da);
  SAME(cosd(90._da), 0._da);
  SAME(tand(45._da), 1._da);
  SAME(asind(0.5_da), 30._da);
  SAME(acosd(0.5_da), 60._da);
  SAME(atan2d(-1._da, -1._da), -135._da);
  SAME(atan2d(1._da, -1._da), 135._da);
  /* the hyperbolic functions, composed: only their exact results,
     and an inequality that tells asinh from sinh */
  SAME(sinh(-0._da), -0._da);
  SAME(sinh(-inf), -inf);
  SAME(sinh(300._da), inf);
  SAME(cosh(-0._da), 1._da);
  SAME(cosh(-inf), inf);
  SAME(tanh(-0._da), -0._da);
  SAME(tanh(-inf), -1._da);
  SAME(asinh(-0._da), -0._da);
  SAME(asinh(inf), inf);
  TRUE(asinh(1._da) < 1);
  SAME(acosh(1._da), 0._da);
  SAME(acosh(inf), inf);
  SAME(atanh(-0._da), -0._da);
  SAME(atanh(-1._da), -inf);
  SAME(atanh(-nan), -nan);
  TRUE(isnan(acosh(0.5_da)) && isnan(atanh(2._da)));

  text(__LINE__, to_string(0.1_da + 0.2_da), "0.3");
  text(__LINE__, text_of(1e17_da), "1e+17");
  text(__LINE__, text_of(1.5_da) + text_of(15), "1.515");
  text(__LINE__, to_string(1.2345678901234568e17_da),
       "1.2345678901234568e+17");
  text(__LINE__, to_string(-0._da) + to_string(-inf) + to_string(nan),
       "-0-infnan");

#if __cplusplus >= 201703L
  {
    char b[300];
    auto chars = [&](std::to_chars_result r) {
      return r.ec == std::errc() ? std::string(b, r.ptr) : "error";
    };
    using std::chars_format;
    text(__LINE__, chars(to_chars(b, b + 300, 1.5e20_da)), "1.5e+20");
    text(__LINE__, chars(to_chars(b, b + 300, 1.5e20_da,
                                  chars_format::general)), "1.5e+20");
    text(__LINE__, chars(to_chars(b, b + 300, 1.5e20_da,
                                  chars_format::fixed)),
         "150000000000000000000");
    text(__LINE__, chars(to_chars(b, b + 300, 1e-5_da,
                                  chars_format::fixed)), "0.00001");
    text(__LINE__, chars(to_chars(b, b + 300, -1234.5_da,
                                  chars_format::scientific)),
         "-1.2345e+03");
    text(__LINE__, chars(to_chars(b, b + 300, 1e-142_da,
                                  chars_format::scientific)),
         "1e-142");
    text(__LINE__, chars(to_chars(b, b + 300, 0._da,
                                  chars_format::scientific)), "0e+00");
    text(__LINE__, chars(to_chars(b, b + 300, -0._da,
                                  chars_format::fixed)), "-0");
    text(__LINE__, chars(to_chars(b, b + 300, nan,
                                  chars_format::fixed)), "nan");
    text(__LINE__, chars(to_chars(b, b + 300, 1.005_da,
                                  chars_format::fixed, 2)), "1.00");
    text(__LINE__, chars(to_chars(b, b + 300, 1.5_da,
                                  chars_format::fixed, -1)),
         "1.500000");
    text(__LINE__, chars(to_chars(b, b + 300, 1234567.89_da,
                                  chars_format::general, 3)),
         "1.23e+06");
    text(__LINE__, chars(to_chars(b, b + 300, 1_da,
                                  chars_format::scientific, 0)),
         "1e+00");
    std::string t = chars(to_chars(b, b + 300, limits::max(),
                                   chars_format::fixed));
    TRUE(t.size() == 129 && t.compare(0, 17, "40031996687737742") == 0
         && t.find_first_not_of('0', 17) == std::string::npos);
    t = chars(to_chars(b, b + 300, 1_da, chars_format::fixed, 200));
    TRUE(t.size() == 202 && t.compare(0, 2, "1.") == 0
         && t.find_first_not_of('0', 2) == std::string::npos);
    t = chars(to_chars(b, b + 300, 1_da, chars_format::fixed, 158));
    TRUE(t == "1." + std::string(158, '0'));
    auto r = to_chars(b, b + 300, 1_da, chars_format::hex);
    TRUE(r.ec == std::errc::invalid_argument && r.ptr == b + 300);
    /* the text fits exactly, or not at all, and nothing is written
       after it */
    std::fill(b, b + 300, 'X');
    r = to_chars(b, b + 3, 1.5_da);
    TRUE(r.ec == std::errc() && r.ptr == b + 3
         && std::string(b, 4) == "1.5X");
    r = to_chars(b, b + 2, 1.5_da);
    TRUE(r.ec == std::errc::value_too_large && r.ptr == b + 2);
    std::fill(b, b + 300, 'X');
    r = to_chars(b, b + 202, 1_da, chars_format::fixed, 200);
    TRUE(r.ec == std::errc() && r.ptr == b + 202 && b[202] == 'X');
    r = to_chars(b, b + 201, 1_da, chars_format::fixed, 200);
    TRUE(r.ec == std::errc::value_too_large && r.ptr == b + 201);
  }
#endif

  /* The accumulator */
  {
    da_accumulator a;
    SAME(da(a), 0._da);
    a += 1e20_da;
    a += 1._da;
    a -= 1e20_da;
    SAME(da(a), 1._da);
    SAME(1e20_da + 1._da - 1e20_da, 0._da);
    da_accumulator b(1.0000000000000001_da);
    b.add_product(1.0000000000000001_da, 1.0000000000000001_da);
    b -= 1.0000000000000002_da;
    b -= 1.0000000000000001_da;
    SAME(da(b), 1e-32_da);
    da_accumulator c(3._da);
    SAME(da(c.half()), 1.5_da);
    SAME(da(c.times5()), 7.5_da);
    c += b;
    SAME(da_of_acc(&c), 7.5_da);
    da_accumulator d;
    d.add_product(3._da, 3._da).add_product(4._da, 4._da);
    SAME(sqrt(d), 5._da);
    std::vector<da> v = {1e20_da, 1._da, -1e20_da, 0.1_da};
    SAME(da_sum(v.begin(), v.end()), 1.1_da);
    SAME(std::accumulate(v.begin(), v.end(), da{}), 0.1_da);
    SAME(da_sum(v.begin(), v.begin()), 0._da);
  }

#if __cplusplus >= 201703L
  /* da_exactly, the flag being raised by the library */
  {
    da_inexact = 0;
    auto e = da_exactly([] { return 0.1_da + 0.2_da; });
    TRUE(e && e->r == (0.3_da).r && !da_inexact);
    e = da_exactly([] { return 1._da / 3._da; });
    TRUE(!e && da_inexact);
    e = da_exactly([] { return 1._da / 4._da; });
    TRUE(e && e->r == (0.25_da).r && da_inexact);
    da_inexact = 0;
    da x = 2._da;
    auto &rx = x;
    auto f = da_exactly([&]() -> da & { return rx; });
    TRUE(f && f->r == x.r);
    /* when f throws, the flag is up if it was before or f raised it */
    for (bool before : {false, true})
      for (bool raised : {false, true}) {
        bool caught = false;
        da_inexact = before;
        try {
          (void)da_exactly([=]() -> da {
            if (raised) (void)(1._da / 3._da);
            throw 1;
          });
        }
        catch (int) {
          caught = true;
        }
        TRUE(caught && !da_inexact == !(before || raised));
      }
  }
#endif

  std::printf("%ld checks, %ld failures\n", checks, failures);
  return failures != 0;
}
