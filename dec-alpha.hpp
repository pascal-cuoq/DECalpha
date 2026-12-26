#ifndef DEC_ALPHA_HPP
#define DEC_ALPHA_HPP

/* DEC α in C++: the arithmetic operators and the comparisons of da,
   from C++11 on, <=> in C++20, and the literal suffix _da from C++14
   on. They are declared on the C type itself, in the global namespace,
   where argument-dependent lookup finds them from any namespace: a da
   stays an aggregate of 64 bits, passed in a register, which
   {DA_R(m, e)} initialises and da{} makes +0. Each operator calls the
   function of dec-alpha.h, and rounds once. For generic code, da has
   std::numeric_limits, std::hash and the functions of <cmath> that
   DEC α has, from C++11 on, and to_string, and to_chars from C++17
   on. da_accumulator gives da_acc operators, da_sum sums a sequence
   with one rounding, and da_exactly, from C++17 on, tells whether a
   computation rounded. The stream operators << and >>, from C++11 on,
   and std::format's formatting, where the library has std::format,
   are those of a floating type. The stream operators, std::format,
   to_string and to_chars need dec-alpha-cpp.cpp, ldexp, fmod, pow,
   nextafter, erf and tgamma compatibility.c, and sinh, cosh, tanh,
   asinh, acosh and atanh hyperbolic.c. */

#include <climits>
#include <cmath>
#include <functional>
#include <iosfwd>
#include <limits>
#include <string>
#include <type_traits>
#include "dec-alpha.h"
#include "compatibility.h"
#include "hyperbolic.h"
#ifdef __cpp_impl_three_way_comparison
#  include <compare>
#endif
#if __cplusplus >= 201703L
#  include <charconv>
#  include <optional>
#endif
#if __cplusplus >= 202002L
#  include <version>
#endif
#ifdef __cpp_lib_format
#  include <algorithm>
#  include <climits>
#  include <format>
#  include <utility>
#endif

/* -x and +x, constant expressions: -0._da is -0, -x being da_neg. */
constexpr da operator-(da x) { return da{x.r ^ DA_R_MINUS_ZERO}; }
constexpr da operator+(da x) { return x; }

/* An integer operand beside a da: of 64 bits at most for *,
   da_mul_int64 and da_mul_uint64 taking it with a single rounding,
   and of 32 bits at most for +, -, / and the comparisons, which
   da_of_int64 converts exactly, a wider one possibly rounded first.
   bool is not one, and neither is a floating type, whose 0.1 is not
   1/10: 0.1_da is. */
template <class T, class R> using da_if_int_ = typename
  std::enable_if<std::is_integral<T>::value
                 && sizeof (T) <= sizeof (int64_t)
                 && !std::is_same<T, bool>::value, R>::type;
template <class T, class R> using da_if_int32_ = typename
  std::enable_if<sizeof (T) <= sizeof (int32_t),
                 da_if_int_<T, R> >::type;

#define DA_ARITHMETIC_(op, f) \
  inline da operator op(da x, da y) { return f(x, y); } \
  template <class T> da_if_int32_<T, da> operator op(da x, T n) \
  { return f(x, da_of_int64(n)); } \
  template <class T> da_if_int32_<T, da> operator op(T n, da y) \
  { return f(da_of_int64(n), y); }
DA_ARITHMETIC_(+, da_add)
DA_ARITHMETIC_(-, da_sub)
DA_ARITHMETIC_(/, da_div)

inline da operator*(da x, da y) { return da_mul(x, y); }
template <class T> da_if_int_<T, da> operator*(da x, T n)
{
  return std::is_signed<T>::value
    ? da_mul_int64(x, static_cast<int64_t>(n), 0)
    : da_mul_uint64(x, static_cast<uint64_t>(n), 0);
}
template <class T> da_if_int_<T, da> operator*(T n, da y)
{
  return y * n;
}

/* x op= y for the y that x op y takes */
#define DA_COMPOUND_(op_eq, op) \
  template <class Y> auto operator op_eq(da &x, Y y) \
    -> decltype(x = x op y) { return x = x op y; }
DA_COMPOUND_(+=, +)
DA_COMPOUND_(-=, -)
DA_COMPOUND_(*=, *)
DA_COMPOUND_(/=, /)

/* IEEE 754's quiet comparisons, with da_compare: -0 == +0, and NaN
   is unordered, only != being true of it. > and >= swap the
   operands, DA_UNORDERED being positive. */
#define DA_COMPARISON_(op, a, b, rel) \
  inline bool operator op(da x, da y) { return da_compare(a, b) rel 0; } \
  template <class T> da_if_int32_<T, bool> operator op(da x, T n) \
  { return x op da_of_int64(n); } \
  template <class T> da_if_int32_<T, bool> operator op(T n, da y) \
  { return da_of_int64(n) op y; }
DA_COMPARISON_(==, x, y, ==)
DA_COMPARISON_(!=, x, y, !=)
DA_COMPARISON_(<, x, y, <)
DA_COMPARISON_(<=, x, y, <=)
DA_COMPARISON_(>, y, x, <)
DA_COMPARISON_(>=, y, x, <=)

#undef DA_ARITHMETIC_
#undef DA_COMPOUND_
#undef DA_COMPARISON_

#ifdef __cpp_impl_three_way_comparison
/* The same comparison as a partial order, which a defaulted <=> of a
   class with a da member needs. n <=> x is rewritten as x <=> n. */
inline std::partial_ordering operator<=>(da x, da y)
{
  int c = da_compare(x, y);
  return c == 0 ? std::partial_ordering::equivalent
    : c < 0 ? std::partial_ordering::less
    : c == 1 ? std::partial_ordering::greater
    : std::partial_ordering::unordered;
}
template <class T> da_if_int32_<T, std::partial_ordering>
operator<=>(da x, T n)
{
  return x <=> da_of_int64(n);
}
/* IEEE 754's totalOrder, which std::strong_order applies to a double,
   and finds here for a da. */
inline std::strong_ordering strong_order(da x, da y)
{
  return da_total_order(x, y) <=> 0;
}
#endif

#if __cpp_constexpr >= 201304L
/* The literal suffix _da: 1.10_da, 0._da, 1e-142_da or 1'000.25_da is
   the da of exactly that decimal value, as a constant expression, or
   compilation fails: when the value would be rounded, having too many
   digits or too few for a subnormal, when it is beyond the largest
   finite value, and when the literal is hexadecimal, binary or octal.
   The sign is not part of a C++ literal: -1.10_da is -(1.10_da). */
struct da_literal_ { uint64_t r; int error; };

constexpr da_literal_ da_literal_parse_(const char *s)
{
  /* The value is m × 10^(z + x): z zeros follow m, and a point
     takes one from x for each digit after it. */
  uint64_t m = 0;
  int z = 0, x = 0, point = 0;
  const char *start = s;
  char c = *s;
  for (; c >= '0' && c <= '9' || c == '.' || c == '\''; c = *s) {
    if (c == '.')
      point = 1;
    else if (c != '\'') {
      x -= point;
      if (c == '0')
        z++;
      else {
        for (; z >= 0; z--) {
          if (m > DA_DECADE_HI / 10) return {0, 2};
          m *= 10;
        }
        z = 0;
        m += static_cast<uint64_t>(c - '0');
        if (m > DA_DECADE_HI) return {0, 2};
      }
    }
    s++;
  }
  /* 0 is the only decimal integer literal that starts with 0 */
  if (!c && *start == '0' && s - start > 1 && !point)
    return {0, 1};
  int e = 0, minus = 0;
  if (c == 'e' || c == 'E') {
    s++;
    c = *s;
    if (c == '+' || c == '-') {
      minus = c == '-';
      s++;
      c = *s;
    }
    for (; c >= '0' && c <= '9' || c == '\''; c = *s) {
      if (c != '\'' && e < 100000) e = 10 * e + (c - '0');
      s++;
    }
  }
  if (c) return {0, 1};
  if (!m) return {0, 0};
  x += z + (minus ? -e : e);
  for (; m < DA_DECADE_LO && x > -142; x--)
    m *= 10;
  for (; x < -142; x++) {
    if (m % 10) return {0, 2};
    m /= 10;
  }
  if (x > 112) return {0, 3};
  return {(static_cast<uint64_t>(x + 142) << 55) + m, 0};
}

/* The characters in an array whose lifetime is that of the constant
   evaluation */
template <char... cs> constexpr da_literal_ da_literal_chars_()
{
  const char s[] = {cs..., 0};
  return da_literal_parse_(s);
}

template <char... cs> constexpr da operator""_da()
{
  constexpr da_literal_ l = da_literal_chars_<cs...>();
  static_assert(l.error != 1, "_da: the literal must be decimal");
  static_assert(l.error != 2, "_da: the value would be rounded");
  static_assert(l.error != 3,
                "_da: the value is beyond the largest finite value");
  return da{l.r};
}
#endif

/* The limits of da: 16 digits, of which a decade holds 16 or 17,
   max_digits10 writing any da exactly, and IEEE 754's exponents of
   radix 10: 1e-126 is the least normal power of ten, the first above
   DA_R_MIN, and 1e128 the greatest finite one. NaNs are neither
   quiet nor signalling: signaling_NaN() is quiet_NaN(). Without an
   underflow flag, tinyness_before has no meaning, and is false. The
   members are those of a class template, whose static data members,
   which C++11 and C++14 need defined where one is bound to a
   reference, as by std::max, can be defined here. */
template <class = void> class da_limits_ {
public:
  static constexpr bool is_specialized = true;
  static constexpr da min() noexcept { return da{DA_R_MIN}; }
  static constexpr da max() noexcept { return da{DA_R_MAX}; }
  static constexpr da lowest() noexcept
  {
    return da{DA_R_MAX | DA_R_MINUS_ZERO};
  }
  static constexpr int digits = 16;
  static constexpr int digits10 = 16;
  static constexpr int max_digits10 = 17;
  static constexpr bool is_signed = true;
  static constexpr bool is_integer = false;
  static constexpr bool is_exact = false;
  static constexpr int radix = 10;
  static constexpr da epsilon() noexcept { return da{DA_R(1, -16)}; }
  static constexpr da round_error() noexcept
  {
    return da{DA_R(5, -1)};
  }
  static constexpr int min_exponent = -125;
  static constexpr int min_exponent10 = -126;
  static constexpr int max_exponent = 129;
  static constexpr int max_exponent10 = 128;
  static constexpr bool has_infinity = true;
  static constexpr bool has_quiet_NaN = true;
  static constexpr bool has_signaling_NaN = false;
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wdeprecated-declarations"
  static constexpr std::float_denorm_style has_denorm
    = std::denorm_present;
#pragma GCC diagnostic pop
  static constexpr bool has_denorm_loss = false;
  static constexpr da infinity() noexcept
  {
    return da{DA_R_INFINITY};
  }
  static constexpr da quiet_NaN() noexcept { return da{DA_R_NAN}; }
  static constexpr da signaling_NaN() noexcept
  {
    return da{DA_R_NAN};
  }
  static constexpr da denorm_min() noexcept
  {
    return da{DA_R_TRUE_MIN};
  }
  static constexpr bool is_iec559 = false;
  static constexpr bool is_bounded = true;
  static constexpr bool is_modulo = false;
  static constexpr bool traps = false;
  static constexpr bool tinyness_before = false;
  static constexpr std::float_round_style round_style
    = std::round_to_nearest;
};

#if __cplusplus < 201703L
#define DA_LIMIT_(type, name) \
  template <class T> constexpr type da_limits_<T>::name;
DA_LIMIT_(bool, is_specialized)
DA_LIMIT_(int, digits)
DA_LIMIT_(int, digits10)
DA_LIMIT_(int, max_digits10)
DA_LIMIT_(bool, is_signed)
DA_LIMIT_(bool, is_integer)
DA_LIMIT_(bool, is_exact)
DA_LIMIT_(int, radix)
DA_LIMIT_(int, min_exponent)
DA_LIMIT_(int, min_exponent10)
DA_LIMIT_(int, max_exponent)
DA_LIMIT_(int, max_exponent10)
DA_LIMIT_(bool, has_infinity)
DA_LIMIT_(bool, has_quiet_NaN)
DA_LIMIT_(bool, has_signaling_NaN)
DA_LIMIT_(std::float_denorm_style, has_denorm)
DA_LIMIT_(bool, has_denorm_loss)
DA_LIMIT_(bool, is_iec559)
DA_LIMIT_(bool, is_bounded)
DA_LIMIT_(bool, is_modulo)
DA_LIMIT_(bool, traps)
DA_LIMIT_(bool, tinyness_before)
DA_LIMIT_(std::float_round_style, round_style)
#undef DA_LIMIT_
#endif

namespace std {
template <> class numeric_limits<da> : public da_limits_<> {};

/* A hash that agrees with ==: each value has one representation, but
   for the zeros, which hash alike. */
template <> struct hash<da> {
  size_t operator()(da x) const noexcept
  {
    return hash<uint64_t>()(x.r << 1 ? x.r : 0);
  }
};
}

/* The functions of <cmath> that DEC α has, which argument-dependent
   lookup finds where generic code calls them after using std::sqrt
   and the like, each the function of dec-alpha.h,
   compatibility.h or hyperbolic.h of the same meaning.
   IEEE 754's minimum and maximum, which return a NaN operand, take
   C23's names fminimum and fmaximum, fmin and fmax returning the
   other operand. nextup, nextdown, exp10, exp10m1, log10p1, powr,
   rootn and compoundn are C23's too; rootn and compoundn take an
   int32_t n, as da_rootn and da_compound do, where C23 takes a long
   long, and an n of another type fails to compile rather than be
   converted. sin, cos, tan, asin, acos, atan and atan2 take and
   return radians, as those of <cmath> do, and sind, cosd, tand,
   asind, acosd and atan2d degrees, as in Fortran and MATLAB. */
constexpr da abs(da x) { return da{x.r & ~DA_R_MINUS_ZERO}; }
constexpr da fabs(da x) { return abs(x); }
constexpr da copysign(da x, da y)
{
  return da{x.r & ~DA_R_MINUS_ZERO | y.r & DA_R_MINUS_ZERO};
}
constexpr bool signbit(da x) { return x.r >> 63; }
constexpr bool isnan(da x)
{
  return (x.r & ~DA_R_MINUS_ZERO) > DA_R_INFINITY;
}
constexpr bool isinf(da x)
{
  return (x.r & ~DA_R_MINUS_ZERO) == DA_R_INFINITY;
}
constexpr bool isfinite(da x)
{
  return (x.r & ~DA_R_MINUS_ZERO) < DA_R_INFINITY;
}
constexpr bool isnormal(da x)
{
  return (x.r & ~DA_R_MINUS_ZERO) - DA_R_MIN < DA_R_INFINITY - DA_R_MIN;
}
constexpr int fpclassify(da x)
{
  return abs(x).r == 0 ? FP_ZERO
    : abs(x).r < DA_R_MIN ? FP_SUBNORMAL
    : abs(x).r < DA_R_INFINITY ? FP_NORMAL
    : abs(x).r == DA_R_INFINITY ? FP_INFINITE : FP_NAN;
}
inline da sqrt(da x) { return da_sqrt(x); }
inline da fma(da x, da y, da z) { return da_fma(x, y, z); }
inline da hypot(da x, da y) { return da_hypot(x, y); }
inline da hypot(da x, da y, da z) { return da_hypot3(x, y, z); }
inline da exp(da x) { return da_exp(x); }
inline da expm1(da x) { return da_expm1(x); }
inline da log(da x) { return da_log(x); }
inline da log1p(da x) { return da_log1p(x); }
inline da log10(da x) { return da_log10(x); }
inline da exp10(da x) { return da_exp10(x); }
inline da exp10m1(da x) { return da_exp10m1(x); }
inline da log10p1(da x) { return da_log10p1(x); }
inline da powr(da x, da y) { return da_powr(x, y); }
inline da pow(da x, da y) { return da_pow(x, y); }
inline da rootn(da x, int32_t n) { return da_rootn(x, n); }
inline da cbrt(da x) { return da_cbrt(x); }
template <class I> da rootn(da, I) = delete;
inline da compoundn(da x, int32_t n) { return da_compound(x, n); }
template <class I> da compoundn(da, I) = delete;
inline da remainder(da x, da y) { return da_remainder(x, y); }
inline da fmod(da x, da y) { return da_fmod(x, y); }
inline da erf(da x) { return da_erf(x); }
inline da tgamma(da x) { return da_tgamma(x); }
/* da_ilogb gives INT_MIN for zeros and -INT_MAX for NaN, where C++
   gives FP_ILOGB0, INT_MIN or -INT_MAX, and FP_ILOGBNAN, INT_MIN or
   INT_MAX: the tests are on the result, which no finite x gives, and
   are folded away where the constants agree. */
inline int ilogb(da x)
{
  int l = da_ilogb(x);
  if (FP_ILOGB0 != INT_MIN && l == INT_MIN) return FP_ILOGB0;
  if (FP_ILOGBNAN != -INT_MAX && l == -INT_MAX) return FP_ILOGBNAN;
  return l;
}
/* 0 gives -inf, an infinity +inf and a NaN itself, as for a double */
inline da logb(da x)
{
  return x.r << 1 == 0 ? da{DA_R_INFINITY | DA_R_MINUS_ZERO}
    : isnan(x) ? x : isinf(x) ? abs(x) : da_of_int64(da_ilogb(x));
}
/* x × 10^n: past ±2^29, the bounds of da_mul_int64, the result is
   already infinite or zero */
inline da scalbn(da x, int n)
{
  return n >= 0 && n <= 254 ? da_scaleup(x, n)
    : n < 0 && n >= -255 ? da_scaledown(x, n)
    : da_mul_int64(x, 1, n < -(1 << 29) ? -(1 << 29)
                         : n > 1 << 29 ? 1 << 29 : n);
}
/* x × 2^n, rounded once, 2 being no power of ten */
inline da ldexp(da x, int n) { return da_ldexp(x, n); }
/* Rounding to an integer: the current rounding mode of nearbyint, rint
   and llrint is ties to even, the only one of da. llround and llrint
   saturate as int64_of_da does, where C leaves the result
   unspecified. */
inline da trunc(da x) { return da_quantize(x, 0, DA_TOWARD_ZERO); }
inline da floor(da x) { return da_quantize(x, 0, DA_TOWARD_NEGATIVE); }
inline da ceil(da x) { return da_quantize(x, 0, DA_TOWARD_POSITIVE); }
inline da round(da x) { return da_quantize(x, 0, DA_TIES_TO_AWAY); }
inline da roundeven(da x) { return da_quantize(x, 0, DA_TIES_TO_EVEN); }
inline da nearbyint(da x) { return roundeven(x); }
inline da rint(da x) { return roundeven(x); }
inline long long llround(da x)
{
  return int64_of_da(x, 0, DA_TIES_TO_AWAY);
}
inline long long llrint(da x)
{
  return int64_of_da(x, 0, DA_TIES_TO_EVEN);
}
inline da fminimum(da x, da y) { return da_min(x, y); }
inline da fmaximum(da x, da y) { return da_max(x, y); }
/* IEEE 754's minimumNumber and maximumNumber, which return the other
   operand when one is NaN: with no signalling NaN in DEC α, they are
   also fmin and fmax, whose result for two zeros C leaves open. */
inline da fminimum_num(da x, da y)
{
  return isnan(y) ? x : isnan(x) ? y : da_min(x, y);
}
inline da fmaximum_num(da x, da y)
{
  return isnan(y) ? x : isnan(x) ? y : da_max(x, y);
}
inline da fmin(da x, da y) { return fminimum_num(x, y); }
inline da fmax(da x, da y) { return fmaximum_num(x, y); }
inline da nextup(da x) { return da_succ(x); }
inline da nextdown(da x) { return da_pred(x); }
inline da nextafter(da x, da y) { return da_nextafter(x, y); }
inline da sin(da x) { return da_sin(x); }
inline da cos(da x) { return da_cos(x); }
inline da tan(da x) { return da_tan(x); }
inline da asin(da x) { return da_asin(x); }
inline da acos(da x) { return da_acos(x); }
inline da atan(da x) { return da_atan(x); }
inline da atan2(da y, da x) { return da_atan2(y, x); }
inline da sind(da x) { return da_sind(x); }
inline da cosd(da x) { return da_cosd(x); }
inline da tand(da x) { return da_tand(x); }
inline da asind(da x) { return da_asind(x); }
inline da acosd(da x) { return da_acosd(x); }
inline da atan2d(da y, da x) { return da_atan2d(y, x); }
/* composed, within the units in the last place of hyperbolic.h */
inline da sinh(da x) { return da_sinh(x); }
inline da cosh(da x) { return da_cosh(x); }
inline da tanh(da x) { return da_tanh(x); }
inline da asinh(da x) { return da_asinh(x); }
inline da acosh(da x) { return da_acosh(x); }
inline da atanh(da x) { return da_atanh(x); }

/* A da_acc with operators, which the functions of dec-alpha.h take
   as a da_acc: it starts at +0 or at a da, adds a da, its negation or
   another accumulator, and a product with add_product, and rounds
   once at the conversion to da, or at sqrt. */
struct da_accumulator : da_acc {
  da_accumulator() : da_acc() {}
  explicit da_accumulator(da x) : da_acc() { da_acc_set_da(this, x); }
  da_accumulator &operator+=(da x)
  {
    da_acc_add_da(this, x);
    return *this;
  }
  da_accumulator &operator-=(da x) { return *this += -x; }
  da_accumulator &operator+=(const da_acc &a)
  {
    da_acc_add(this, &a);
    return *this;
  }
  da_accumulator &add_product(da x, da y)
  {
    da_acc p;
    da_acc_mul(&p, x, y);
    return *this += p;
  }
  da_accumulator &half()
  {
    da_acc_half(this);
    return *this;
  }
  da_accumulator &times5()
  {
    da_acc_times5(this);
    return *this;
  }
  explicit operator da() const { return da_of_acc(this); }
};
inline da sqrt(const da_acc &a) { return da_acc_sqrt(&a); }

/* The sum of the da from first to last, rounded once, as the
   accumulator rounds it, where std::accumulate rounds each addition:
   the sum of 1e20, 1 and -1e20 is 1, not 0. +0 for none. */
template <class It> da da_sum(It first, It last)
{
  da_accumulator a;
  for (; first != last; ++first)
    a += *first;
  return da(a);
}

#if __cplusplus >= 201703L
/* What f() returns, or nothing when the inexact flag rose during the
   call, which needs the library objects that raise it (see the
   README): with the others, it never rises. The flag is down while f
   runs, and after the call, exception or not, it is up if it was
   before or f raised it. */
template <class F> auto da_exactly(F &&f)
  -> std::optional<typename std::decay<decltype(f())>::type>
{
  struct restore {
    int saved;
    ~restore() { da_inexact |= saved; }
  } r = {da_inexact};
  da_inexact = 0;
  auto v = f();
  if (da_inexact) return std::nullopt;
  return v;
}
#endif

/* What da_format_ formats: the conversion of da_snprintf, f, F, e, E,
   g or G, or 0 for g with 17 significant digits, every da's exact
   value, when there is no precision; the precision, -1 for none; the
   sign, '+', ' ' or 0 for none on positive values; the flag #, which
   with the type 0 writes the point but no trailing zero; and the flag
   0, which pads with zeros after the sign to the width. */
struct da_format_spec_ {
  char type;
  int precision;
  char sign;
  bool alt, zero;
  int width;
};

/* x as da_snprintf formats it with the conversion, the precision, the
   flags and the width of s, and its result: the length, buf getting
   at most size - 1 characters and a terminator, or -1 when the text
   would be longer than INT_MAX. DA_FORMAT_SIZE_ holds any text with
   no width and no precision above 6, f of -DA_R_MAX writing 137
   characters. */
int da_format_(char *buf, size_t size, const da_format_spec_ &s, da x);
#define DA_FORMAT_SIZE_ 160

/* The text of {}, every da's exact value, for to_string(x), which
   argument-dependent lookup finds after using std::to_string: "0.3",
   "1e+17", "-0", "inf", "nan", as std::to_string writes a double from
   C++26 on, where it was printf's %f before. */
inline std::string to_string(da x)
{
  char buf[DA_FORMAT_SIZE_];
  da_format_spec_ s = {0, -1, 0, false, false, 0};
  return std::string(buf, static_cast<size_t>(
                              da_format_(buf, sizeof buf, s, x)));
}

/* x written as by da_format_ with the conversion type, f, e or g, or
   0 for the text of {}, and the precision, -1 for the one at which f
   or e writes x exactly, with no trailing zero: its length, at most
   last - first, written from first with no terminator, or -1 when it
   would be longer. */
int da_to_chars_(char *first, char *last, da x, char type,
                 int precision);

#if __cplusplus >= 201703L
/* std::to_chars for a da, which argument-dependent lookup finds after
   using std::to_chars: without a format, the text of {}, every da's
   exact value, which general gives too; with fixed or scientific,
   the exact value too, with as many digits as it has, as printf's f
   or e write it ("0.00001", "1.5e+20"); with a precision, printf's f,
   e or g, a negative precision being 6. errc::value_too_large, ptr
   being last, when the text would be longer than last - first, and
   errc::invalid_argument for hex, which has no decimal counterpart. */
inline std::to_chars_result
da_to_chars_result_(char *first, char *last, int n)
{
  if (n < 0) return {last, std::errc::value_too_large};
  return {first + n, std::errc()};
}

constexpr char da_chars_format_(std::chars_format f)
{
  return f == std::chars_format::fixed ? 'f'
    : f == std::chars_format::scientific ? 'e'
    : f == std::chars_format::general ? 'g' : 0;
}

inline std::to_chars_result to_chars(char *first, char *last, da x)
{
  return da_to_chars_result_(first, last,
                             da_to_chars_(first, last, x, 0, -1));
}

inline std::to_chars_result
to_chars(char *first, char *last, da x, std::chars_format fmt)
{
  char t = da_chars_format_(fmt);
  if (!t) return {last, std::errc::invalid_argument};
  return da_to_chars_result_(first, last,
    da_to_chars_(first, last, x, t == 'g' ? 0 : t, -1));
}

inline std::to_chars_result
to_chars(char *first, char *last, da x, std::chars_format fmt,
         int precision)
{
  char t = da_chars_format_(fmt);
  if (!t) return {last, std::errc::invalid_argument};
  return da_to_chars_result_(first, last,
    da_to_chars_(first, last, x, t, precision < 0 ? 6 : precision));
}
#endif

/* Output as num_put formats a double, from the flags, the precision,
   the width and the fill of the stream: fixed is f, scientific e,
   their absence g, and both, hexfloat, which has no decimal
   counterpart, g with 17 digits, the exact value, whatever the
   precision; uppercase gives F, E or G, showpos the sign + and
   showpoint the flag #. left, right and internal place the padding,
   internal after the sign. The point is a point, whatever the
   locale. */
std::ostream &operator<<(std::ostream &os, da x);

/* Input of what strtoda reads, after the whitespace that the sentry
   skips: the longest prefix of the input that can begin a number is
   taken, and x is set to its value when strtoda reads all of it, to
   +0 otherwise, failbit being set then, as by num_get. Unlike
   num_get, it reads inf, infinity and nan, as << writes them, and a
   value beyond the largest finite one gives an infinity without
   failbit, as strtoda does. */
std::istream &operator>>(std::istream &is, da &x);

#ifdef __cpp_lib_format
/* std::format's {} of a da, and its {:spec}, spec being as for a
   floating type: [[fill]align][sign][#][0][width][.precision][type],
   width and precision possibly {} or {n}. type is f, F, e, E, g or G,
   with the meaning of printf, or none: g with the precision when there
   is one, and otherwise g with 17 digits, which writes the exact
   value, as {} writes the shortest text that reads back as the value
   for double. # always writes the point, and keeps the trailing zeros
   of g and G, not those of none. a, A and L are rejected: there is no
   hexadecimal form, and the point is a point, whatever the locale. */
template <> struct std::formatter<da, char> {
  da_format_spec_ spec_ = {0, -1, 0, false, false, 0};
  char fill_[4] = {' '};
  int fill_size_ = 1;
  char align_ = 0;
  int width_ = 0, width_arg_ = -1, precision_arg_ = -1;

  constexpr format_parse_context::iterator
  parse(format_parse_context &ctx)
  {
    auto p = ctx.begin(), end = ctx.end();
    char c = p != end ? *p : '}';
    /* The fill, one character of 1 to 4 bytes in UTF-8, before an
       alignment. A } ends the specification: what follows it, up
       to end, is the rest of the format string. */
    int k = (c & 0xe0) == 0xc0 ? 2 : (c & 0xf0) == 0xe0 ? 3
      : (c & 0xf8) == 0xf0 ? 4 : 1;
    char a = c != '}' && end - p > k ? p[k] : '}';
    if (is_align_(a)) {
      if (c == '{')
        throw format_error("the fill of a da cannot be { or }");
      for (int i = 0; i < k; i++)
        fill_[i] = p[i];
      fill_size_ = k;
      p += k;
      c = a;
    }
    if (is_align_(c)) {
      align_ = c;
      p++;
      c = p != end ? *p : '}';
    }
    if (c == '+' || c == ' ' || c == '-') {
      spec_.sign = c == '-' ? 0 : c;
      p++;
      c = p != end ? *p : '}';
    }
    if (c == '#') {
      spec_.alt = true;
      p++;
      c = p != end ? *p : '}';
    }
    /* 0 pads after the sign, unless there is an alignment */
    if (c == '0') {
      spec_.zero = !align_;
      p++;
      c = p != end ? *p : '}';
    }
    if (c >= '1' && c <= '9' || c == '{')
      p = number_(ctx, p, end, width_, width_arg_);
    c = p != end ? *p : '}';
    if (c == '.') {
      p++;
      c = p != end ? *p : '}';
      if (!(c >= '0' && c <= '9' || c == '{'))
        throw format_error("missing precision of a da");
      p = number_(ctx, p, end, spec_.precision, precision_arg_);
      c = p != end ? *p : '}';
    }
    if (c == 'f' || c == 'F' || c == 'e' || c == 'E' || c == 'g'
        || c == 'G') {
      spec_.type = c;
      p++;
      c = p != end ? *p : '}';
    }
    if (c != '}')
      throw format_error("invalid format of a da");
    return p;
  }

  template <class Ctx> typename Ctx::iterator
  format(da x, Ctx &ctx) const
  {
    da_format_spec_ s = spec_;
    int width = width_arg_ < 0 ? width_ : arg_(ctx.arg(width_arg_));
    if (precision_arg_ >= 0)
      s.precision = arg_(ctx.arg(precision_arg_));
    /* zero-padding by da_format_, any other padding here */
    if (s.zero) {
      s.width = width;
      width = 0;
    }
    char buf[DA_FORMAT_SIZE_];
    std::string big;
    const char *t = buf;
    int n = da_format_(buf, sizeof buf, s, x);
    if (n < 0)
      throw format_error("a da formatted beyond INT_MAX characters");
    if (n >= static_cast<int>(sizeof buf)) {
      big.resize(static_cast<size_t>(n));
      da_format_(&big[0], big.size() + 1, s, x);
      t = big.data();
    }
    int pad = width > n ? width - n : 0;
    int before = align_ == '<' ? 0 : align_ == '^' ? pad / 2 : pad;
    auto out = ctx.out();
    for (int i = 0; i < before; i++)
      out = std::copy(fill_, fill_ + fill_size_, out);
    out = std::copy(t, t + n, out);
    for (int i = before; i < pad; i++)
      out = std::copy(fill_, fill_ + fill_size_, out);
    return out;
  }

private:
  static constexpr bool is_align_(char c)
  {
    return c == '<' || c == '>' || c == '^';
  }

  /* A width or a precision: digits, which go to v, or a replacement
     field {} or {n}, whose argument number goes to arg */
  static constexpr const char *
  number_(format_parse_context &ctx, const char *p, const char *end,
          int &v, int &arg)
  {
    char c = *p;
    bool nested = c == '{';
    if (nested) {
      p++;
      c = p != end ? *p : 0;
      if (c == '}') {
        arg = static_cast<int>(ctx.next_arg_id());
        return p + 1;
      }
    }
    int n = 0;
    for (; c >= '0' && c <= '9'; c = p != end ? *p : 0) {
      if (n > (INT_MAX - (c - '0')) / 10)
        throw format_error("width or precision beyond INT_MAX");
      n = 10 * n + (c - '0');
      p++;
    }
    if (!nested) {
      v = n;
      return p;
    }
    if (c != '}')
      throw format_error("invalid argument number in a da format");
    ctx.check_arg_id(static_cast<size_t>(n));
    arg = n;
    return p + 1;
  }

  /* The value of a width or precision argument: an integer, from 0 to
     INT_MAX */
  template <class A> static int arg_(A a)
  {
    auto f = [](auto v) -> int {
      using T = decltype(v);
      if constexpr (std::is_integral_v<T> && !std::is_same_v<T, bool>
                    && !std::is_same_v<T, char>) {
        if (std::cmp_less(v, 0) || std::cmp_greater(v, INT_MAX))
          throw format_error("width or precision out of range");
        return static_cast<int>(v);
      }
      else
        throw format_error("width or precision not an integer");
    };
    /* the member from C++26 on, where the function is deprecated, but
       __cpp_lib_format can still be below 202306, as in libc++ 21 */
    if constexpr (requires { a.visit(f); })
      return a.visit(f);
    else
      return visit_format_arg(f, a);
  }
};
#endif

#endif
