/* The parts of dec-alpha.hpp that are not inline: the formatting that
   std::format, << and to_chars share, and the stream operators.
   C++11. */

#include <algorithm>
#include <climits>
#include <cstdio>
#include <istream>
#include <ostream>
#include <string>
#include "dec-alpha.hpp"

int da_format_(char *buf, size_t size, const da_format_spec_ &s, da x)
{
  /* The specification of da_snprintf: %.0d prints nothing for 0, the
     width of none, and . alone is the precision 0. */
  char f[32];
  int prec = s.type || s.precision >= 0 ? s.precision : 17;
  if (s.alt && !s.type) {
    /* # keeps the trailing zeros of g: those are left out by taking
       as the precision the number of digits written without # */
    char t[DA_FORMAT_SIZE_];
    da_format_(t, sizeof t, {'g', prec, 0, false, false, 0}, x);
    prec = 0;
    const char *p = t;
    for (char c = *p; c && c != 'e'; c = *p) {
      prec += c >= (prec ? '0' : '1') && c <= '9';
      p++;
    }
  }
  std::snprintf(f, sizeof f, "%s%s%s%.0d%s%.0d%c",
                s.sign == '+' ? "+" : s.sign == ' ' ? " " : "",
                s.alt ? "#" : "", s.zero ? "0" : "", s.width,
                prec < 0 ? "" : ".", prec < 0 ? 0 : prec,
                s.type ? s.type : 'g');
  return da_snprintf(buf, size, f, x);
}

/* The precision at which f or e writes x exactly, with no trailing
   zero: that of its last nonzero digit */
static int exact_precision(da x, char type)
{
  da_int64_and_exp p = int64_and_exp_of_da(x);
  if (!p.m || DA_INT64_AND_EXP_EXCEPTIONAL(p)) return 0;
  uint64_t m = p.m < 0 ? -uint64_t(p.m) : uint64_t(p.m);
  int e = p.e, digits = 1;
  for (; m % 10 == 0; m /= 10) e++;
  for (; m >= 10; m /= 10) digits++;
  return type == 'f' ? (e < 0 ? -e : 0) : digits - 1;
}

int da_to_chars_(char *first, char *last, da x, char type,
                 int precision)
{
  da_format_spec_ s = {type, precision, 0, false, false, 0};
  if (type && precision < 0)
    s.precision = exact_precision(x, type);
  char buf[DA_FORMAT_SIZE_];
  int n = da_format_(buf, sizeof buf, s, x);
  if (n < 0 || n > last - first) return -1;
  if (n < int(sizeof buf)) {
    std::copy(buf, buf + n, first);
    return n;
  }
  std::string big(size_t(n), 0);
  da_format_(&big[0], big.size() + 1, s, x);
  std::copy(big.begin(), big.end(), first);
  return n;
}

std::ostream &operator<<(std::ostream &os, da x)
{
  std::ostream::sentry ok(os);
  if (!ok) return os;
  typedef std::ios_base b;
  b::fmtflags fl = os.flags();
  bool up = fl & b::uppercase;
  std::streamsize p = os.precision();
  da_format_spec_ s = {up ? 'G' : 'g', 17, 0, false, false, 0};
  b::fmtflags ff = fl & b::floatfield;
  if (ff == b::fixed)
    s.type = up ? 'F' : 'f';
  else if (ff == b::scientific)
    s.type = up ? 'E' : 'e';
  else if (ff)
    p = 17; /* hexfloat */
  s.precision = p < 0 ? -1 : p > INT_MAX ? INT_MAX : int(p);
  s.sign = fl & b::showpos ? '+' : 0;
  s.alt = fl & b::showpoint;

  char buf[DA_FORMAT_SIZE_];
  std::string big;
  const char *t = buf;
  int n = da_format_(buf, sizeof buf, s, x);
  if (n < 0) {
    os.setstate(b::failbit);
    return os;
  }
  if (n >= int(sizeof buf)) {
    big.resize(size_t(n));
    da_format_(&big[0], big.size() + 1, s, x);
    t = big.data();
  }

  /* The padding, before the text, after it with left, and after the
     sign with internal */
  std::streamsize w = os.width(), pad = w > n ? w - n : 0;
  os.width(0);
  b::fmtflags adjust = fl & b::adjustfield;
  char c = t[0];
  int head = adjust == b::left ? n
    : adjust == b::internal && (c == '-' || c == '+' || c == ' ') ? 1
    : 0;
  std::streambuf *sb = os.rdbuf();
  char fill = os.fill();
  bool good = sb->sputn(t, head) == head;
  for (std::streamsize i = 0; good && i < pad; i++)
    good = sb->sputc(fill) != EOF;
  if (!good || sb->sputn(t + head, n - head) != n - head)
    os.setstate(b::badbit);
  return os;
}

std::istream &operator>>(std::istream &is, da &x)
{
  std::istream::sentry ok(is);
  if (!ok) return is;
  /* The longest prefix of the input that can begin what strtoda reads,
     by the stage reached, in an order that the tests use, and the
     letters that can follow an i or an n */
  enum { START, SIGN, INT, POINT, FRAC, E, E_SIGN, EXP, WORD } st
    = START;
  const char *word = "";
  std::string s;
  std::streambuf *sb = is.rdbuf();
  std::ios_base::iostate state = std::ios_base::goodbit;
  for (int i = sb->sgetc();; i = sb->snextc()) {
    if (i == EOF) {
      state = std::ios_base::eofbit;
      break;
    }
    char c = char(i), l = char(c | 0x20), w = *word;
    bool digit = c >= '0' && c <= '9', sign = c == '+' || c == '-';
    if (st == START && sign) st = SIGN;
    else if (st <= SIGN && digit) st = INT;
    else if (st <= SIGN && c == '.') st = POINT;
    else if (st <= SIGN && l == 'i') st = WORD, word = "nfinity";
    else if (st <= SIGN && l == 'n') st = WORD, word = "an";
    else if ((st == INT || st == FRAC) && digit) {}
    else if (st == INT && c == '.') st = FRAC;
    else if (st == POINT && digit) st = FRAC;
    else if ((st == INT || st == FRAC) && l == 'e') st = E;
    else if (st == E && sign) st = E_SIGN;
    else if (st >= E && st <= EXP && digit) st = EXP;
    else if (st == WORD && w && l == w) word++;
    else break;
    s += c;
  }
  char *end;
  x = strtoda(s.c_str(), &end);
  if (s.empty() || end != s.c_str() + s.size()) {
    x = da{};
    state |= std::ios_base::failbit;
  }
  is.setstate(state);
  return is;
}
