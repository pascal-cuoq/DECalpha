/* What calc.c uses of dec-alpha.h, on _Decimal64 instead: arithmetic
   and comparisons from libgcc, the rest from Intel's Decimal
   Floating-Point Math Library, whose variant 011 passes arguments by
   value and keeps the rounding mode and flags global, as libgcc does,
   so that both can be linked together:

     gcc -O2 -DDECIMAL64 -I<intel>/include calc.c \
       <intel>/lib/libbidgcc011.a -lm -o calc-decimal64

   Only the arguments that calc.c passes are supported: int64_of_da
   with e = 0 and both functions with ties to even, the default
   rounding mode. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define DECIMAL_CALL_BY_REFERENCE 0
#define DECIMAL_GLOBAL_ROUNDING 1
#define DECIMAL_GLOBAL_EXCEPTION_FLAGS 1
#include "bid_conf.h"
#include "bid_functions.h"

typedef _Decimal64 da;
#define DA_TIES_TO_EVEN 0
#define DA_STRING_SIZE 25

static inline BID_UINT64 bits(da x)
{
  BID_UINT64 u;
  memcpy(&u, &x, sizeof u);
  return u;
}

static inline da dec(BID_UINT64 u)
{
  da x;
  memcpy(&x, &u, sizeof x);
  return x;
}

static inline da da_add(da x, da y) { return x + y; }
static inline da da_sub(da x, da y) { return x - y; }
static inline da da_mul(da x, da y) { return x * y; }
static inline da da_div(da x, da y) { return x / y; }
static inline da da_of_int64(int64_t i) { return i; }
static inline da da_of_uint64(uint64_t i) { return i; }

static inline int da_compare(da x, da y)
{
  return x < y ? -1 : x > y ? 1 : x == y ? 0 : 2;
}

static inline da da_fma(da x, da y, da z)
{
  return dec(bid64_fma(bits(x), bits(y), bits(z)));
}

/* The product of two numbers of 16 digits is exact in decimal128,
   and bid64qd_div rounds its quotient once to decimal64. */
static inline da da_muldiv(da x, da y, da z)
{
  return dec(bid64qd_div(bid128dd_mul(bits(x), bits(y)), bits(z)));
}

static inline da da_sqrt(da x) { return dec(bid64_sqrt(bits(x))); }
static inline da da_sin(da x) { return dec(bid64_sin(bits(x))); }
static inline da da_cos(da x) { return dec(bid64_cos(bits(x))); }
static inline da da_exp(da x) { return dec(bid64_exp(bits(x))); }
static inline da da_log(da x) { return dec(bid64_log(bits(x))); }

/* x times K = 180/pi, then pi/180, as hi + lo, two constants of 16
   digits: the rounding of x * lo is negligible, and fma rounds x * K.
   It takes two thirds of the time of bid64dq_mul, Intel's product of a
   decimal64 and a decimal128. hi is below K, so that lo is positive
   and an infinite x gives itself, not inf - inf. */
static inline da da_degrees_of_radians(da x)
{
  return da_fma(x, 57.29577951308232DD, x * 8.767981548141052E-16DD);
}

static inline da da_radians_of_degrees(da x)
{
  return da_fma(x, 0.01745329251994329DD, x * 5.769236907684886E-18DD);
}

static inline int64_t int64_of_da(da x, int e, int mode)
{
  (void)e, (void)mode;
  return bid64_to_int64_rnint(bits(x));
}

/* x with the quantum 10^e, as IEEE 754's quantize */
static inline da da_quantize(da x, int e, int mode)
{
  (void)mode;
  BID_UINT64 q = bid64_scalbn(bits(1), e);
  return dec(bid64_quantize(bits(x), q));
}

/* strtod finds the end of the number, as strtoda does: Intel's
   conversion reports none. */
static inline da strtoda(const char *s, char **end)
{
  strtod(s, end);
  return dec(bid64_from_string((char *)s));
}

/* Intel's text, such as +3141592653589794E-15 or -Inf, written as
   da_to_string writes, in the style of %g with 17 digits. */
static inline int da_to_string(char buf[DA_STRING_SIZE], da x)
{
  char s[DA_STRING_SIZE + 8], *b = buf;
  bid64_to_string(s, bits(x));
  if (s[0] == '-') {
    *b = '-';
    b++;
  }
  char c = s[1];
  if (c < '0' || c > '9') {
    strcpy(b, c == 'I' ? "inf" : "NaN");
    return (int)strlen(buf);
  }
  char *digits = s + 1, *e = strchr(digits, 'E');
  int nd = (int)(e - digits), exp = atoi(e + 1);
  while (nd > 1 && digits[nd - 1] == '0') {
    nd--;
    exp++;
  }
  if (nd == 1 && digits[0] == '0')
    exp = 0;
  int sci = nd - 1 + exp;
  if (sci < -4 || sci >= 17) {
    *b = digits[0];
    b++;
    if (nd > 1) {
      *b = '.';
      memcpy(b + 1, digits + 1, nd - 1);
      b += nd;
    }
    sprintf(b, "E%c%02d", sci < 0 ? '-' : '+', abs(sci));
  } else if (exp >= 0) {
    memcpy(b, digits, nd);
    memset(b + nd, '0', exp);
    b[nd + exp] = 0;
  } else if (sci >= 0) {
    memcpy(b, digits, sci + 1);
    b[sci + 1] = '.';
    memcpy(b + sci + 2, digits + sci + 1, nd - sci - 1);
    b[nd + 1] = 0;
  } else {
    memcpy(b, "0.", 2);
    memset(b + 2, '0', -sci - 1);
    memcpy(b + 1 - sci, digits, nd);
    b[1 - sci + nd] = 0;
  }
  return (int)strlen(buf);
}
