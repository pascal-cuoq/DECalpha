#include <limits.h>
#include <math.h>
#include <string.h>
#include "da_internal.h"

/* The inexact flag, which the INEXACT of da_internal.h raises: */
_Thread_local int da_inexact;

#ifndef X86_64_ASM
/* 10^n for n up to 19, the largest that fits in 64 bits, which
   x86-64.S defines otherwise, preceded by its own constants: */
const uint64_t da_powers[20]= {
  1,    10,   1e2,  1e3,  1e4,  1e5,  1e6,
  1e7,  1e8,  1e9,  1e10, 1e11, 1e12, 1e13,
  1e14, 1e15, 1e16, 1e17, 1e18, 1e19,
};

/* The decade of m: the j such that m × 10^-j is in a decade. Each bit
   width holds one start of a decade at most, 2 being less than 10, so
   the decade of the smallest m of that width, 2^(w-1), is the answer or
   one below it. That decade is floor((w-1) × log10(2) - log10(DECADE_LO)),
   that is floor((1233 × w - 65140.4) / 4096) within 2^-12, and 65141
   gives it exactly for every width up to 119. m reaches the start of
   the decade above, DECADE_LO × 10^(j+1), when m × 10^-(j+1) >=
   DECADE_LO for j below 0, and when m >= 10 × DECADE_LO × 10^j above,
   10^20 not fitting in 64 bits.
   Its steps depend on one another, costing more than a loop that
   scales by 10 once or twice: the operations whose operands span a few
   decades keep their loops. */
/*@
  requires 0 < m < DECADE_LO * 100000000000000000000;
  ensures -16 <= \result <= 19;
*/
static inline int decade(ulll m) {
  uint64_t hi = m >> 64;
  int w = hi ? 64 + bit_width(hi) : bit_width((uint64_t)m);
  /* the shift below is one of the little portability trade-offs:
     `>>` on a negative first operand is implementation-defined.
     I don't know of any compiler that doesn't generate an arithmetic
     shift. Much less for the 64-bit platforms that this library is for. */
  int j = (1233 * w - 65141) >> 12;
  int up = j >= 0 ? m >= (ulll)(10 * DECADE_LO) * da_powers[j]
                  : (uint64_t)m * da_powers[~j] >= DECADE_LO;
  return j + up;
}

static char *copy(char *restrict p, const char *restrict s, int n) {
  memcpy(p, s, (size_t)n);
  return p + n;
}

static char *fill(char *p, char c, int n) {
  memset(p, c, (size_t)n);
  return p + n;
}

/* Writes the exact value of d to buf in the style of C's %g with 17
   significant digits: without trailing zeros, in positional notation when
   the leading digit has a decimal exponent between -4 and 16, and as
   d.dddE+dd otherwise. The longest output, a sign, 17 digits, a point and
   a three-digit exponent with its sign, has DA_STRING_SIZE - 1 characters.
   Returns the length. */
int da_to_string(char buf[DA_STRING_SIZE], da d) {
  char *p = buf;
  uint64_t a = d.r & ~SIGN_MASK;
  if (a != d.r) {
    *p = '-';
    p++;
  }
  int64_t o = (int64_t)a - (int64_t)DECADE_LO;
  uint64_t sd;
  int k; // the value is sd × 10^k
  if (o < 0) { // subnormal or zero
    sd = a;
    k = EXP_MIN;
  }
  else {
    int e = o >> EXP_SHIFT;
    sd = DECADE_LO + (o & SD_MASK);
    if (e == EXP_INFNAN) {
      p = copy(p, sd == DECADE_LO ? "inf" : "NaN", 3);
      *p = 0;
      return (int)(p - buf);
    }
    k = EXP_MIN + e;
  }
  if (sd == 0) {
    p[0] = '0';
    p[1] = 0;
    return (int)(p + 1 - buf);
  }
  while (sd % 10 == 0) {
    sd /= 10;
    k++;
  }
  char digits[17], *q = digits + 17;
  for (uint64_t m = sd; m; m /= 10) {
    q--;
    *q = '0' + m % 10;
  }
  int len = (int)(digits + 17 - q);
  int x = len - 1 + k; // the decimal exponent of the leading digit
  if (k >= 0 && x < 17) { // an integer
    p = copy(p, q, len);
    p = fill(p, '0', k);
  }
  else if (k < 0 && x >= 0) { // a fraction with an integer part
    p = copy(p, q, x + 1);
    *p = '.';
    p = copy(p + 1, q + x + 1, len - x - 1);
  }
  else if (k < 0 && x >= -4) { // a fraction below 1
    p = copy(p, "0.", 2);
    p = fill(p, '0', -x - 1);
    p = copy(p, q, len);
  }
  else {
    *p = *q;
    p++;
    if (len > 1) {
      *p = '.';
      p = copy(p + 1, q + 1, len - 1);
    }
    p[0] = 'E';
    p[1] = x < 0 ? '-' : '+';
    p += 2;
    int ax = x < 0 ? -x : x;
    if (ax >= 100) {
      *p = '0' + ax / 100;
      p++;
    }
    p[0] = '0' + ax / 10 % 10;
    p[1] = '0' + ax % 10;
    p += 2;
  }
  *p = 0;
  return (int)(p - buf);
}

typedef struct { uint64_t sd; int exp; } da_parts;

/* Split a positive da into significand and biased exponent, so that its
   value is sd × 10^(exp-142) when finite. Subnormals and zero have exp 0,
   like the first normal decade, whose scale they share. An infinity or a
   NaN has exp EXP_INFNAN, and sd is DECADE_LO plus the payload, 0 for an
   infinity. */
/*@ requires 0 <= r <= INT64_MAX; */
static da_parts da_split(uint64_t r) {
  int64_t o = (int64_t)r - (int64_t)DECADE_LO;
  if (o < 0) return (da_parts){r, 0}; // subnormal or zero
  return (da_parts){DECADE_LO + (o & SD_MASK), o >> EXP_SHIFT};
}

/* The da sd × 10^(exp-142), or infinity when exp is too large, with the
   sign given, 0 or SIGN_MASK, as all the rounding functions below take
   it: their callers jump to them rather than call them. x86-64.S
   replaces it, da_round and da_round_any_exp on x86-64. */
/*@
  requires 0 <= exp;
  requires DECADE_LO <= sd <= DECADE_HI || exp == 0 && sd < DECADE_LO;
*/
static da da_wrap(uint64_t sd, int exp, uint64_t sign) {
  if (exp >= EXP_INFNAN) {
    INEXACT(1); // overflow
    return (da){sign | DA_R_INFINITY};
  }
  return (da){sign | WRAP(sd, exp).r};
}

/* Round (m / p) × 10^(exp-142) to the nearest da, ties to even. */
/*@
  requires 0 <= exp;
  requires DECADE_LO <= m / p < 10 * DECADE_LO
        || exp == 0 && m / p < DECADE_LO;
*/
static da da_round(ulll m, uint64_t p, int exp, uint64_t sign) {
  uint64_t sd;
  ulll rem;
#ifdef X86_64_DIVQ
  uint64_t r;
  X86_64_DIVQ(sd, r, m >> 64, m, p);
  rem = r;
#else
  sd = m / p;
  rem = m - (ulll)sd * p;
#endif
  INEXACT(rem != 0);
  if (sd >= DECADE_HI) {
    // the only candidates are DECADE_HI and the DECADE_LO of the next
    // decade, 8 units apart. On the exact midpoint, DECADE_HI is the even
    // one.
    INEXACT(sd != DECADE_HI);
    if (m > (ulll)(DECADE_HI + 4) * p) {
      exp++;
      sd = DECADE_LO;
    }
    else
      sd = DECADE_HI;
  }
  else
    sd += 2 * rem + (sd & 1) > p; // ties to even, without a branch
  return da_wrap(sd, exp, sign);
}

/* Same as da_round, but m / p may be below DECADE_LO, m being then
   multiplied by 10 until it is not, and exp may be negative, denoting a
   subnormal or zero result. */
/*@ requires 0 < m; requires m / p < 10 * DECADE_LO; */
static da da_round_any_exp(ulll m, uint64_t p, int exp,
                           uint64_t sign) {
  for (ulll t = (ulll)DECADE_LO * p; m < t; m *= 10) exp--;
  if (exp < 0) {
    if (exp < -16) {
      INEXACT(1); // underflow to zero
      return (da){sign};
    }
    // The divisor is p × 10^-exp, which may exceed 64 bits: m is
    // divided by p first, into a quotient below 10 × DECADE_LO, then
    // by 10^-exp, the remainder of the first division, if any, adding
    // a tenth to the dividend of the second. That tenth keeps the
    // remainder on the same side of the midpoint, which is a whole
    // number of units of the first quotient, 10^-exp being even.
    uint64_t q, r;
#ifdef X86_64_DIVQ
    X86_64_DIVQ(q, r, m >> 64, m, p);
#else
    q = m / p;
    r = m - (ulll)q * p;
#endif
    m = (ulll)q * 10 + (r != 0);
    p = da_powers[1 - exp];
    exp = 0;
  }
  return da_round(m, p, exp, sign);
}

/* Round m × 10^(exp-142) to the nearest da for any m and any exp, the
   result being infinite or zero when out of range. fma passes exp down
   to -34, and strtoda, clamping its decimal exponent, down to -159: m
   has at most 20 digits, so any exp below -35 underflows to zero.
   da_mul_int64 passes the exponent it is given, from -30000 to
   30254: the decade of its m is 19 at most and -16 at least, so any exp
   below -35 underflows as well, and any above 270 overflows.
   da_of_uint64_and_exp and da_of_int64_and_exp pass e + 142, within the
   same range, with m below 2^64. A zero m, which they all may pass but
   fma, whose zero has its own sign rule, gives the zero of that sign.
   NOINLINE keeps that test here: GCC would otherwise split it off and
   copy it into each caller, which would then call the rest instead of
   jumping to it. x86-64.S replaces it and the two conversions on
   x86-64. */
/*@ requires 0 <= m < DECADE_LO * 100000000000000000000; */
NOINLINE da da_round_wide(ulll m, int exp, uint64_t sign) {
  if (m == 0) return (da){sign};
  // the power of ten that brings m into a decade, or exp up to 0 for a
  // subnormal result
  int j = decade(m);
  if (j < -exp) {
    // m / 10^-exp is below 0.41, rounding to zero
    if (j < -exp - 16) {
      INEXACT(1); // underflow to zero
      return (da){sign};
    }
    j = -exp;
  }
  // with no digit to drop, the result is exact, unless m is in the holes
  // at the top of a decade. m × 10^-j, a multiple of 10 for a negative j,
  // or below DECADE_LO when j was raised, never is: j is then 0.
  if (j <= 0) {
    uint64_t sd = (uint64_t)m * da_powers[-j];
    if (sd <= DECADE_HI) return da_wrap(sd, exp + j, sign);
  }
  // 10^j exceeds 64 bits only for a subnormal result, j being then up
  // to 35: m is divided by 10^17 first, into a quotient that fits in 64
  // bits, m being below 10^17 × 2^64, then by 10^(j-17). As in
  // da_round_any_exp, a nonzero remainder of the first division adds a
  // tenth to the dividend of the second, 10^(j-17) being even.
  if (j > 19) {
    uint64_t q, r;
#ifdef X86_64_DIVQ
    X86_64_DIVQ(q, r, m >> 64, m, da_powers[17]);
#else
    q = m / da_powers[17];
    r = m - (ulll)q * da_powers[17];
#endif
    m = (ulll)q * 10 + (r != 0);
    j -= 16;
    exp += 16;
  }
  return da_round(m, da_powers[j], exp + j, sign);
}

/* Round m × 10^(exp-142) to the nearest da, m being in decade j or the
   one above. */
/*@
  requires 0 <= j <= 17; requires 0 <= exp;
  requires DECADE_LO * 10^j <= m < DECADE_LO * 10^(j+2);
*/
static da da_round_narrow(ulll m, int j, int exp, uint64_t sign) {
  j += m >= (ulll)DECADE_LO * da_powers[j + 1];
  return da_round(m, da_powers[j], exp + j, sign);
}

/*@ requires 0 <= exp < EXP_INFNAN; */
da da_of_uint64_and_biased_exp(uint64_t i, int exp, uint64_t sign) {
  if (i == 0) return (da){sign};
  if (i < DECADE_LO) {
    // The largest power of ten that keeps every integer of the bit
    // width w of i at most DECADE_HI, the holes above it holding no
    // multiple of ten, is floor(log10(10 × DECADE_LO) - w × log10(2)),
    // that is floor((68003 - 1233 × w) / 4096) within 2^-12, and 68003
    // gives it exactly for every width up to 52. It leaves i at most one
    // factor of ten short of the decade, implemented to suggest
    // branchless code to the compiler.
    // Both scalings stop at exp 0, where the result is subnormal.
    int k = (68003 - 1233 * bit_width(i)) >> 12;
    if (k > exp) k = exp;
    uint64_t m = i * da_powers[k];
    int more = m < DECADE_LO & k < exp;
    exp -= k + more;
    i = m * (1 + 9 * more);
  }
  // This expression is the correct one for the normalized case.
  // It works by miracle for the denormalized case (despite
  // i - DECADE_LO underflowing to 0xffff… in this case) because exp is
  // also 0 in this case.
  if (i <= DECADE_HI) return (da){sign | WRAP(i, exp).r};
  // i has up to 20 digits, that is up to 3 more than fit in a decade
  int j = (i >= DECADE_LO * 10) + (i >= DECADE_LO * 100)
        + (i >= DECADE_LO * 1000);
  return da_round(i, da_powers[j], exp + j, sign);
}

da da_of_uint64(uint64_t i) {
  return da_of_uint64_and_biased_exp(i, 142, 0);
}

da da_of_int64(int64_t i) {
  uint64_t sign = i & SIGN_MASK;
  uint64_t magnitude = i < 0 ? -(uint64_t)i : (uint64_t)i;
  return da_of_uint64_and_biased_exp(magnitude, 142, sign);
}

/* m × 10^e with the sign given. An exp of the representation goes to
   da_of_uint64_and_biased_exp, a 64-bit m having at most 3 digits to
   drop; the others, which round to a subnormal or zero, or scale m
   up, to da_round_wide. */
/*@ requires -30000 <= e <= 30000; */
static da da_of_magnitude_and_exp(uint64_t m, int e, uint64_t sign) {
  int exp = e + 142;
  if ((unsigned)exp >= EXP_INFNAN) return da_round_wide(m, exp, sign);
  return da_of_uint64_and_biased_exp(m, exp, sign);
}

/*@ requires -30000 <= e <= 30000; */
da da_of_uint64_and_exp(uint64_t m, int e) {
  return da_of_magnitude_and_exp(m, e, 0);
}

/*@ requires -30000 <= e <= 30000; */
da da_of_int64_and_exp(int64_t m, int e) {
  uint64_t sign = (uint64_t)m & SIGN_MASK;
  uint64_t magnitude = m < 0 ? -(uint64_t)m : (uint64_t)m;
  return da_of_magnitude_and_exp(magnitude, e, sign);
}

/* The significand and the exponent of the representation, which
   da_split gives for infinities and NaNs too, the sign going onto the
   significand without a branch: neg is all ones for a negative x, and
   (sd ^ neg) - neg is then -sd. */
da_int64_and_exp int64_and_exp_of_da(da dx) {
  uint64_t x = dx.r, neg = (uint64_t)((int64_t)x >> 63);
  da_parts xp = da_split(x & ~SIGN_MASK);
  return (da_int64_and_exp){(int64_t)((xp.sd ^ neg) - neg),
                            xp.exp - 142};
}

/* The exponent of the representation plus floor(log10 sd), which the
   bit width w of sd gives within one: 2^(w-1) <= sd < 2^w, so that
   floor(log10 sd) is t = floor(w × log10(2)) or t - 1, as sd reaches 10^t
   or not, and (1233 × w) >> 12 is t for every w up to 64. One path for
   the normals and the subnormals, whose significands span 16 decades. */
int da_ilogb(da dx) {
  uint64_t pos = dx.r & ~SIGN_MASK;
  if (pos - 1 >= DA_R_INFINITY - 1) { // zero, infinite or NaN
    INEXACT(1);
    return pos == 0 ? INT_MIN : pos == DA_R_INFINITY ? INT_MAX : -INT_MAX;
  }
  da_parts xp = da_split(pos);
  int t = 1233 * bit_width(xp.sd) >> 12;
  return xp.exp - 142 + t - (xp.sd < da_powers[t]);
}

/* Does s start with word, ignoring case? word is lowercase. */
static int prefix(const char *s, const char *word) {
  char c;
  for (; c = *word; s++, word++)
    if ((*s | 0x20) != c) return 0;
  return 1;
}

da strtoda(const char *nptr, char **endptr) {
  const char *s = nptr;
  char c;
  for (c = *s; c == ' ' || c >= '\t' && c <= '\r'; c = *s) s++;
  uint64_t sign = 0;
  if (c == '+' || c == '-') {
    sign = c == '-' ? SIGN_MASK : 0;
    s++;
  }
  if (prefix(s, "inf")) {
    s += 3;
    if (prefix(s, "inity")) s += 5;
    if (endptr) *endptr = (char *)s;
    return (da){DA_R_INFINITY | sign};
  }
  if (prefix(s, "nan")) {
    s += 3;
    if (*s == '(') { // nan(n-char-sequence)
      const char *t = s + 1;
      for (c = *t;; t++, c = *t) {
        if (c >= '0' && c <= '9' || c == '_') continue;
        char lower = c | 0x20;
        if (lower < 'a' || lower > 'z') break;
      }
      if (c == ')') s = t + 1;
    }
    if (endptr) *endptr = (char *)s;
    return (da){DA_R_NAN | sign};
  }
  /* The significant digits go into m, 19 at most. A nonzero digit beyond
     these sets sticky, which is later appended as a twentieth digit 1: it
     leaves the quotient by a power of ten unchanged and breaks ties
     upward, which is all that a nonzero remainder below one unit can
     do. */
  uint64_t m = 0;
  int sticky = 0, digits = 0, frac = 0, seen = 0;
  /* the value is m × 10^scale, plus sticky. Each digit moves scale by
     one at most and the exponent stops below 10^18. */
  int64_t scale = 0;
  for (;; s++) {
    c = *s;
    int d = c - '0';
    if (d < 0 || d > 9) {
      if (c == '.' && !frac) { frac = 1; continue; }
      break;
    }
    seen = 1;
    if (m == 0 && d == 0) scale -= frac;
    else if (digits < 19) { m = 10 * m + d; digits++; scale -= frac; }
    else { sticky |= d != 0; scale += !frac; }
  }
  if (!seen) { // nothing to convert: +0, nptr unconsumed
    s = nptr;
    sign = 0;
  }
  else if (c == 'e' || c == 'E') {
    const char *t = s + 1;
    c = *t;
    int eneg = c == '-';
    if (c == '+' || c == '-') {
      t++;
      c = *t;
    }
    if (c >= '0' && c <= '9') {
      int64_t e = 0;
      for (; c >= '0' && c <= '9'; t++, c = *t)
        if (e < 100000000000000000) e = 10 * e + (c - '0');
      scale += eneg ? -e : e;
      s = t;
    }
  }
  if (endptr) *endptr = (char *)s;
  // beyond these bounds, the result is infinite or zero whatever m is
  if (scale > 300) scale = 300;
  if (scale < -300) scale = -300;
  // with sticky, m has 19 digits, and the appended one is dropped
  return da_round_wide((ulll)m * 10 + sticky, (int)scale + 141, sign);
}

/* add two positive normal, subnormal or zero das */
/*@
  requires 0 <= dx.r < DA_R_INFINITY;
  requires 0 <= dy.r < DA_R_INFINITY;
*/
static da da_add_pos_pos(da dx, da dy, uint64_t sign) {
  uint64_t l = dx.r, s = dy.r;
  if (l < s) {
    l = dy.r;
    s = dx.r;
  }
  da_parts lp = da_split(l), sp = da_split(s);
  int d = lp.exp - sp.exp;
  // s is then less than 0.41 units in the last place of l and cannot
  // change it
  if (d > 16) {
    INEXACT(s != 0);
    return (da){sign | l};
  }
  // the exact sum, in units of 10^(sp.exp-142)
  ulll m = (ulll)lp.sd * da_powers[d] + sp.sd;
  // m / 10^d may have overflowed the decade
  return da_round_narrow(m, d, sp.exp, sign);
}

/* subtract two positive normal, subnormal or zero das, dy being at most
   dx */
/*@
  requires 0 <= dy.r <= dx.r < DA_R_INFINITY;
*/
static da da_sub_pos_pos(da dx, da dy, uint64_t sign) {
  da_parts xp = da_split(dx.r), yp = da_split(dy.r);
  int d = xp.exp - yp.exp;
  // y is then less than 0.05 units in the last place of x and cannot
  // change it. (The value below DECADE_LO is 0.8 unit away, so 0.4 would
  // do, but 17 decades below x, y can still weigh 0.4003.)
  if (d > 17) {
    INEXACT(dy.r != 0);
    return (da){sign | dx.r};
  }
  // the exact difference fits in 64 bits, and may need normalizing after
  // cancellation
  if (d <= 1)
    return da_of_uint64_and_biased_exp(xp.sd * da_powers[d] - yp.sd,
                                       yp.exp, sign);
  // no cancellation: the exact difference, in units of 10^(yp.exp-142),
  // is in x's decade or the one below
  ulll m = (ulll)xp.sd * da_powers[d] - yp.sd;
  return da_round_narrow(m, d - 1, yp.exp, sign);
}

/* The external definitions of the inline functions of dec-alpha.h: */
extern inline da da_neg(da x);
extern inline da da_abs(da x);
extern inline da da_copysign(da x, da y);

da da_add(da dx, da dy) {
  uint64_t x = dx.r, y = dy.r;
  uint64_t sx = x & SIGN_MASK, sy = y & SIGN_MASK;
  uint64_t posx = x & ~SIGN_MASK, posy = y & ~SIGN_MASK;
  if (posx < DA_R_INFINITY && posy < DA_R_INFINITY) {
    if (sx == sy)
      return da_add_pos_pos((da){posx}, (da){posy}, sx);
    // opposite signs, addition to be transformed into subtraction. The
    // result takes the sign of the operand of greater magnitude, and is +0
    // when the magnitudes are equal.
    if (posx == posy) return (da){0};
    uint64_t s = sx, greater = posx, lower = posy;
    if (posx < posy) {
      s = sy;
      greater = posy;
      lower = posx;
    }
    return da_sub_pos_pos((da){greater}, (da){lower}, s);
  }
  if (posx > DA_R_INFINITY || posy < DA_R_INFINITY) return dx;
  if (posy > DA_R_INFINITY || posx < DA_R_INFINITY) return dy;
  /* There remains only the cases where both arguments are inf. */
  if (x != y) return (da){DA_R_NAN};
  return dy;
}

/* x + -y, except that a NaN y is returned unchanged, as by the other
   operations */
da da_sub(da x, da y) {
  if ((y.r & ~SIGN_MASK) <= DA_R_INFINITY) y = da_neg(y);
  return da_add(x, y);
}

/* multiply two positive normal, subnormal or zero das */
/*@
  requires 0 <= dx.r < DA_R_INFINITY;
  requires 0 <= dy.r < DA_R_INFINITY;
*/
static da da_mul_pos_pos(da dx, da dy, uint64_t sign) {
  da_parts xp = da_split(dx.r), yp = da_split(dy.r);
  int exp = xp.exp + yp.exp - 125;
  ulll m = (ulll)xp.sd * yp.sd;

  if (m == 0)
    return (da){sign};
  return da_round_any_exp(m, da_powers[17], exp, sign);
}

/* multiply two das */
da da_mul(da dx, da dy) {
  uint64_t x = dx.r, y = dy.r;
  uint64_t sx = x & SIGN_MASK, sy = y & SIGN_MASK;
  uint64_t posx = x & ~SIGN_MASK, posy = y & ~SIGN_MASK;
  uint64_t s = sx ^ sy;
  if (posx < DA_R_INFINITY && posy < DA_R_INFINITY)
    return da_mul_pos_pos((da){posx}, (da){posy}, s);
  if (posx > DA_R_INFINITY) return dx;
  if (posy > DA_R_INFINITY) return dy;
  /* There remains only the cases where one argument is inf and the
     other is not Nan. */
  if (posx == 0 || posy == 0)
     return (da){DA_R_NAN};
  // There remains only inf × finite
  return (da){s | DA_R_INFINITY};
}

/* x × y × 10^e with a single rounding. The product of the significand
   by the magnitude of y is exact in 128 bits and may be in any decade
   from 1 to DECADE_HI × 2^63, which is below DECADE_LO × 10^20: one
   lookup of its decade, then at most one multiplication or one division
   by a power of ten, as in fma. y is a positive zero when it is 0. */
/*@ requires -30000 <= e <= 30000; */
da da_mul_int64(da dx, int64_t y, int e) {
  uint64_t x = dx.r, posx = x & ~SIGN_MASK;
  uint64_t s = (x ^ (uint64_t)y) & SIGN_MASK;
  if (posx >= DA_R_INFINITY) {
    if (posx > DA_R_INFINITY) return dx;
    // inf × 0
    if (y == 0) return (da){DA_R_NAN};
    return (da){s | DA_R_INFINITY};
  }
  da_parts xp = da_split(posx);
  ulll m = (ulll)xp.sd * (y < 0 ? -(uint64_t)y : (uint64_t)y);
  return da_round_wide(m, xp.exp + e, s);
}

/* x times the constant K = c × 2^-(56+t) × 10^e, c being a Q64 fraction
   from ½ to 1 with its top bit set, and t from 0 to 3.

   The significand sd of x is in a decade, after the normalization of
   a subnormal x, and below 2^56, so that sd × 2^8 fits in 64 bits.
   The high half hi of its product by c is sd × K × 10^-e × 2^t, from
   128 × DECADE_LO to 2560 × DECADE_LO, below 2^64, and hi / 2^t has 1
   to 3 digits more than a decade, j, known from two compares and no
   decade lookup: da_round divides hi by p = 2^t × 10^j, and da_wrap
   catches an overflow. The low half is dropped first. Here theory
   calls for "rounding to odd" by setting bit 0 of hi when the low
   half is not zero, which makes the double rounding exact, as the
   midpoints of the second, the odd multiples of p / 2, are even,
   t + j being at least 2. This implementation instead sets bit 0
   without a test, with the same result when c is not a multiple of
   128, 160 or 200, as 98.4% of values are not: the low half is
   zero only when 2^64 divides sd × 2^8 × c, that is for an sd
   multiple of 2^(56-k), k being v2(c), and hi is then exact:
   s × (c >> k), s being sd / 2^(56-k), at most 0.56 × 2^k. Setting its
   bit 0 changes the result only if hi is even and hi × 5^t on a
   rounding boundary, a multiple of 10^J / 2, J being t + j for a
   normal result and more for a subnormal one: then 2^(t+j-1) and 5^j
   divide hi, so that v2(s) is at least max(1, t + j - 1) and
   v5(s) + v5(c) at least j, j being at least 2 when t is 0, as hi is
   then at least 128 × DECADE_LO. A search over the few s and t finds
   no such case for k up to 2, k up to 4 with c not a multiple of 25,
   and k up to 6 with c not a multiple of 5: c not a multiple of 128,
   160 or 200. No product is exact either: an exact hi on a multiple
   of 10^J is excluded the same way, an odd one has 18 digits or more,
   and when the low half is not zero, x × K is an odd integer of 19
   digits or more, sd × c × 5^(56+t) / 2^v2(sd × c), times a power of ten.

   For a c that is such a multiple, the cases that the search finds
   are the only ones to differ: hi, exact and even, is either a
   midpoint, which bit 0 sends away from zero instead of to even, or
   a multiple of 10^J, which still rounds to itself. The inexact flag
   is thus raised for every c and every sd, wrongly in that last case
   only. dec-alpha.h tells when such a c is worth keeping.

   K being positive, zero, the infinities and NaN are returned as they
   are, by a single test. A result that may be subnormal, its exponent
   being negative, goes to da_round_wide as hi × 5^t, that is
   hi / 2^t × 10^t, odd, in a decade 2 or more: its divisor 10^j has
   even midpoints as well. */
/*@
  requires -30000 <= e <= 30000;
  requires 0 <= t <= 3;
  requires 0x8000000000000000 <= c;
  behavior nearest:
    assumes c % 128 != 0 && c % 160 != 0 && c % 200 != 0;
  behavior ties_away:
    assumes c % 128 == 0 || c % 160 == 0 || c % 200 == 0;
  complete behaviors;
  disjoint behaviors;
*/
da da_mul_q64(da dx, int e, int t, uint64_t c) {
  uint64_t x = dx.r, posx = x & ~SIGN_MASK, sign = x & SIGN_MASK;
  if (posx - 1 >= DA_R_INFINITY - 1) return dx;
  da_parts xp = da_split(posx);
  uint64_t sd = xp.sd;
  int exp = xp.exp + e;
  for (; sd < DECADE_LO; exp--) sd *= 10; // a subnormal x
  uint64_t hi = (uint64_t)((ulll)(sd << 8) * c >> 64) | 1;
  if (exp < 0)
    return da_round_wide((ulll)hi * (da_powers[t] >> t), exp - t, sign);
  uint64_t h = hi >> t;
  int j = 1 + (h >= DECADE_LO * 100) + (h >= DECADE_LO * 1000);
  return da_round(hi, da_powers[j] << t, exp + j, sign);
}

/* 2x. 2 sd fits in the decade of sd or reaches the one above, in
   which 2 sd / 10 = sd / 5 is never a tie: rounded to nearest, it is
   floor((sd + 2) / 5), one multiplication by the inverse of 5. The
   decade above starts at DECADE_HI + 8, past a gap whose midpoint,
   DECADE_HI + 4, 2 sd reaches, for which that quotient would be
   DECADE_LO, rounding up instead of to the even DECADE_HI: 2 sd up to
   there stays at exp, at most DECADE_HI. A subnormal or zero x stays
   at exp 0, 2 sd being below 2 DECADE_LO. */
da da_twice(da dx) {
  uint64_t x = dx.r, posx = x & ~SIGN_MASK, sign = x & SIGN_MASK;
  if (posx >= DA_R_INFINITY) return dx;
  da_parts xp = da_split(posx);
  if (xp.sd > (DECADE_HI + 4) / 2) {
    INEXACT(xp.sd % 5 != 0);
    return da_wrap((xp.sd + 2) / 5, xp.exp + 1, sign);
  }
  uint64_t p = 2 * xp.sd;
  INEXACT(p > DECADE_HI);
  return da_wrap(p < DECADE_HI ? p : DECADE_HI, xp.exp, sign);
}

/* divide two positive normal or subnormal das, neither of which is zero */
/*@
  requires 0 < dx.r < DA_R_INFINITY;
  requires 0 < dy.r < DA_R_INFINITY;
*/
static da da_div_pos_pos(da dx, da dy, uint64_t sign) {
  da_parts xp = da_split(dx.r), yp = da_split(dy.r);
  // a subnormal divisor is normalized (its biased exponent going negative)
  // so that the quotient of the significands is less than 10
  while (yp.sd < DECADE_LO) {
    yp.sd *= UINT64_C(10);
    yp.exp--;
  }
  // the exact quotient is (m / yp.sd) × 10^(exp-142), m being
  // xp.sd × 1e15. m / yp.sd is below 1e16 < 10 × DECADE_LO, and
  // da_round_any_exp scales it up to DECADE_LO: at most twice when x is
  // normal, as its significand then exceeds yp.sd / 10
  int exp = xp.exp - yp.exp + 127;
  return da_round_any_exp((ulll)xp.sd * (ulll)1e15, yp.sd, exp, sign);
}

/* divide two das */
da da_div(da dx, da dy) {
  uint64_t x = dx.r, y = dy.r;
  uint64_t sx = x & SIGN_MASK, sy = y & SIGN_MASK;
  uint64_t posx = x & ~SIGN_MASK, posy = y & ~SIGN_MASK;
  uint64_t s = sx ^ sy;
  if (0 < posx && posx < DA_R_INFINITY && 0 < posy && posy < DA_R_INFINITY)
    return da_div_pos_pos((da){posx}, (da){posy}, s);
  if (posx > DA_R_INFINITY) return dx;
  if (posy > DA_R_INFINITY) return dy;
  /* There remains only the cases where an argument is zero or inf. The
     result is then inf, zero or NaN according to the comparison of the
     magnitudes: inf/finite, finite/inf, nonzero/0, 0/nonzero, and
     inf/inf and 0/0. */
  if (posx == posy) return (da){DA_R_NAN};
  return (da){s | (posx > posy ? DA_R_INFINITY : 0)};
}

/* x - n × y for the integer n nearest x / y, ties to even. The result is
   at most |y| / 2 and a multiple of the unit of the finer of x and y,
   which makes it exact: in that unit, p being y and r the remainder of
   x by it, the result is r, or p - r when 2 × r exceeds p, at most r
   either way, and r is at most DECADE_HI.

   x is below y when its exponent is the lower one, and below y / 2
   when two decades lower. One decade lower, p is ten times the
   significand of y, and n is 0 or 1. Otherwise r is the significand of
   x × 10^k mod p, k being the difference of the exponents,
   reduced j decades at a time, each step a division by p whose
   quotient q fits in 64 bits: with r below p, j is up to 19, 10^19
   being below 2^64; at the first step, the significand of x is below
   10 × p when y is normal, and j up to 18, and otherwise j is 0. The
   parity of n is that of the last q, the earlier ones having been
   multiplied by a positive power of ten. */
da da_remainder(da dx, da dy) {
  uint64_t x = dx.r, y = dy.r, sx = x & SIGN_MASK;
  uint64_t posx = x & ~SIGN_MASK, posy = y & ~SIGN_MASK;
  if (posx - 1 >= DA_R_INFINITY - 1 || posy - 1 >= DA_R_INFINITY - 1) {
    // a zero, infinite or NaN operand
    if (posx > DA_R_INFINITY) return dx;
    if (posy > DA_R_INFINITY) return dy;
    if (posx == DA_R_INFINITY || posy == 0) return (da){DA_R_NAN};
    return dx; // x zero, or y infinite
  }
  da_parts xp = da_split(posx), yp = da_split(posy);
  int k = xp.exp - yp.exp, e = yp.exp;
  uint64_t r = xp.sd, p = yp.sd, q = 0;
  if (k < 0) {
    if (k < -1) return dx;
    p *= 10;
    e = xp.exp;
  }
  else {
    int most = p < DECADE_LO ? 0 : 18;
    do {
      int j = k < most ? k : most;
      ulll m = (ulll)r * da_powers[j];
#ifdef X86_64_DIVQ
      X86_64_DIVQ(q, r, m >> 64, m, p);
#else
      q = m / p;
      r = m - (ulll)q * p;
#endif
      k -= j;
      most = 19;
    } while (k > 0);
  }
  int up = 2 * r + (q & 1) > p; // ties to even, without a branch
  uint64_t s = sx ^ (uint64_t)up << 63;
  return da_of_uint64_and_biased_exp(up ? p - r : r, e, s);
}

/* square root of a positive normal or subnormal da, not zero */
/*@ requires 0 < dx.r < DA_R_INFINITY; */
static da da_sqrt_pos(da dx) {
  da_parts xp = da_split(dx.r);
  // sqrt(sd × 10^(exp-142)) is sqrt(sd × 10^j) × 10^((exp-j)/2 - 71) for
  // j of the parity of exp. j is chosen so that the root has 16 or 17
  // digits, M = sd × 10^j being from DECADE_LO^2 to 100 DECADE_LO^2: 16
  // for an even exp, and 15 for an odd one unless that leaves M below
  // DECADE_LO^2, where it is 17.
  const uint64_t t15 = ((ulll)DECADE_LO * DECADE_LO + E15 - 1) / E15;
  const uint64_t t16 = ((ulll)DECADE_LO * DECADE_LO + E16 - 1) / E16;
  uint64_t sd = xp.sd;
  int e = xp.exp;
  // only for a subnormal x, at exp 0, where sd × 10^16 is below
  // DECADE_LO^2 for sd below t16: sd × 10^(e-142) is kept
  while (sd < t16) {
    sd *= 100;
    e -= 2;
  }
  int j = e & 1 ? sd < t15 ? 17 : 15 : 16;
  ulll M = (ulll)sd * da_powers[j];
  int exp = (e - j) / 2 + 71;
  // sd, below 2^63, and 10^j, exact, are converted to doubles, whose
  // product, rounded twice, has a binary root within 2^-52 of sqrt(M),
  // below 10 DECADE_LO < 2^56: within 9 units, and r within 10. The
  // conversion does not wait for M. From there, one Newton step lands on
  // floor(sqrt(M)), or one above it when M is within a thousand of the
  // next perfect square
  uint64_t r = (int64_t)sqrt((double)(int64_t)sd
                             * (double)(int64_t)da_powers[j]);
  uint64_t q;
#ifdef X86_64_DIVQ
  uint64_t rem; // M / r, close to sqrt(M), is below 2^57
  X86_64_DIVQ(q, rem, M >> 64, M, r);
#else
  q = M / r;
#endif
  r = (r + q) / 2;
  // the nearest integer n to sqrt(M) is such that
  // n × (n-1) < M <= n × (n+1). It is never a tie, as that would require
  // M = n^2 + n + 1/4. r is never above n: it exceeds floor(sqrt(M)) only
  // when sqrt(M) is within 2e-14 of the integer above, which is then the
  // nearest one.
  ulll sq = (ulll)r * r;
  int up = M > sq + r;
  r += up;
  // the root is exact when M is the square of the final r: sq, or
  // sq + 2 × r - 1 after the increment. Such an r is never above
  // DECADE_HI: M is a multiple of 10^15, so r would be one of 10^8, and no
  // multiple of 10^8 lies in DECADE_HI + 1 .. DECADE_HI + 8.
  INEXACT(M != sq + up * (2 * r - 1));
  // above DECADE_HI, the candidates are DECADE_HI and the DECADE_LO of the
  // next decade, whose representation is the next one, and the midpoint is
  // DECADE_HI + 4. sqrt(M) is above it only if r was above DECADE_HI.
  if (r > DECADE_HI) r = DECADE_HI;
  return (da){WRAP(r, exp).r
              + (M > (ulll)(DECADE_HI + 4) * (DECADE_HI + 4))};
}

/* square root of a da */
da da_sqrt(da dx) {
  uint64_t x = dx.r;
  if (0 < x && x < DA_R_INFINITY) return da_sqrt_pos(dx);
  uint64_t posx = x & ~SIGN_MASK;
  /* +0, +inf, -0 and NaN are returned unchanged. There remains the
     negative numbers, including -inf. */
  if (x <= DA_R_INFINITY || posx == 0 || posx > DA_R_INFINITY) return dx;
  return (da){DA_R_NAN};
}

/* The modes are bit sets: bit 2 marks the directed ones, in which bit 0
   rounds positive values away from zero and bit 1 negative ones, and in
   the modes to nearest, bit 0 breaks ties away from zero.

   Whether a directed mode rounds a value of sign s away from zero: */
static inline int away_from_zero(uint64_t s, int mode) {
  return mode >> 2 & mode >> (s >> 63) & 1;
}

/* Whether n + rem / p, the magnitude of a value of sign s, rounds up to
   n + 1 in the mode given, rem being below p and below 2^62. */
static inline int rounds_up(uint64_t n, uint64_t rem, uint64_t p,
                            uint64_t s, int mode) {
  return mode & 4 ? rem != 0 & away_from_zero(s, mode)
                  : 2 * rem + (mode | n & 1) > p;
}

da da_quantize(da dx, int e, int mode) {
  uint64_t x = dx.r, s = x & SIGN_MASK, pos = x & ~SIGN_MASK;
  // zeros, infinities and NaN are unchanged
  if (pos - 1 >= DA_R_INFINITY - 1) return dx;
  da_parts xp = da_split(pos);
  // the number of low digits of the significand that 10^e does not resolve
  int d = e + 142 - xp.exp;
  if (d <= 0) return dx; // x is a multiple of 10^e already
  if (d > 16) {
    // the significand, below 5e16, is below 10^e / 2: the result is zero,
    // or 10^e away from zero. 10^16 is a significand, and the biased
    // exponent that goes with it, e + 126, is at least 1.
    INEXACT(1);
    if (!away_from_zero(s, mode)) return (da){s};
    return da_wrap(UINT64_C(10000000000000000), d + xp.exp - 16, s);
  }
  uint64_t p = da_powers[d], n = xp.sd / p, rem = xp.sd - n * p;
  INEXACT(rem != 0);
  uint64_t m = xp.sd - rem + (rounds_up(n, rem, p, s, mode) ? p : 0);
  if (m == 0) return (da){s};
  /* m, a multiple of 10 at the scale of x, is exact with one step at
     most. Above DECADE_HI it is 10 × DECADE_LO or more, the holes holding
     no multiple of 10, and its tenth is in the next decade. Below
     DECADE_LO, x being normal, it is above DECADE_LO / 10, and ten times
     it is in the decade below. Overflow only follows from rounding away
     from zero, where infinity is the result in every mode. */
  int exp = xp.exp;
  if (m > DECADE_HI) {
    m /= 10;
    exp++;
  }
  else if (m < DECADE_LO && exp > 0) {
    m *= 10;
    exp--;
  }
  return da_wrap(m, exp, s);
}

/* The quotient of x by 10^e, rounded as in da_quantize: one division by
   a power of ten when the significand has digits below 10^e, and
   otherwise one multiplication, which may overflow. -2^63 is never
   reached exactly, having 19 significant digits, so saturating to it
   is inexact as well. */
int64_t int64_of_da(da dx, int e, int mode) {
  uint64_t x = dx.r, s = x & SIGN_MASK, pos = x & ~SIGN_MASK;
  if (pos - 1 < DA_R_INFINITY - 1) { // nonzero and finite
    da_parts xp = da_split(pos);
    // the number of low digits of the significand that 10^e does not
    // resolve, as in da_quantize
    int d = e + 142 - xp.exp;
    if (d > 0) {
      // 10^19 is more than twice any significand, which rounds the same
      // against any larger power
      if (d > 19) d = 19;
      uint64_t p = da_powers[d], n = xp.sd / p, rem = xp.sd - n * p;
      INEXACT(rem != 0);
      n += rounds_up(n, rem, p, s, mode);
      return s ? -(int64_t)n : (int64_t)n;
    }
    // a nonzero significand times 10^20 or more exceeds 2^63
    if (d >= -19) {
      ulll m = (ulll)xp.sd * da_powers[-d];
      if (m <= INT64_MAX) return s ? -(int64_t)m : (int64_t)m;
    }
  }
  else if (pos != DA_R_INFINITY) { // zero or NaN
    INEXACT(pos != 0);
    return pos ? -INT64_MAX : 0;
  }
  INEXACT(1);
  return s ? INT64_MIN : INT64_MAX;
}

da da_fma(da dx, da dy, da dz) {
  uint64_t x = dx.r, y = dy.r, z = dz.r;
  uint64_t posx = x & ~SIGN_MASK, posy = y & ~SIGN_MASK,
    posz = z & ~SIGN_MASK;
  // with an infinite or NaN x or y, neither operation rounds, and with
  // an infinite or NaN z alone, the result is z whatever the product
  if (posx >= DA_R_INFINITY || posy >= DA_R_INFINITY)
    return da_add(da_mul(dx, dy), dz);
  if (posz >= DA_R_INFINITY) return dz;
  da_parts xp = da_split(posx), yp = da_split(posy), zp = da_split(posz);
  /* The product a × 10^ea, exact in 128 bits, and the addend b × 10^eb.
     A zero term takes the unit of the other. The one with the coarser
     unit becomes a: it is scaled to the unit of the other, but not beyond
     decade 17, after which either the units are equal and the sum is
     exact, or a is so large that the part of b below its unit can only
     decide ties, and is folded into a tenth of a unit. a is then above
     DECADE_LO × 10^17, and b / 10 below DECADE_HI^2 / 10, about 0.4 of
     it. */
  ulll a = (ulll)xp.sd * yp.sd, b = zp.sd;
  int ea = xp.exp + yp.exp - 284, eb = zp.exp - 142;
  uint64_t sa = (x ^ y) & SIGN_MASK, sb = z & SIGN_MASK;
  if (a == 0) ea = eb;
  if (b == 0) eb = ea;
  if (ea < eb) {
    ulll t = a; a = b; b = t;
    int u = ea; ea = eb; eb = u;
    uint64_t v = sa; sa = sb; sb = v;
  }
  if (ea > eb) {
    int d = ea - eb, k = 17 - decade(a);
    if (k > d) k = d;
    // k exceeds 19 only for a subnormal addend: a product with a normal
    // factor is DECADE_LO or more, and one of two subnormals is never
    // the coarser term
    ea -= k;
    if (k > 19) {
      a *= da_powers[17];
      k -= 17;
    }
    a *= da_powers[k];
  }
  ulll m;
  uint64_t s = sa;
  if (ea == eb) {
    if (sa == sb) m = a + b;
    else if (a >= b) m = a - b;
    else { m = b - a; s = sb; }
  }
  else {
    /* q is 10^(ea-eb), but 10^17 at most, which keeps it in 64 bits.
       Beyond, a is the addend scaled by 10^17 or more, since an addend b
       would be below q, and 10 × a is a multiple of 10^18. Any nonzero
       10 × bq + sticky below 4 × 10^17 then rounds the same, 4 units of
       10^17 being the margin from the start of a decade to the middle
       of the holes below it, and b / 10^17 is below
       DECADE_HI^2 / 10^17, 1.6 × 10^16. */
    int d = ea - eb;
    uint64_t q = da_powers[d < 17 ? d : 17];
#ifdef X86_64_DIVQ
    /* bq may exceed 64 bits, b being up to DECADE_HI^2 and q as low as
       10: the high half of b is divided first, as __udivti3 does, and
       its remainder, below q, starts the dividend of the second. The
       first is a divq too, Clang preceding a C division of 64 bits with
       a test of whether both operands fit in 32 bits. */
    uint64_t bh, hr, bl, r;
    X86_64_DIVQ(bh, hr, 0, b >> 64, q);
    X86_64_DIVQ(bl, r, hr, b, q);
    ulll bq = (ulll)bh << 64 | bl, sticky = r != 0;
#else
    ulll bq = b / q, sticky = b != bq * q;
#endif
    m = sa == sb ? 10 * (a + bq) + sticky : 10 * (a - bq) - sticky;
    ea--;
  }
  if (m == 0) return (da){sa & sb}; // -0 only when both terms are -0
  return da_round_wide(m, ea + 142, s);
}

da da_succ(da dx) {
  uint64_t x = dx.r;
  // +0 and positive finite values, the next being one representation up
  if (x < DA_R_INFINITY) return (da){x + 1};
  // -0, followed like +0 by the smallest subnormal
  if (x == SIGN_MASK) return (da){1};
  // -inf and negative finite values, going toward zero one representation
  // down. The smallest negative subnormal is followed by -0.
  if (SIGN_MASK < x && x <= DA_R_MINUS_INFINITY) return (da){x - 1};
  // +inf and NaN are returned unchanged
  return dx;
}

da da_pred(da dx) {
  return da_neg(da_succ(da_neg(dx)));
}

/* The representation transformed so that unsigned comparison follows the
   total order: complemented when negative, which reverses the order of the
   negative values and puts them below the positive ones, whose sign bit is
   set instead. */
static uint64_t total_key(uint64_t r) {
  return r ^ (-(r >> 63) | SIGN_MASK);
}

int da_total_order(da x, da y) {
  uint64_t kx = total_key(x.r), ky = total_key(y.r);
  return (kx > ky) - (kx < ky);
}

int da_compare(da x, da y) {
  uint64_t posx = x.r & ~SIGN_MASK, posy = y.r & ~SIGN_MASK;
  if (posx > DA_R_INFINITY || posy > DA_R_INFINITY) return DA_UNORDERED;
  if ((posx | posy) == 0) return 0;
  return da_total_order(x, y);
}

/* The first NaN operand, if any, as for the arithmetic operations; then
   total_key orders -0 below +0, as IEEE 754's minimum and maximum
   require, and the other values as their numbers. */
da da_min(da x, da y) {
  if ((x.r & ~SIGN_MASK) > DA_R_INFINITY) return x;
  if ((y.r & ~SIGN_MASK) > DA_R_INFINITY) return y;
  return total_key(x.r) < total_key(y.r) ? x : y;
}

da da_max(da x, da y) {
  if ((x.r & ~SIGN_MASK) > DA_R_INFINITY) return x;
  if ((y.r & ~SIGN_MASK) > DA_R_INFINITY) return y;
  return total_key(x.r) > total_key(y.r) ? x : y;
}
#endif
