/* The accumulator of dec-alpha.h: m × 10^E for a 128-bit m, products
   of two da and sums of them, rounded once at the exits.

   ex, the sign, the field f = E + ACC_BIAS and the sticky bit s, or
   an infinity or a NaN, is described in da_internal.h.

   The pair (m, s) stands for the exact value v in units of 10^E: v is
   m when s is 0, and m < v < m + 1 when s is 1. An addition aligns its
   operands by scaling the coarser one up, which is exact, and when
   that would take it beyond 2^127, by dividing the finer one, the
   remainder going into its sticky bit t, which describes the quotient
   as exactly as the bit before did the dividend. A sum or difference
   with one fraction, s or t, has its candidates for m in one unit; with
   two, it has two, and the OR below takes the one of the parity that
   makes the choice unbiased. An inexact operand is never scaled up,
   which would spread its fraction over 10^k units. m has no invariant:
   any 128-bit value, the carry of a sum being divided away. Exact zero
   operands take the unit of the other operand, and cost no division.
   The exits round m | s, the round to odd of v at the unit of m, which
   rounds to nearest correctly when 2 digits or more are dropped then:
   an accumulator made inexact by an addition has 36.9 digits or more,
   and is rounded to 17; da_acc_half and da_acc_times5 take 0.3 digit
   from an inexact one at each call. */
#include "da_internal.h"

/* the field at which E overflows to an infinity */
#define EXPONENT_EX_CAP (1 << 30)

static inline int special(uint64_t ex) {
  return (ex << 1) >= (DA_R_INFINITY << 1);
}

static inline ulll load(const da_acc *a) {
  return (ulll)a->m[1] << 64 | a->m[0];
}

/* the number of bits of a nonzero m */
static inline int width(ulll m) {
  uint64_t hi = m >> 64;
  return hi ? 64 + bit_width(hi) : bit_width((uint64_t)m);
}

/* 10^n for n up to 38, the largest below 2^128 */
static inline ulll power(int n) {
  return n > 19 ? (ulll)da_powers[19] * da_powers[n - 19]
                : da_powers[n];
}

/* *r += (b, exb), exb being the ex of a finite value or a special da.
   The operands are read before *r is written. */
static void add(da_acc *r, ulll b, uint64_t exb) {
  uint64_t exa = r->ex;
  if (special(exa) || special(exb)) {
    // a finite ex read as a da is some finite value, which da_add
    // never looks at beside an infinity or a NaN; r comes first, so
    // that its NaN is kept
    r->ex = da_add((da){exa}, (da){exb}).r;
    return;
  }
  ulll a = load(r);
  uint64_t sa = exa & SIGN_MASK, sb = exb & SIGN_MASK;
  uint64_t ta = exa & 1, tb = exb & 1;
  int fa = EXPONENT_EX(exa), fb = EXPONENT_EX(exb);
  if ((a | ta) == 0) fa = fb;
  if ((b | tb) == 0) fb = fa;
  if (fa < fb) { // a becomes the coarser operand
    ulll m = a; a = b; b = m;
    uint64_t u = sa; sa = sb; sb = u;
    u = ta; ta = tb; tb = u;
    int f = fa; fa = fb; fb = f;
  }
  uint64_t t = tb; // the sticky bit of the aligned b
  int d = fa - fb;
  if (d > 0) {
    // a, nonzero or inexact here, is scaled up by 10^k, k = min(d,
    // room), room = floor((127 - w) log10(2)) for its width w, the
    // shift giving it for every width, and clamped at 0 for w = 128:
    // a 10^k stays below 2^127, and is 2^126 / 10 or more when k < d.
    // Not at all when a is inexact.
    int room = ta ? 0 : (127 - width(a)) * 1233 >> 12;
    if (room < 0) room = 0;
    int k = d < room ? d : room;
    a *= power(k);
    fa -= k;
    // b is divided by 10^g, truncated, the remainder going into t
    int g = d - k;
    if (g > 38) { // b, below 2^128 < 10^39, is all fraction
      b = 0;
      t = 1;
    }
    else if (g > 0) {
#ifdef X86_64_DIVQ
      uint64_t hi = b >> 64, q1, r1, q2, r2;
      if (g <= 19) {
        // the high half of b first, as __udivti3 does, its remainder,
        // below the divisor, starting the dividend of the low half; a
        // high half below the divisor, that of any da and of a product
        // finer by 14 digits or more, is its own remainder
        uint64_t p = da_powers[g];
        q1 = 0;
        r1 = hi;
        if (hi >= p) X86_64_DIVQ(q1, r1, 0, hi, p);
        X86_64_DIVQ(q2, r2, r1, b, p);
        b = (ulll)q1 << 64 | q2;
      }
      else {
        // by 10^19 first: the high word holds it once at most, b being
        // below 2 × 10^19 × 2^64, which a compare and a subtraction
        // take out; that bit starts the dividend of the division by
        // 10^(g-19), 10 or more, into a quotient below 2^65 / 10
        uint64_t p = da_powers[19], top = hi >= p;
        X86_64_DIVQ(q1, r1, hi - (-top & p), b, p);
        X86_64_DIVQ(q2, r2, top, q1, da_powers[g - 19]);
        b = q2;
        r2 |= r1;
      }
      t |= r2 != 0;
#else
      // by 10^19 first beyond 19 digits, as above, every divisor
      // fitting in 64 bits
      uint64_t p = da_powers[g < 19 ? g : 19];
      ulll q = b / p;
      t |= b != q * p;
      if (g > 19) {
        b = q;
        p = da_powers[g - 19];
        q = b / p;
        t |= b != q * p;
      }
      b = q;
#endif
    }
  }
  // the shared tail: two fractions meet when ta & t, and the OR picks
  // the candidate of odd m, or of even m when D < 0, -D - 1 being even
  // for an odd D. A difference is kept modulo 2^128, its sign being
  // the borrow of a - b - t; -D - s fits, |D| reaching 2^128 only for
  // a = 0 against b = 2^128 - 1 with t set, and s then taking one off.
  uint64_t both = ta & t, s = ta | t, sign = sa;
  ulll m;
  int carry = 0;
  if (sa == sb) {
    m = a + b;
    carry = m < a;
    m |= both;
  }
  else {
    ulll D = (a - b - t) | both;
    int neg = a < b || a - b < t;
    m = neg ? -D - s : D;
    sign = neg ? sb : sa;
  }
  if ((m | s) == 0) sign = sa & sb; // -0 only when both terms are -0
  if (carry) {
    // the sum is 2^128 + m, divided by 10, truncated, the remainder
    // going into s: the only place where E grows
#ifdef X86_64_DIVQ
    // the carry is the high word of the first dividend, below 10
    uint64_t q1, r1, q2, r2;
    X86_64_DIVQ(q1, r1, 1, m >> 64, 10);
    X86_64_DIVQ(q2, r2, r1, m, 10);
    s |= r2 != 0;
    m = (ulll)q1 << 64 | q2;
#else
    // half the sum, truncated, divided by 5: the remainder by 10 is
    // twice that by 5 plus the bit dropped
    ulll h = m >> 1 | (ulll)1 << 127, q = h / 5;
    s |= (h != q * 5) | ((uint64_t)m & 1);
    m = q;
#endif
    if (++fa == EXPONENT_EX_CAP) {
      INEXACT(1); // overflow
      r->ex = sign | DA_R_INFINITY;
      return;
    }
  }
  r->m[0] = (uint64_t)m;
  r->m[1] = (uint64_t)(m >> 64);
  r->ex = sign | (uint64_t)fa << 1 | s;
}

void da_acc_mul(da_acc *r, da dx, da dy) {
  uint64_t posx = dx.r & ~SIGN_MASK, posy = dy.r & ~SIGN_MASK;
  if (posx >= DA_R_INFINITY || posy >= DA_R_INFINITY) {
    r->ex = da_mul(dx, dy).r;
    return;
  }
  uint64_t mx, my;
  int e = split(posx, &mx) + split(posy, &my);
  ulll m = (ulll)mx * my;
  r->m[0] = (uint64_t)m;
  r->m[1] = (uint64_t)(m >> 64);
  r->ex = (dx.r ^ dy.r) & SIGN_MASK | (uint64_t)(e + ACC_BIAS) << 1;
}

/* As da_acc_mul. The product is exact: the significand of x is
   below 2^55.2 and |y| at most 2^63, so m is below 2^118.2. f = E +
   ACC_BIAS lies in [0, 538]: e_x and e being at least -142, E is at
   least -284, the floor of the accumulator, and the cap 2^30 is far.
   y = 0 behaves like +0, as in da_mul_int64: a zero product has the
   sign of x, flipped by a negative y, and an infinite x times 0 is
   NaN, through da_mul_int64. m is the product of the significands,
   not normalized, at E = e_x + e. */
void da_acc_mul_int64(da_acc *r, da x, int64_t y, int e) {
  uint64_t posx = x.r & ~SIGN_MASK, mx;
  if (posx >= DA_R_INFINITY) {
    r->ex = da_mul_int64(x, y, e).r;
    return;
  }
  uint64_t uy = y < 0 ? -(uint64_t)y : (uint64_t)y;
  int f = split(posx, &mx) + e + ACC_BIAS;
  ulll m = (ulll)mx * uy;
  r->m[0] = (uint64_t)m;
  r->m[1] = (uint64_t)(m >> 64);
  r->ex = (x.r ^ (uint64_t)(y < 0) << 63) & SIGN_MASK
        | (uint64_t)f << 1;
}

void da_acc_add(da_acc *r, const da_acc *a) {
  add(r, load(a), a->ex);
}

/* the ex of x, exact, its m in *m: x itself and 0 for an infinity or
   a NaN, which keeps its payload, and the sign for any x, -0
   included */
static inline uint64_t ex_of_da(da x, uint64_t *m) {
  uint64_t pos = x.r & ~SIGN_MASK, ex = x.r;
  *m = 0;
  if (pos < DA_R_INFINITY) {
    int e = split(pos, m);
    ex = x.r & SIGN_MASK | (uint64_t)(e + ACC_BIAS) << 1;
  }
  return ex;
}

void da_acc_set_da(da_acc *r, da x) {
  uint64_t m, ex = ex_of_da(x, &m);
  r->m[0] = m;
  r->m[1] = 0;
  r->ex = ex;
}

void da_acc_add_da(da_acc *r, da x) {
  uint64_t m, ex = ex_of_da(x, &m);
  add(r, m, ex);
}

#ifndef X86_64_ASM // x86-64.S
/* *r × 5 × 10^d: d is 0 for da_acc_times5 and -1 for da_acc_half, 5
   tenths, so that f below is the field of 5 m. Two results, exact
   whenever a 128-bit m holds the value:
   - 5 m at f, for an odd, exact m when 5 m fits and f is a field,
     which only that of da_acc_half at the lowest E is not;
   - m / 2 at f + 1, truncated, the bit dropped going into s, for the
     rest: an even m, which keeps its unit in da_acc_half and has
     every later sum aligned as before, an inexact m, and an odd, exact
     one whose value no m holds, 5 m being odd.
   An inexact m is never multiplied, which would spread its fraction
   over 5 units: (m / 2, s | bit) stands for half of v as exactly as
   (m, s) did for v, between two integers, at the price of one bit of
   m. Only f + 1 can overflow, in da_acc_times5, to an infinity, an
   exact zero staying as it is. An infinity or a NaN is unchanged. */
static inline void times5(da_acc *r, int d) {
  uint64_t ex = r->ex, s = ex & 1;
  if (special(ex)) return;
  ulll m = load(r);
  int f = EXPONENT_EX(ex) + d;
  if (((uint64_t)m & 1) > s && f >= 0 && m <= ~(ulll)0 / 5)
    m *= 5;
  else {
    s |= (uint64_t)m & 1;
    if (++f == EXPONENT_EX_CAP) {
      if (m | s) {
        INEXACT(1); // overflow
        r->ex = ex & SIGN_MASK | DA_R_INFINITY;
      }
      return;
    }
    m >>= 1;
  }
  r->m[0] = (uint64_t)m;
  r->m[1] = (uint64_t)(m >> 64);
  r->ex = ex & SIGN_MASK | (uint64_t)f << 1 | s;
}

void da_acc_half(da_acc *r) {
  times5(r, -1);
}

void da_acc_times5(da_acc *r) {
  times5(r, 0);
}
#endif

da da_of_acc(const da_acc *a) {
  uint64_t ex = a->ex, s = ex & 1;
  if (special(ex)) return (da){ex};
  INEXACT(s);
  return da_round_wide(load(a) | s, EXPONENT_EX(ex) - 142, ex & SIGN_MASK);
}

/* The root of M = m 10^j, j of the parity of E, is that of v within
   the rounding at the exit: M is from 4.25e35 to 2^126, its root
   above 6.5e17 having 2 or 3 digits more than the result. */
da da_acc_sqrt(const da_acc *a) {
  uint64_t ex = a->ex, s = ex & 1, sign = ex & SIGN_MASK;
  if (special(ex)) return da_sqrt((da){ex});
  ulll m = load(a);
  if ((m | s) == 0) return (da){sign}; // ±0
  if (sign) return (da){DA_R_NAN};
  // m = 0 with s set, a value below one unit left by cancellation, is
  // taken as 1, within the bound of the sums that made it
  m += m == 0;
  // jmax = floor((126 - w) log10(2)), -1 for w = 127 and 128, and j
  // the one of jmax and jmax - 1 that has the parity of E, that of f:
  // M = m 10^j is at least 2^(w-1) 2^(126-w) / 100 and below 2^126.
  // An inexact m, 8.5e36 or more unless shrunk by cancellation or
  // halved by da_acc_half or da_acc_times5, has w >= 123 and j from 0
  // to -2: it is never scaled up, and M >= 8.5e35. A negative j
  // divides, truncating, the remainder going into s. An inexact m
  // shrunk or halved is scaled up like an exact one: its root stays
  // within the image of its bracket.
  int f = EXPONENT_EX(ex), jmax = (126 - width(m)) * 1233 >> 12;
  int j = jmax - ((jmax ^ f) & 1);
  if (j < 0) {
    uint64_t p = da_powers[-j];
#ifdef X86_64_DIVQ
    // the high half first, as in add
    uint64_t q1, r1, q2, r2;
    X86_64_DIVQ(q1, r1, 0, m >> 64, p);
    X86_64_DIVQ(q2, r2, r1, m, p);
    s |= r2 != 0;
    m = (ulll)q1 << 64 | q2;
#else
    ulll q = m / p;
    s |= m != q * p;
    m = q;
#endif
  }
  else
    m *= power(j);
  // da_root takes M shifted left by an even 2k into [2^126, 2^128),
  // but at most (2^64 - 1)^2: above, the floor of the root is 2^64 - 1
  // all the same, which the clamp keeps. Its result, nearest to the
  // root or one above the floor, shifted right by k, is the floor r of
  // √M or one above it.
  int k = (64 - bit_width((uint64_t)(m >> 64))) >> 1;
  ulll x = m << 2 * k, top = (ulll)UINT64_MAX * UINT64_MAX;
  uint64_t r = da_root(x < top ? x : top) >> k;
  ulll sq = (ulll)r * r;
  int over = sq > m;
  r -= over;
  if (over) sq -= 2 * (ulll)r + 1;
  // the root is inexact when M is not a square or v not M: with s
  // set, v exceeds M, and r is the floor of its root all the same
  s |= sq != m;
  INEXACT(s);
  return da_round_wide(r | s, (f - j) / 2, 0);
}

/* The squares are exact, and their sum has one fraction at most, from
   the alignment: correctly rounded. */
da da_hypot(da x, da y) {
  da_acc a, b;
  da_acc_mul(&a, x, x);
  da_acc_mul(&b, y, y);
  // the ex of a finite square has no sign and is below 2^31, that of
  // an infinite one is DA_R_INFINITY, and a NaN, with or without the
  // sign, is above: one compare tells either special, with the
  // constant of the next ones. An infinity wins over a NaN, as in IEEE
  // 754's hypot
  if ((a.ex | b.ex) >= DA_R_INFINITY
      && (a.ex == DA_R_INFINITY || b.ex == DA_R_INFINITY))
    return (da){DA_R_INFINITY};
  da_acc_add(&a, &b);
  return da_acc_sqrt(&a);
}

/* The square of the largest exponent e is added last, the other two
   first, in any order: correctly rounded. Their sum S1 has one
   fraction at most, and is below 2 DECADE_HI^2 10^2e = 3.21e33 10^2e;
   inexact, it is 8.5e36 or more at its unit, which is thus 10^(2e-4)
   or finer, while the last square is exact at 10^2e: it is scaled up,
   never divided, and the second addition has one fraction too. The
   exponent of a square is twice that of its root, and the ex of a
   finite square, without sign or sticky bit, is its field shifted:
   comparing them orders the exponents, ties in either order. */
da da_hypot3(da x, da y, da z) {
  da_acc a[3];
  da_acc_mul(&a[0], x, x);
  da_acc_mul(&a[1], y, y);
  da_acc_mul(&a[2], z, z);
  da_acc *p = &a[0], *q = &a[1], *r = &a[2], *t;
  if ((a[0].ex | a[1].ex | a[2].ex) >= DA_R_INFINITY) {
    // an infinity wins over a NaN, as in da_hypot; otherwise the
    // squares are added in the order of the arguments, and the first
    // NaN is kept
    if (a[0].ex == DA_R_INFINITY || a[1].ex == DA_R_INFINITY
        || a[2].ex == DA_R_INFINITY)
      return (da){DA_R_INFINITY};
  }
  else {
    if (q->ex > r->ex) { t = q; q = r; r = t; }
    if (p->ex > r->ex) { t = p; p = r; r = t; }
  }
  da_acc_add(p, q);
  da_acc_add(p, r);
  return da_acc_sqrt(p);
}

/* Existing operations through the accumulator, for comparison: the
   first operand is loaded by da_acc_set_da, which keeps -0 and the
   payload of a NaN, where adding it to {0} would turn -0 into +0. One
   rounding, at the exit, as in the originals. */
#ifdef REPLACE_FOR_SIZE
da da_a_twice(da x) {
  da_acc a;
  da_acc_set_da(&a, x);
  da_acc_add_da(&a, x);
  return da_of_acc(&a);
}

da da_a_fma(da x, da y, da z) {
  da_acc a;
  da_acc_mul(&a, x, y);
  da_acc_add_da(&a, z);
  return da_of_acc(&a);
}

da da_a_sqrt(da x) {
  da_acc a;
  da_acc_set_da(&a, x);
  return da_acc_sqrt(&a);
}
#endif
