#ifndef DEC_ALPHA_H
#define DEC_ALPHA_H

/* DEC α, a 64-bit decimal floating-point format. Its values have 16 or
   17 significant digits, from 10^-142, the smallest subnormal, to about
   4.0032E128, with the signed zeros, the infinities and the NaNs of
   IEEE 754. The operations and the conversions return the value
   nearest to the exact result, ties to even, unless they take a
   rounding mode, and but for da_mul_prepared, whose ties go away
   from zero; the functions of direct_deg.c, direct_rad.c, inv_trig.c
   and log.c are within the bounds given with them.
   An operation with NaN operands returns the first unchanged. Values
   are passed and returned by value, the only state is the inexact
   flag at the end, and only da_asprintf allocates. */

#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
#  include <type_traits>
#endif

/* A DEC α value. The representation r is public: the next value after a
   non-negative x is (da){x.r + 1}. */
typedef struct { uint64_t r; } da;

/* The significands of each decade run from DA_DECADE_LO to
   DA_DECADE_HI: */
#define DA_DECADE_LO UINT64_C(4003199668773775)
#define DA_DECADE_HI UINT64_C(40031996687737742)

/* The representation of m * 10^e, for initialisers in constant
   expressions: static const da my_pi = {DA_R(31415927, -7)};
   m and e have integer types, |m| is at most DA_DECADE_HI and m * 10^e
   is zero or normal, or compilation fails. m is evaluated many times.
   0 gives +0. */
#define DA_R(m, e) \
  (DA_R_CHECK_(m, e) \
   + ((m) < 0 ? UINT64_C(1) << 63 | DA_R_(DA_R_ABS_(m), e) \
              : DA_R_((uint64_t)(m), e)))
#define DA_R_ABS_(m) ((m) < 0 ? -(uint64_t)(m) : (uint64_t)(m))
/* |m| is at most DA_DECADE_HI, compared in the type of m, which may
   be wider than uint64_t: -(m + 1) cannot overflow. */
#define DA_R_SMALL_(m) \
  ((m) < 0 ? -((m) + 1) < DA_DECADE_HI : (m) <= DA_DECADE_HI)
/* m * 10^e is zero or normal when e is from -142 to 128, compared in
   the type of e, and m scaled into its decade gives a normal: */
#define DA_R_NORMAL_(m, e) \
  (!(m) || (e) <= 128 && (e) + 142 >= 0 \
           && DA_R_(DA_R_ABS_(m), e) - DA_DECADE_LO \
              <= DA_R_MAX - DA_DECADE_LO)
/* 0, after static assertions. C++ defines no type in sizeof: the
   assertions are those of a class template, and the integer types
   those of <type_traits>, bool and the characters promoted. In C, %
   rejects floating types and pointers, and accepts every integer
   type without a list, the bit-precise ones of C23 included: the
   assertions compare the values, in their own types. */
#ifdef __cplusplus
template <bool I, bool M, bool N> struct da_r_check_ {
  static_assert(I, "DA_R: m and e must have integer types");
  static_assert(M, "DA_R: |m| must be at most DA_DECADE_HI");
  static_assert(N, "DA_R: m * 10^e must be zero or normal");
};
#define DA_R_CHECK_(m, e) \
  0 * sizeof(da_r_check_<(DA_R_INT_(m) && DA_R_INT_(e)), \
                         (DA_R_SMALL_(m)), \
                         (DA_R_NORMAL_(m, e))>)
#define DA_R_INT_(x) \
  std::is_integral<decltype(+(x))>::value
#else
#define DA_R_CHECK_(m, e) \
  0 * sizeof(struct { \
    _Static_assert(DA_R_INT_(m) && DA_R_INT_(e), \
                   "DA_R: m and e must have integer types"); \
    _Static_assert(DA_R_SMALL_(m), \
                   "DA_R: |m| must be at most DA_DECADE_HI"); \
    _Static_assert(DA_R_NORMAL_(m, e), \
                   "DA_R: m * 10^e must be zero or normal"); \
    char da_r_; })
#define DA_R_INT_(x) ((x) % 1 == 0)
#endif
/* m scaled by the power of ten 10^k that brings it into the decade: */
#define DA_R_(m, e) \
  (DA_R_ARM_(m, e, UINT64_C(1), 0) \
   DA_R_ARM_(m, e, UINT64_C(10), 1) \
   DA_R_ARM_(m, e, UINT64_C(100), 2) \
   DA_R_ARM_(m, e, UINT64_C(1000), 3) \
   DA_R_ARM_(m, e, UINT64_C(10000), 4) \
   DA_R_ARM_(m, e, UINT64_C(100000), 5) \
   DA_R_ARM_(m, e, UINT64_C(1000000), 6) \
   DA_R_ARM_(m, e, UINT64_C(10000000), 7) \
   DA_R_ARM_(m, e, UINT64_C(100000000), 8) \
   DA_R_ARM_(m, e, UINT64_C(1000000000), 9) \
   DA_R_ARM_(m, e, UINT64_C(10000000000), 10) \
   DA_R_ARM_(m, e, UINT64_C(100000000000), 11) \
   DA_R_ARM_(m, e, UINT64_C(1000000000000), 12) \
   DA_R_ARM_(m, e, UINT64_C(10000000000000), 13) \
   DA_R_ARM_(m, e, UINT64_C(100000000000000), 14) \
   DA_R_ARM_(m, e, UINT64_C(1000000000000000), 15) \
   DA_R_ARM_(m, e, UINT64_C(10000000000000000), 16) 0)
/* m * p is in the decade when m is at least DA_DECADE_LO / p rounded
   up, and below DA_DECADE_HI + 1 since the previous arm failed: */
#define DA_R_ARM_(m, e, p, k) \
  (m) >= (DA_DECADE_LO + (p) - 1) / (p) \
  ? ((uint64_t)(e) - (k) + 142 << 55) + (m) * (p) :

/* The DA_R macros below are integers rather than compound literals of
   type da, which in C11 cannot initialise an object of static storage
   duration, and whose address is valid only in the block that
   contains them. */

/* The representation of -0, which DA_R cannot give */
#define DA_R_MINUS_ZERO (UINT64_C(1) << 63)

#define DA_R_TRUE_MIN UINT64_C(1) /* 1E-142 */

/* 4.003199668773775E-127, smallest positive normal: */
#define DA_R_MIN DA_DECADE_LO

/* 4.0031996687737742E128, largest positive normal: */
#define DA_R_MAX (UINT64_C(0x7f00000000000000) + DA_DECADE_HI)

#define DA_R_INFINITY (UINT64_C(0x7f80000000000000) + DA_DECADE_LO)
#define DA_R_MINUS_INFINITY \
  (UINT64_C(0xff80000000000000) + DA_DECADE_LO)
#define DA_R_NAN (DA_R_INFINITY + 1)

#ifdef __cplusplus
extern "C" {
#endif

/* The closest DEC α value to i, +0 for 0. */
da da_of_uint64(uint64_t i);
da da_of_int64(int64_t i);

/* The closest DEC α value to m × 10^e, +0 when m is 0, and otherwise
   zero or infinite with the sign of m when out of range. e must be
   between -2^29 and 2^29. */
/*@ requires -(1 << 29) <= e <= 1 << 29; */
da da_of_uint64_and_exp(uint64_t m, int e);
/*@ requires -(1 << 29) <= e <= 1 << 29; */
da da_of_int64_and_exp(int64_t m, int e);

typedef struct { int64_t m; int e; } da_int64_and_exp;

/* The m and e of the representation, x being m × 10^e exactly, with
   the sign of x on m, exact and never raising the inexact flag. For
   a normal x, |m| is from DA_DECADE_LO to DA_DECADE_HI and e from
   -142 to 112, and for a subnormal x or a zero, |m| is below
   DA_DECADE_LO and e is -142, so that da_of_int64_and_exp(m, e) gives
   x back for every finite x but -0, which gives m = 0. m keeps its
   trailing zeros: 1 is 10^16 × 10^-16 and 5 is 5 × 10^15 × 10^-15.
   m is above 2^53 in most of each decade, where (double)m rounds it
   unless it is even, a multiple of 4 above 2^54, or of 8 above 2^55.
   e is not the exponent of x in scientific notation, the decades
   starting at DA_DECADE_LO rather than at a power of ten: that is
   da_ilogb(x), e + 15 or e + 16 for a normal x. Infinities and NaNs
   have e = 113: m is ±DA_DECADE_LO for an infinity, m × 10^e being
   then the value one step past DA_R_MAX, to which da_of_int64_and_exp
   gives back the infinity, and m is above DA_DECADE_LO in magnitude
   for a NaN, the excess being the payload.
   DA_INT64_AND_EXP_EXCEPTIONAL(p) tells whether p, a result of this
   function, is that of an infinity or NaN. */
da_int64_and_exp int64_and_exp_of_da(da x);
#define DA_INT64_AND_EXP_EXCEPTIONAL(p) ((p).e > 112)

/* floor(log10 |x|), the exponent of x in scientific notation, as IEEE
   754's logB with an integer result: da_ilogb(1) is 0, da_ilogb(999)
   is 2 and da_ilogb(0.001) is -3, from -142 for the smallest
   subnormal to 128 for the largest finite value. IEEE 754 leaves the
   result unspecified for zeros, infinities and NaN and signals them as
   invalid, for which the inexact flag stands here, as in int64_of_da:
   zeros give INT_MIN, infinities INT_MAX and NaN -INT_MAX. */
int da_ilogb(da x);

/* Converts the initial portion of nptr to the nearest DEC α value, as
   strtod does for doubles in the C locale, whatever the current locale:
   optional whitespace and sign, then decimal digits with an optional
   point and an optional exponent, or inf, infinity or nan, all
   case-insensitive. Unlike strtod, it accepts no hexadecimal form and
   never sets errno. If endptr is not null, it receives the address of
   the first unconsumed character, or nptr when there is nothing to
   convert, in which case the result is +0. */
da strtoda(const char *nptr, char **endptr);

/* -x, |x| and x with the sign of y, IEEE 754's negate, abs and
   copySign: they change only the sign bit, of NaNs too. They are C99
   inline definitions, which the compiler may expand where they are
   called; the library holds their external definitions. In C++,
   they are inline functions, whose copies, emitted weak where not
   expanded, give way to these at link time. */
inline da da_neg(da x)
{
  da res = { x.r ^ DA_R_MINUS_ZERO };
  return res;
}

inline da da_abs(da x)
{
  da res = { x.r & ~DA_R_MINUS_ZERO };
  return res;
}

inline da da_copysign(da x, da y)
{
  da res = { x.r & ~DA_R_MINUS_ZERO | y.r & DA_R_MINUS_ZERO };
  return res;
}

/* x + y, x - y, x * y, x / y and the square root of x, with the special
   cases of IEEE 754. A sum that is exactly zero is +0, except that
   (-0) + (-0) is -0, and x - y is x + -y, a NaN y excepted. A zero
   product or quotient has the exclusive-or of the signs of the
   operands, and so does x / 0, infinite for a nonzero x. inf - inf,
   0 * inf, 0 / 0, inf / inf and the square root of a negative x are
   NaN, but the square root of -0 is -0. */
da da_add(da x, da y);
da da_sub(da x, da y);
da da_mul(da x, da y);
da da_div(da x, da y);
da da_sqrt(da x);

/* x * y + z with a single rounding, as IEEE 754's fusedMultiplyAdd. */
da da_fma(da x, da y, da z);

/* x * y / z with a single rounding: x * y is not rounded, and may be
   beyond the largest da or below the smallest. The first NaN among x,
   y and z if any; 0 * inf is NaN whatever z, as are 0 / 0 and inf /
   inf. Otherwise, an infinite x or y or a zero z gives an infinity,
   and a zero x or y or an infinite z a zero, of the exclusive-or of
   the three signs. In DEC α, mul and div take almost the same time,
   and that time is roughly that of doing one multiplication and one
   division. You barely lose anything by implementing da_mul(x, y) as
   da_muldiv(x, y, one) or da_div(x, y) as da_muldiv(x, one, y). By
   calling this function with three quantities you need the prodratio
   of, you get a more accurate result for almost the price of a
   single operation. It is as if one of the operations was free (plus
   postage and handling).
 */
da da_muldiv(da x, da y, da z);

/* An accumulator, for sums of products rounded once at the end:
   m × 10^E, m of 128 bits, with a sticky bit, or an infinity or NaN;
   {0} is +0. */
typedef struct { uint64_t m[2], ex; } da_acc;

/* *r = x × y, exactly. */
void da_acc_mul(da_acc *r, da x, da y);

/* *r = x × y × 10^e, exactly, as da_acc_mul. */
/*@ requires -142 <= e <= 142; */
void da_acc_mul_int64(da_acc *r, da x, int64_t y, int e);

/* *r += *a, r and a possibly the same: exact while m has room, and
   otherwise truncated at the unit of m, the sticky bit set. With both
   operands inexact after alignment, it errs by one unit, at most
   1.2e-37 of the largest magnitude held, not of the result. */
void da_acc_add(da_acc *r, const da_acc *a);

/* *r = x, exactly, -0 and the payload of a NaN included. */
void da_acc_set_da(da_acc *r, da x);

/* *r += x, as da_acc_add. */
void da_acc_add_da(da_acc *r, da x);

/* *r /= 2: exact whenever a 128-bit m holds the result, half of an
   even m at its unit, or 5 m at the unit below, which only the unit
   of a product of two subnormals does not have; otherwise truncated,
   the sticky bit set, an accumulator already inexact losing one bit
   of m. To be done before the exit: da_half of its result would round
   a second time. */
void da_acc_half(da_acc *r);

/* *r *= 5, as da_acc_half: half of an even m at ten times its unit,
   or 5 m at its unit. */
void da_acc_times5(da_acc *r);

/* *a rounded to the nearest da: x × y + z gives da_fma's result, or
   the NaN of 0 × inf where da_fma returns a NaN z. */
da da_of_acc(const da_acc *a);

/* The square root of *a, rounded to the nearest da: √(x² + y²) is
   correctly rounded, NaN for a negative value. */
da da_acc_sqrt(const da_acc *a);

/* √(x² + y²), correctly rounded; +inf when x or y is infinite, even
   beside a NaN, as IEEE 754's hypot. */
da da_hypot(da x, da y);

/* √(x² + y² + z²), correctly rounded; +inf when x, y or z is
   infinite, even beside a NaN. */
da da_hypot3(da x, da y, da z);

/* x - n × y for the integer n nearest x / y, ties to even, as IEEE
   754's remainder. The result is exact, never raising the inexact flag,
   and at most |y| / 2 in magnitude; when zero, it has the sign of x. A
   finite x is returned unchanged when y is infinite, NaN when x is
   infinite or y is zero. The time grows with the difference of the
   exponents of x and y: one division per 19 decades, from 1 to 15. */
da da_remainder(da x, da y);

/* x × y × 10^e with a single rounding. Zeros, infinities and NaN are
   those of da_mul, y behaving like +0 when it is 0.
   e must be between -2^29 and 2^29.
   With y = 1, it is IEEE 754's scaleB, whose second operand IEEE 754
   asks to range over ±2 × (emax + p) at least, ±290 for DEC α's 128
   and 17: past the 271 decades from the smallest subnormal to the
   largest finite value. da_scaleup and da_scaledown give the same
   results sooner for e from -255 to 254. */
/*@ requires -(1 << 29) <= e <= 1 << 29; */
da da_mul_int64(da x, int64_t y, int e);

/* The same for an unsigned y, whose one more bit carries constants of
   20 digits up to 18446744073709551615. */
/*@ requires -(1 << 29) <= e <= 1 << 29; */
da da_mul_uint64(da x, uint64_t y, int e);

/* x times a positive constant K, rounded once, sooner and with a
   closer K than the functions above, for arguments ew, c and ts that
   suggest_mul.c computes from K:

     make suggest_mul
     ./suggest_mul 3.14159265358979323846264338327950288/180

   prints the call that multiplies by π / 180. The constant applied is
   c × w × 2^-(64+s) × 10^e, and the result the da nearest the product
   by it, ties, which only an even c can have, going away from zero.
   The inexact flag is raised for every finite nonzero x. Zeros,
   infinities and NaN are returned as they are.

   ew is 256 e + w, w being from 1 to 255, and ts is
   (S - 1 - DA_DECADE_LO) × 2^9 + s, s being from 1 to 8. K 10^-e is
   from 1/10 to 1, and S is the least significand whose product by
   10 K 10^-e is DA_DECADE_HI + 4 or more, in the next decade.

   For a K such as 1.5 or 5/6, one of the other functions rounds ties
   to even and raises the flag for inexact products only: suggest_mul
   prints the call to the fastest that does. */
/*@
  requires 1 <= (ew & 255);
  requires 0x8000000000000000 <= c;
  requires 1 <= ts % 512 <= 8;
  requires \let s = ts % 512; \let w = ew & 255;
    \let below = DA_DECADE_LO + ts / 512; // S - 1
    1 << (65 + s) <= 10 * w * (2 * c + 1)
    && 10 * w * below < 1 << 64
    && 10 * w * below * c < (DA_DECADE_HI + 4) << (64 + s)
    && (below == DA_DECADE_HI
        || (DA_DECADE_HI + 4) << (64 + s) <= 10 * w * (below + 1) * c);
*/
da da_mul_prepared(da x, int ew, uint64_t c, uint64_t ts);

/* 2x, as da_add(x, x) gives it, sooner: rounded once, infinite when
   too large, and x itself when zero, infinite or NaN. */
da da_twice(da x);

/* x / 2, as da_mul(x, y) gives it for y = 0.5, sooner: rounded once,
   ties to even, subnormal or zero when too small, and x itself when
   zero, infinite or NaN. */
da da_half(da x);

/* x × w / 40, x times 1 to 10: 42 for 1.05, 50 for 5/4, 60 for 1.5,
   100 for 2.5. As da_muldiv(x, y, z) gives it for y = w and z = 40,
   sooner: rounded once, ties to even, infinite when too large, and x
   itself when zero, infinite or NaN. */
/*@ requires 40 <= w <= 400; */
da da_up_40ths(da x, int w);

/* x × w / 360, x times 1/10 to 1: 30 k for k/12, 40 k for k/9, 240 for
   2/3, 270 for 3/4. As da_muldiv(x, y, z) gives it for y = w and
   z = 360, sooner: rounded once, ties to even, subnormal or zero when
   too small, and x itself when zero, infinite or NaN. */
/*@ requires 36 <= w <= 360; */
da da_down_360ths(da x, int w);

/* x × 10^k, as da_mul_int64(x, 1, k) gives it, sooner: exact, or
   infinite when too large for da_scaleup, rounded once, ties to even,
   subnormal or zero when too small for da_scaledown, and x itself
   when zero, infinite or NaN. */
/*@ requires 0 <= k <= 254; */
da da_scaleup(da x, int k);
/*@ requires -255 <= k <= 0; */
da da_scaledown(da x, int k);

/* 10^n for n from 0 to 19, the powers of ten that fit in 64 bits. */
extern const uint64_t da_powers[20];

/* x rounded to a multiple of 10^e in the rounding mode given, one of the
   constants below, or infinite when that exceeds the largest finite value.
   This is IEEE 754's quantize, without the restriction on the number of
   digits of the result, and with the rounding direction as an argument.
   NaN and infinities are unchanged, and the sign of x is kept when the
   result is zero. The modes are IEEE 754's roundTiesToEven,
   roundTiesToAway, roundTowardZero, roundTowardPositive and
   roundTowardNegative, and rounding away from zero, which IEEE 754 lacks
   and which the encoding of the others gives for free. e is between
   -2^29 and 2^29. */
#define DA_TIES_TO_EVEN 0
#define DA_TIES_TO_AWAY 1
#define DA_TOWARD_ZERO 4
#define DA_TOWARD_POSITIVE 5
#define DA_TOWARD_NEGATIVE 6
#define DA_AWAY_FROM_ZERO 7
/*@ requires -(1 << 29) <= e <= 1 << 29; */
da da_quantize(da x, int e, int mode);

/* x / 10^e rounded to an integer in the rounding mode given, one of
   those of da_quantize: the number of units of 10^e in x, such as
   int64_of_da(x, -2, DA_TIES_TO_AWAY) for the cents of an amount, with
   a single rounding. Beyond the range of int64_t, infinities included,
   the result saturates to INT64_MIN or INT64_MAX, as in Java and Rust,
   and NaN gives -INT64_MAX. No other x gives these three values, every
   integer of that size that x can reach being a multiple of 1000, and
   DA_INT64_EXCEPTIONAL(n) tells in one comparison whether n is one of
   them. IEEE 754 leaves these results unspecified and signals them as
   invalid, for which the inexact flag stands here. e is between -2^29
   and 2^29. */
/*@ requires -(1 << 29) <= e <= 1 << 29; */
int64_t int64_of_da(da x, int e, int mode);
#define DA_INT64_EXCEPTIONAL(n) \
  ((uint64_t)(n) - (uint64_t)INT64_MAX <= 2)

/* -1, 0 or 1 as x is less than, equal to or greater than y, or
   DA_UNORDERED when either is NaN. Zeros of both signs are equal.
   Comparing the result to 0 with <, <=, == or != gives IEEE 754's quiet
   predicate of the same name; for > and >=, swap the arguments instead,
   DA_UNORDERED being positive. */
#define DA_UNORDERED 2
int da_compare(da x, da y);

/* -1, 0 or 1 following IEEE 754's totalOrder: negative NaNs, then -inf up
   to -0, then +0 up to +inf, then positive NaNs, NaNs of the same sign
   being ordered by their representation. Suitable for sorting. */
int da_total_order(da x, da y);

/* The lesser and the greater of x and y, as IEEE 754's minimum and
   maximum: -0 is less than +0, and the first NaN operand, if any, is
   returned unchanged, as by the arithmetic operations. */
da da_min(da x, da y);
da da_max(da x, da y);

/* The next value towards +inf and towards -inf, as IEEE 754's nextUp and
   nextDown. The successor of both zeros is the smallest positive
   subnormal, and that of the smallest negative subnormal is -0. NaN is
   returned unchanged, and so are +inf by da_succ and -inf by da_pred. */
da da_succ(da x);
da da_pred(da x);

/* The exact value of x as text, in the style of C's %g with 17
   significant digits: 0.1, 1000, 1.5E+20, -0, inf, NaN. buf receives at
   most DA_STRING_SIZE - 1 characters and a terminator; the length is
   returned. */
#define DA_STRING_SIZE 25
int da_to_string(char buf[DA_STRING_SIZE], da x);

/* Formatting as printf does with its conversions f, e and g: fmt is what
   stands between the % and the conversion letter of a printf conversion
   specification, with the letter included, as in ".2f", "+12.5e" or "#G".
   The flags -, +, space, # and 0, the width and the precision have their
   usual meanings; * is not accepted. The value is exact in decimal, so the
   only rounding is to the precision, done with ties to even. da_snprintf
   writes at most size - 1 characters followed by a terminator and returns
   the length of the complete output; da_asprintf stores a malloc'd copy in
   *strp. Both return -1, with errno set to EINVAL on a fmt that is not
   such a specification, and to EOVERFLOW when the output would be longer
   than INT_MAX. */
int da_snprintf(char *buf, size_t size, const char *fmt, da x);
int da_asprintf(char **strp, const char *fmt, da x);

/* da_to_string to stdout. Returns what fputs returns: a nonnegative
   value on success, EOF on a write error. */
int da_print(da x);

/* Sine and cosine of an angle in degrees, in direct_deg.c. The argument
   is reduced exactly, so the results of the angles that are exact in
   degrees are as expected: da_sind(180) is 0, da_cosd(90) is 0 and
   da_sind(30) is 0.5. Both return NaN for an infinite argument and
   are within 0.504 unit in the last place of the exact value. A zero
   result has the sign of x in da_sind and is +0 in da_cosd, as in IEEE
   754's sinPi and cosPi. The inexact flag, in the build that raises
   it, is raised unless the result is exact. By Niven's theorem, the
   only exact results are 0, 0.5, 1, -0.5 and -1, which occur only at
   some multiples of 30. */
da da_sind(da x);
da da_cosd(da x);

typedef struct { da sin, cos; } da_pair;

/* The sine and the cosine of one angle. The inexact flag is raised
   unless both are exact, that is, unless x is a multiple of 90. */
da_pair da_sincosd(da x);

/* Tangent of an angle in degrees, within 0.519 unit in the last
   place of the exact value: da_tand(45) is 1, and the zeros and
   infinities are the quotients of da_sind by da_cosd, as IEEE 754's
   tanPi, so da_tand(180) is -0, da_tand(90) is +inf and da_tand(270)
   is -inf. The inexact flag is raised unless the result is 0, 1, -1
   or infinite for an argument of the form 45*n. */
da da_tand(da x);

/* The inverse functions, in degrees, in inv_trig.c: IEEE 754's
   atan2Pi, asinPi and acosPi times 180, within 0.505, 0.507 and 0.507
   unit in the last place of the exact value. da_atan2d(y, x) is the
   angle of the point (x, y), from -180 to 180, with the sign of y even
   when it is zero: da_atan2d(±0, x) is ±0 for x positive or +0 and ±180
   for x negative or -0, da_atan2d(y, ±0) is ±90 for a nonzero y, and
   the infinities give ±45, ±135, ±0, ±180 and ±90 as limits. da_asind
   is from -90 to 90 and da_acosd from 0 to 180, both NaN for |x| above
   1, da_asind keeping the sign of a zero. The inexact flag is raised
   unless the result is exact, which by Niven's theorem happens only for
   multiples of 45 from da_atan2d, when x or y is zero or infinite or
   |x| = |y|, and of 30 from the others, when x is 0, ±0.5 or ±1. */
da da_atan2d(da y, da x);
da da_asind(da x);
da da_acosd(da x);

/* The same in radians, in inv_trig.c, with one rounding:
   da_atan2(y, x), from -π to π, and da_atan(x), which is
   da_atan2(x, 1), within 0.505 unit in the last place of the exact
   value, and da_asin and da_acos within 0.507. Their zeros, signs and
   NaNs are those of the functions in degrees, and their limits the
   nearest values of π/4, π/2, 3π/4 and π, all four below the exact
   ones, as in binary64: da_asin(1), da_acos(0), da_atan2(1, 0) and
   da_atan(inf) are 1.5707963267948966, whose da_cos is 1.9e-17. The
   inexact flag is raised unless the result is a zero that the
   arguments give exactly, da_atan2(±0, x) for x positive or +0,
   da_atan2(y, +inf) for a finite y, da_atan(±0), da_asin(±0) and
   da_acos(1): by the Lindemann-Weierstrass theorem, the other results
   are irrational, da_asin(0.5) among them. */
da da_atan2(da y, da x);
da da_atan(da x);
da da_asin(da x);
da da_acos(da x);

/* x radians in degrees, for the functions above and small angles,
   and x degrees in radians, for their results, in direct_deg.c, both
   within 0.501 unit in the last place of the exact value. The
   inexact flag is raised unless x is a zero, an infinity or NaN, π
   being irrational, when dec-alpha.c is built to raise it. */
da da_degrees_of_radians(da x);
da da_radians_of_degrees(da x);

/* Sine, cosine and tangent of an angle in radians, in
   direct_rad.c, for every finite argument, reduced by a
   multiple of π/2 with 2/π to as many bits as the largest arguments
   need: da_sin and da_cos within 0.508 unit in the last place of the
   exact value, and da_tan within 0.516. All three return NaN for an
   infinite argument. A zero result has the sign of x in da_sin and
   da_tan, and da_cos(±0) is 1. The inexact flag, in the build that
   raises it, is raised unless x is a zero: by Lindemann's theorem,
   the sine, the cosine and the tangent of a nonzero rational number
   are irrational. */
da da_sin(da x);
da da_cos(da x);
da da_tan(da x);

/* The same in the medium range, |x| below 400.32, DA_DECADE_LO
   10^-13: below it, da_sin_medrange, da_cos_medrange and
   da_tan_medrange return what da_sin, da_cos and da_tan do, bit for
   bit, and raise the inexact flag as they do; from it on, the
   infinities included, they return NaN without raising it, and a
   NaN argument as it is. direct_rad.c compiled
   without DA_RAD_FULLRANGE, which the Makefile defines, has only
   these three, and leaves out all the rows of its reduction but the
   first two: 1512 bytes. */
da da_sin_medrange(da x);
da da_cos_medrange(da x);
da da_tan_medrange(da x);

/* Ten to the power x and the logarithm in base ten, in log.c,
   both within 0.501 unit in the last place of the exact value. Base
   ten makes the reduction of the argument exact, and so are the results
   that can be: da_exp10 of an integer n from -142 to 128 is 10^n,
   da_log10 of 10^n is n, and da_log10(1) is +0. da_exp10 overflows
   to +inf and underflows to the subnormals and to +0, and is +inf
   and +0 at the infinities. da_log10 is -inf for a zero of either
   sign, NaN for a negative x, and +inf for +inf. The inexact flag,
   in the build that raises it, is raised unless the result is one
   of the above, a zero or an infinity from a finite x excepted. */
da da_exp10(da x);
da da_log10(da x);

/* e to the power x, IEEE 754's exp, in log.c, within 0.501 unit in
   the last place of the exact value: 10^y for y = x log10 e, which
   takes x to 118 bits. da_exp(0) is 1, and every other result is
   inexact, e^x being irrational for any rational x but 0. da_exp
   overflows to +inf and underflows to the subnormals and to +0, and
   is +inf and +0 at the infinities. The inexact flag, in the build
   that raises it, is raised unless x is a zero, an infinity or NaN. */
da da_exp(da x);

/* 10^x - 1, IEEE 754's exp10m1, in log.c, the inverse of
   da_log10p1, within 0.503 unit in the last place of the exact value.
   10^x is not rounded before 1 is taken off, so that the result is as
   precise next to 0 as elsewhere: da_exp10m1(1e-20) is
   2.3025850929940457e-20. It is exact for an integer x from -16 to 16,
   da_exp10m1(2) being 99 and da_exp10m1(-1) -0.9. A zero is returned
   unchanged, -inf gives -1 and +inf +inf, and the result overflows as
   10^x does. The inexact flag, in the build that raises it, is raised
   unless x is one of these integers or values. */
da da_exp10m1(da x);

/* e^x - 1, IEEE 754's expm1, in log.c, within 0.502 unit in the
   last place of the exact value. e^x is not rounded before 1 is taken
   off, so that the result is as precise next to 0 as elsewhere:
   da_expm1(1e-10) is 1.00000000005e-10. A zero is returned unchanged,
   -inf gives -1 and +inf +inf, and the result overflows as e^x does.
   No other result is exact, e^x being irrational for any rational x
   but 0: the inexact flag, in the build that raises it, is raised
   unless x is a zero, an infinity or NaN. */
da da_expm1(da x);

/* log10(1 + x), IEEE 754's log10p1, in log.c, within 0.501 unit in
   the last place of the exact value. 1 + x is not rounded, so that
   the result is as precise next to 0 as elsewhere: da_log10p1(1e-20)
   is 4.342944819032518e-21. It is exact where 1 + x is a power of ten,
   da_log10p1(9) being 1 and da_log10p1(-0.9) -1. A zero is returned
   unchanged, -1 gives -inf, an x below -1 NaN, and +inf +inf. The
   inexact flag, in the build that raises it, is raised unless 1 + x
   is a power of ten or x one of these values. */
da da_log10p1(da x);

/* The natural logarithm, IEEE 754's log, in log.c, within 0.501
   unit in the last place of the exact value: the logarithm in base
   ten of da_log10, multiplied by ln 10 before it is rounded.
   da_log(1) is +0, and every other result is inexact, ln x being
   irrational for any rational x but 1. da_log is -inf for a zero of
   either sign, NaN for a negative x, and +inf for +inf. The inexact
   flag, in the build that raises it, is raised unless the result is
   0, an infinity or NaN. */
da da_log(da x);

/* ln(1 + x), IEEE 754's logp1 and C's log1p, in log.c, within
   0.501 unit in the last place of the exact value. 1 + x is not
   rounded, so that the result is as precise next to 0 as elsewhere:
   da_log1p(1e-10) is 9.9999999995e-11. A zero is returned unchanged,
   -1 gives -inf, an x below -1 NaN, and +inf +inf. No other result
   is exact: the inexact flag, in the build that raises it, is raised
   unless the result is 0, an infinity or NaN. */
da da_log1p(da x);

/* x times ln 10, in log.c, within 0.501 unit in the last place of
   the exact value: for a logarithm x in base ten, the natural one.
   da_ln_of_log10(da_log10(x)) is ln x within 1.66 units in the last
   place, and da_ln_of_log10(da_log10p1(x)) ln(1 + x) as well: the
   second rounding adds 0.5, and the error of the first, counted
   in units in the last place, grows by up to ln 10 when the product
   stays in the decade of x. da_log and da_log1p, which round once,
   are within 0.501. The inexact flag is raised unless x is a zero,
   an infinity or NaN, when dec-alpha.c is built to raise it. */
da da_ln_of_log10(da x);

/* (1 + x)^n, IEEE 754's compound, in log.c, within 0.509 unit in
   the last place of the exact value: what a unit grows to in n
   periods at the rate x, or was -n periods before when n is
   negative. The results that are DEC α values are exact, such as
   da_compound(0.05, 3), 1.157625, and da_compound(0.25, -1), 0.8, and
   the inexact flag, in the build that raises it, is raised for the
   others, overflows and underflows included. The result is 1 when x
   is a zero, or when n is 0 and x is -1 or more or NaN, and NaN for
   an x below -1, whatever n. For x = -1 it is +0 when n is positive
   and +inf when n is negative, and for x = +inf the reverse. */
da da_compound(da x, int32_t n);

/* x^y for x >= 0, IEEE 754's powr, in log.c, the power of ten of
   y log10 x, within 0.505 unit in the last place of the exact value.
   The results that are DEC α values are exact, such as
   da_powr(6.25, 1.5), 15.625, and da_powr(0.0016, -0.25), 5, and the
   inexact flag, in the build that raises it, is raised for the
   others, overflows and underflows included. The special cases are
   those of the product: a negative x gives NaN, and so do a zero y
   with a zero or infinite x, and an infinite y with x = 1, where the
   logarithm is infinite and zero; otherwise the result is 1 when y
   is a zero, and +inf or +0 when x is a zero or +inf or y is
   infinite, as the sign of y log10 x tells. -0 is a zero like +0. */
da da_powr(da x, da y);

/* The n-th root of x, x^(1/n), IEEE 754's rootn, in log.c, the
   power of ten of log10(x) / n, within 0.501 unit in the last place
   of the exact value. The results that are DEC α values are exact,
   such as da_rootn(8, 3), 2, da_rootn(-0.001, 3), -0.1, and
   da_rootn(0.0016, -4), 5, and the inexact flag, in the build that
   raises it, is raised for the others, overflows and underflows
   included, which only n = -1 reaches. n = 0 gives NaN, and so does
   a negative x when n is even. For a zero x, the result is a zero
   when n is positive and an infinity when n is negative, and the
   reverse for an infinite x, with the sign of x when n is odd and
   + when n is even. */
da da_rootn(da x, int32_t n);

/* The cube root of x, C's cbrt, in log.c: da_rootn(x, 3). */
da da_cbrt(da x);

/* (1 + x)^(1/n) - 1, in log.c, within 0.503 unit in the last place
   of the exact value: the rate at which a unit grows to 1 + x in n
   periods, da_compound of it and n being 1 + x. Neither 1 + x nor the
   root is rounded, so that the result is as precise next to 0 as
   elsewhere: da_rootnm1(0.05, 12) is 0.004074123783648302. The
   results that are DEC α values are exact, such as da_rootnm1(0.21, 2),
   0.1, da_rootnm1(0.1025, 2), 0.05, and da_rootnm1(-0.5, -1), 1, and
   the inexact flag, in the build that raises it, is raised for the
   others, underflows included. x is returned when NaN, an x below -1
   gives NaN, and a zero x a zero of the sign of x / n. For x = -1 the
   result is -1 when n is positive and +inf when negative, and for
   x = +inf the reverse. n = 0 gives the limit as n goes to +0: +inf
   for a positive x, -1 for a negative one and NaN for a zero. */
da da_rootnm1(da x, int32_t n);

/* IEEE 754's inexact flag, sticky and per thread: the library raises it
   when a result differs from the exact one, the infinities of overflow
   and the zeros of underflow included, and never clears it; a program
   that cares clears it before a computation and reads it after. Raising
   it is a compile-time option of the library: compiled with DA_INEXACT
   defined, all functions raise it but da_snprintf and da_asprintf,
   and with DA_INEXACT_PRINTF defined, these two do, when the precision
   drops nonzero digits. Either macro can be defined without the other,
   and without both the library never touches the flag. In C++, it is
   declared __thread rather than thread_local, which would make every
   access test first for a dynamic initialisation in another file. */
#ifdef __cplusplus
extern __thread int da_inexact;
#else
extern _Thread_local int da_inexact;
#endif

#ifdef __cplusplus
}
#endif

#endif
