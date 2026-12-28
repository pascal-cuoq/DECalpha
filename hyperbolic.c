/* The hyperbolic functions and their inverses, composed from those of
   DEC α: a tutorial in the use of the library, and code that can be
   compiled with it, hyperbolic.h declaring the functions.

   The library has no native version of these functions. Composed from
   several rounded operations, each function here is within a few
   units in the last place, where those of the library are within
   about half a unit. Three ideas keep the errors down.

   - Nothing cancels. Each formula is applied to |x|, da_copysign
     putting the sign back at the end, and has no difference of close
     numbers where it is used.

   - Few roundings. da_muldiv computes x × y / z, da_fma x × y + z,
     da_hypot √(x² + y²) and the accumulator da_acc sums of products,
     each with one rounding. da_expm1, da_log1p and da_log10p1 do not
     round the 1 + x of e^x - 1 and of the logarithms of 1 + x.

   - Where intermediate results fall in their decades. A DEC α value
     is m × 10^e with m from DA_DECADE_LO to DA_DECADE_HI: its decades
     run from 4.0032 to 40.032 times a power of ten, and all values of
     one decade have the same unit in the last place, 1e-17 for 0.39
     and 1e-16 for 0.41. A rounding error in the decade above the
     result's counts up to ten times more, in units in the last place
     of the result. Most of the largest errors measured come from
     there, and a few formulas below are chosen to avoid it.

   The accuracy given with each function, in units in the last place
   of the exact value, is the largest error found, rounded up: not a
   proven bound. MATH.md records the arguments and the search.

   NaN results follow the library's convention: a NaN argument is
   returned unchanged, and any other argument outside the domain gives
   the default NaN, DA_R_NAN. */

#include "dec-alpha.h"
#include "hyperbolic.h"

static const da one = {DA_R(1, 0)}, two = {DA_R(2, 0)};

/* e^a / 2, for a at least 0.29968003312262258, inf and NaN coming out
   as they are. Computed as 0.5 × da_exp(a), it would overflow with
   e^a from 296.118 to 296.811, where e^a / 2 is still finite. Here
   e^(a - 0.7), a - 0.7 being exact, is multiplied by e^0.7 / 2 by
   da_mul_q64_prepared, whose arguments prepare_constant.c computes
   and which rounds once. So would halving e^a, not always exact in
   decimal, but e^0.7 / 2 is above 1: the product is never in a decade
   below e^(a - 0.7), where the error of da_exp would count up to ten
   times more. Halving e^a takes it to the decade below whenever m is
   under twice DA_DECADE_LO, and was measured up to 2.50 units in the
   last place off where half_exp is within 1.01. */
static da half_exp(da a)
{
  static const da k = {DA_R(7, -1)};
  da ee = da_exp(da_sub(a, k));
  /* 3.5e-21 above e^0.7 / 2 in relative terms */
  return da_mul_q64_prepared(ee, 1 * 256 + 33, 0xc7f5a484321c4129,
                             0xfe0eb2e5e84b3208);
}

/* sinh, within 3.3 units in the last place.

   With t = e^b - 1, from da_expm1(b), sinh b = (e^b - e^-b) / 2 is
   t (t + 2) / (2 (1 + t)), which da_muldiv computes with one rounding
   once 1 + t and t + 2 are known. The formula is odd in b, and is
   used with b = -|x| or b = |x|, da_copysign giving the result the
   sign of x.

   Below 0.9, b = -|x|. Then |t| is less than |x| and than sinh |x|:
   t is never in a decade above the result. With b = |x|, t would be
   |x| + x² / 2 + …, in the decade above sinh |x| = |x| + |x|³ / 6 + …
   whenever |x| is just below 4.0032 times a power of ten, and its
   own error would cost up to five units of the result: 6.05 were
   measured just below 0.040032. From 0.9 on, b = |x|, so that 1 + t,
   e^b, is not a difference: with b = -|x|, it would be e^-|x|, from
   t near -1 with the error of t, absolute, not relative.

   1 + t and t + 2 round, but their errors partly cancel each other.
   Unless 4.0032 times a power of ten falls between them, the two sums
   are in the same decade, rounded to the same unit, below which the
   integers 1 and 2 have no digits: both drop the same digits of t,
   and round them the same way, ties included, since 1 and 2 change
   neither those digits nor whether the last digit kept is even. With
   the same error δ in both sums, the quotient is off by
   δ / (t + 2) - δ / (1 + t) = -δ / ((1 + t) (t + 2)), relatively,
   about -δ / 2 for a small t, where 1 + t alone is off by δ. That is
   why the denominator is da_twice(1 + t), exact while the m of 1 + t
   is at most DA_DECADE_HI / 2, as it is below 0.9, and not
   da_fma(two, t, two), which rounds 2 + 2t only once, but at digits
   of 2t that have nothing to do with those dropped from t + 2. From
   an exact t between -0.04 and 0, the quotient was measured within
   1.50 units with da_twice(1 + t), 2.00 with da_fma, and 3.45 with
   the formula t × (0.5 + 0.5 / (1 + t)), which rounds four times.

   From 0.9 to 18.8, t is about twice sinh |x|, in the decade above it
   whenever the m of sinh |x| is above DA_DECADE_HI / 2: its error
   then costs up to 2.6 units of the result, and 3.10 were measured.
   The largest errors are elsewhere, where 4.0032 times a power of ten
   does fall between 1 + t and t + 2, t being from 2 to 1 below it,
   for |x| next to 3.68, 5.99 and so on, every 2.30, up to 17.51.
   1 + t is exact there, in the decade of t, and t + 2 rounds to the
   unit of the next one, ten times larger. So does da_twice(1 + t),
   the m of 1 + t being above DA_DECADE_HI / 2. Both errors depend on
   the last digit of t: they cancel in the quotient when it is 0, 1,
   2, 8 or 9, and are together worth 5 units of t for the others,
   2.5 units of the result, which is about t / 2 with the unit of t.
   3.25005 was found at 10.597433572076314. Above 18.8, sinh |x| is
   e^|x| / 2 within a relative error of e^-2|x|, under three eighths
   of the unit roundoff 1.249e-16, the largest relative error of one
   rounding to nearest: da_sinh switches to half_exp, within 1.35
   there. t would overflow too early anyway, from 296.118 on. */
static const da big = {DA_R(188, -1)};

da da_sinh(da x)
{
  static const da cut = {DA_R(9, -1)};
  da a = da_abs(x), s;
  if (a.r > big.r)
    s = half_exp(a);
  else {
    da t = da_expm1(a.r < cut.r ? da_neg(a) : a);
    s = da_muldiv(t, da_add(t, two), da_twice(da_add(one, t)));
  }
  return da_copysign(s, x);
}

/* cosh, within 1.6 units in the last place.

   From 0.3 on, cosh a is h + 0.25 / h with h = e^a / 2 from
   half_exp, below the result and so never in a decade above it. The
   quotient is small next to h, and the sum rounds once more: above
   18.8, the quotient is even negligible, and so is the division by
   an infinite h above 296.811. Below 0.3, where
   half_exp is not defined, cosh a is 1 + t² / (2 (1 + t)), with
   t = da_expm1(a) as for sinh: t² / (2 (1 + t)) is under 0.05, and
   its errors hardly reach the result.

   The formula of the same t as sinh, 1 + t² / (2 (1 + t)), would do
   for all a up to 18.8, but with t in the decade above the result,
   as for sinh: 3.07 units were measured there.

   cosh is even. |x| is taken by da_max(x, -x) rather than by da_abs,
   which would clear the sign of a NaN, which no da_copysign would put
   back: the library returns a NaN argument unchanged, and so do the
   functions here. */
da da_cosh(da x)
{
  static const da cut = {DA_R(3, -1)}, quarter = {DA_R(25, -2)};
  da a = da_max(x, da_neg(x));
  if (a.r < cut.r) {
    da t = da_expm1(a);
    return da_add(one, da_muldiv(t, t, da_twice(da_add(one, t))));
  }
  da h = half_exp(a);
  return da_add(h, da_div(quarter, h));
}

/* tanh, within 2.6 units in the last place.

   With t = e^-a - 1, from da_expm1(-a), which is never in a decade
   above tanh a either, tanh a = (1 - e^-2a) / (1 + e^-2a) is
   -t (t + 2) / ((1 + t)² + 1). t is from -1 to 0, so that nothing
   cancels, and e^-2a does not overflow for a large a, where t is -1
   and the result is 1.

   p = 1 + t and v = t + 2 are the sums of sinh, and their errors
   cancel in part here too: the quotient is -t v / (p² + 1), off by
   δ / v - 2 p δ / (p² + 1) relatively, about -δ / 2 for a small a.
   p² + 1 is between 1 and 2, in the decade from 0.40032 to 4.0032,
   where all values have the same unit: rounded as 2 p² + 2, between
   2 and 4, it costs half as much, relatively. The numerator is
   doubled to match. Both doublings are exact: 2 v, from 2 to 4, is
   in the decade of v, and 2 p in that of p from 0.40032 up. A
   smaller p is 1 + t with t in the decade of 1: the sum is exact,
   a multiple of 1e-16, and so is its double. From an exact t, the
   quotient was measured within 1.92 units in the last place, 2.47
   with p² + 1, and 3.48 with an fma of t, t + 2 and 2 as the
   denominator, rounded once but apart from the numerator.

   No argument is too small for the formula, which is within 2.6
   units of tanh x throughout, nor too large: the infinities give ±1,
   exactly. The tanh of a tiny x is x - x³ / 3 + …, and x is closer
   to it below 1.1447e-8, but the formula is within 2.3 there. */
da da_tanh(da x)
{
  da a = da_abs(x);
  da t = da_expm1(da_neg(a)), p = da_add(one, t), v = da_add(t, two);
  return da_copysign(da_muldiv(t, da_twice(v),
                               da_fma(p, da_twice(p), two)), x);
}

/* asinh, within 1.9 units in the last place.

   With r = asinh a, e^r = a + √(a² + 1), so that e^r - 1 is
   a + q with q = a² / (1 + √(a² + 1)), and e^-r - 1 = √(a² + 1) - 1 - a
   is q - a. r is da_log1p(a + q), and -r da_log1p(q - a). da_hypot
   gives √(a² + 1) correctly rounded, and da_muldiv q with one more
   rounding.

   Below 0.9, -r is computed: q - a is between -a and 0, never in a
   decade above r. a + q would be in the decade above r when a is
   just above 4.0032 times a power of ten and r just below, and its
   rounding would then cost up to five units of r: 5.33 were measured
   next to 0.04. From 0.9 on, a + q, as q - a would cancel more and
   more, e^-r going to 0.

   Above 1e17, r is ln 2a within 2.5e-35, and ln a + ln 2 avoids the
   overflow of 2a above half the largest value: an error of 0.501
   unit from da_log and of 0.5 from the addition. */
static const da huge = {DA_R(1, 17)},
                ln2 = {DA_R(6931471805599453, -16)};

da da_asinh(da x)
{
  static const da cut = {DA_R(9, -1)};
  da a = da_abs(x), r;
  if (a.r > huge.r)
    r = da_add(da_log(a), ln2);
  else {
    da q = da_muldiv(a, a, da_add(one, da_hypot(a, one)));
    r = da_log1p(a.r < cut.r ? da_sub(q, a) : da_add(a, q));
  }
  return da_copysign(r, x);
}

/* The NaN result of an argument x that is a NaN or outside the
   domain: x itself if it is a NaN, and the default NaN, DA_R_NAN,
   otherwise. da_max returns its first NaN operand, and x comes
   before the default NaN.

   On paper, many functions of two operands could be used in place of
   da_max. da_max is chosen because, in its x86-64 asm version at
   least, it selects with conditional moves and no branch: a call
   with a NaN leaves no trace in the branch predictor to penalise its
   other callers, which da_add's branch for special operands, never
   taken by its usual callers, would. */
static da the_right_nan(da x)
{
  return da_max(x, (da){DA_R_NAN});
}

/* acosh, within 6.0 units in the last place.

   With t = x - 1, exact below 4e16, and s = √(t² + 2t) = √(x² - 1),
   acosh x is da_log1p(t + s). The accumulator gives t² + 2t exactly
   and its square root correctly rounded.

   s is sinh(acosh x) and t + s is e^r - 1 for the result r: both
   are above r, and in the decade above it when r is just below
   4.0032 times a power of ten, t + s for more arguments than s.
   Rounded there, either costs up to five units of r. The largest
   errors are where t + s is in that decade and s still below it,
   rounded too: 5.99170 was found at x = 1.0000000801035229, where
   acosh x is next to 4.0032e-4. Taking the logarithm of e^-r, t - s,
   as asinh does, does not help, since s is rounded in it too.

   Above 1e17, the result is ln 2x within 2.5e-35, as for asinh. That
   branch takes the arguments outside the domain too, below 1, where
   the result is NaN: x - 1 would round some of them, raising the
   inexact flag, which a NaN must not. Positive numbers are ordered as
   their representations, below those of NaNs and negative numbers:
   one comparison of unsigned integers tells the two branches apart,
   once the compiler has subtracted the representation of 1. */
static const da inf = {DA_R_INFINITY};

da da_acosh(da x)
{
  if (x.r < one.r || x.r > huge.r)
    return x.r > huge.r && x.r <= inf.r ? da_add(da_log(x), ln2)
                                        : the_right_nan(x);
  da t = da_sub(x, one);
  da_acc v;
  da_acc_mul(&v, t, t);
  da_acc_add_da(&v, t);
  da_acc_add_da(&v, t);
  return da_log1p(da_add(t, da_acc_sqrt(&v)));
}

/* atanh, within 1.8 units in the last place.

   atanh a = ln((1 + a) / (1 - a)) / 2 is
   ln 10 / 2 × (log10(1 + a) - log10(1 - a)): two calls of
   da_log10p1, whose arguments a and -a are exact, the difference of
   a positive and a negative number, which does not cancel, and a
   product by ln 10 / 2, rounded once by da_mul_q64_prepared. Nothing is
   in a decade above the result: the difference is 2 / ln 10 times it,
   0.87 times.

   The natural logarithm would need a halving, as
   (log1p(a) - log1p(-a)) / 2: halving is not exact in decimal, and
   takes the difference to the decade below when m is under twice
   DA_DECADE_LO, where its error counts ten times more. ln 10 / 2,
   1.15, does not. One call of da_log10p1 would do, as
   ln 10 / 2 × log10(1 + 2a / (1 - a)), but 2a / (1 - a) is rounded,
   and is in the decade above the result whenever the m of a is above
   DA_DECADE_HI / 2: 5.09 units were measured.

   At ±1 the result is ±inf, and above 1 NaN, with no rounding: the
   formula would raise the inexact flag through da_log10p1(a). */
da da_atanh(da x)
{
  da a = da_abs(x);
  if (a.r >= one.r)
    return a.r == one.r ? da_copysign(inf, x) : the_right_nan(x);
  da d = da_sub(da_log10p1(a), da_log10p1(da_neg(a)));
  /* 3.1e-21 below ln 10 / 2 in relative terms */
  return da_copysign(da_mul_q64_prepared(d, 1 * 256 + 17,
                                         0xddea3f0b8b888aad,
                                         0xda9ef0bc0465d807), x);
}
