# Hyperbolic functions

DEC α provides no hyperbolic functions. If they are needed, sinh and
tanh are best computed from `da_expm1`, and cosh from `da_exp`, as
shown in this tutorial.

## half_exp

For large positive values of x, sinh x and cosh x behave like e^x / 2.
This simple expression is tricky in itself: computed as
`0.5 * exp(x)`, it overflows with `exp(x)` while e^x / 2 is still
finite.

The utility function `half_exp` computes e^x / 2. It is only defined
for a sufficiently large x, and it is designed to handle large values
of x better than the naïve computation `0.5 * exp(x)` would.
It evaluates e^(x − 0.7), with x − 0.7 exact, and multiplies it
by the constant e^0.7 / 2. This avoids the overflow of e^x
between 296.118 and 296.81, where e^x / 2 is still finite.

The multiplication adds one rounding, as halving e^x would: halving is
not always exact in decimal either. The constant is held with enough
extra precision that its own error is negligible. Both computations
thus round twice, and their worst cases are about the same, where e^x
does not overflow.

```c
#include "dec-alpha.h"

/* sinh a and cosh a are e^a / 2 × (1 ∓ e^-2a). For a large a, e^-2a
   is absorbed. To avoid premature overflow, e^a / 2 is computed as
   e^(a - k) × e^k / 2, with k = 0.7, a number with few digits and
   close enough in scale. This is not too inaccurate: for a at least
   0.29968003312262258, either both exp(a) and exp(a - k) overflow
   (infinity is returned, which is accurate), or a - k is exact.
   da_mul_q64 is used to multiply by a higher-precision version of
   the constant e^k / 2. inf and NaN come out as inf and NaN. */
/*@ requires a.r >= DA_R(29968003312262258, -17); */
static da half_exp(da a)
{
  static const da k = {DA_R(7, -1)};
  da ee = da_exp(da_sub(a, k));
  /* e^0.7 / 2 × 2^57 × 100 = 14510617508768584799.052… */
  return da_mul_q64(ee, -2, 1, UINT64_C(14510617508768584799));
}
```

## sinh

With t = `da_expm1(|x|)`, sinh |x| is t × (0.5 + 0.5 / (1 + t)), and
the implementation computes it that way for most values of x.

Nothing cancels because t is nonnegative. That is what |x| is for:
without the absolute value applied to x, for a negative x,
t would be close to −1, and then 1 + t would cancel.

That t overflows too early, at a ceiling lower by ln 2 than that
intended for sinh |x|. For larger values of |x|, and here “larger”
means above 18.8, the implementation relies on the fact that sinh |x|
is e^|x| / 2 to within a relative error of e^−2|x|. Above 18.8,
that error is under three eighths of the unit roundoff, 1.25e-16,
the bound on the relative error of one rounding to nearest: the
implementation can call `half_exp`.

```c
static const da half = {DA_R(5, -1)}, one = {DA_R(1, 0)};

da da_sinh(da x)
{
  static const da big = {DA_R(188, -1)};
  da a = da_abs(x), s;
  if (a.r > big.r)
    s = half_exp(a);
  else {
    da t = da_expm1(a);
    s = da_mul(t, da_add(half, da_div(half, da_add(one, t))));
  }
  return da_copysign(s, x);
}
```

## tanh

With u = `da_expm1(−2|x|)`, tanh |x| is −u / (u + 2).

Nothing cancels here either: u + 2 is between 1 and 2. With x in place
of |x|, e^−2x would overflow for a negative x, where tanh x is only
−1. The sign of x is put back at the end.

```c
static const da two = {DA_R(2, 0)};

da da_tanh(da x)
{
  /* At tiny, the formula is closer to tanh a than a is, and below,
     a is at least as close. The representations of non-negative
     values, NaN above them, are in their order. */
  static const da tiny = {DA_R(11447142427256676, -24)},
    minus_two = {DA_R(-2, 0)};
  da a = da_abs(x);
  if (a.r < tiny.r)
    return x;
  da u = da_expm1(da_mul(a, minus_two));
  /* u / (u + 2) is -tanh |x|, and da_copysign replaces its sign. */
  return da_copysign(da_div(u, da_add(u, two)), x);
}
```

## cosh

cosh has no difference to avoid and is best computed from `da_exp`.
With h = `da_exp(|x|)`, cosh x is 0.5h + 0.5 / h. That overflows when
h overflows, too early by ln 2 as well. In order to return a finite
result when a finite result should be returned, above
296.11798586178791, the implementation switches to `half_exp`, as
`da_sinh` does. This cut-off is slightly below the overflow of h: at
296.11798586178792 and 296.11798586178793, the formula still gives a
finite result, but `half_exp` is more accurate.

`da_fma` adds 0.5 / h to 0.5h with one rounding, where a sum and then
a product by 0.5, not always exact in decimal, would take two. Here
|x| keeps h away from the subnormals, where e^x has lost digits that
0.5 / h would then lack.

```c
/* With half and half_exp from above. */
da da_cosh(da x)
{
  /* Two representations below the largest a for which e^a is
     finite: at top, the formula is the closer to cosh a, and at the
     next representation, half_exp is. */
  static const da top = {DA_R(29611798586178791, -14)};
  da a = da_abs(x);
  if (a.r > top.r)
    return half_exp(a);
  da h = da_exp(a);
  return da_fma(half, h, da_div(half, h));
}
```

## Accuracy

`da_sinh` rounds five times, twice above 18.8, `da_tanh` four, its
product by −2 included, and `da_cosh` three, twice above 296.118. Over
a million random arguments of both signs, from 1e-30 to 296.1 in
magnitude, the largest relative errors measured are 2.28 unit
roundoffs for `da_sinh`, 2.10 for `da_tanh` and 1.50 for `da_cosh`.
In units in the last place, the largest are 6.95, 6.62 and 2.98: a
result at the top of its decade has a unit ten times finer,
relatively, than an operand at the bottom of its own. Above 18.8,
`da_sinh` is within 1.34 units in the last place, where the formula
alone reached 6.56, and above 296.118, `da_cosh` is within 1.00, up
to their overflow at 296.81, where the correctly rounded results
overflow too.

Below 1.1447142427256676e-8, `da_tanh` returns x, at least as close
to tanh x as the formula, and correctly rounded for x below
1.1447142425533319e-8, the arguments for which x − tanh x, about
x³ / 3, is less than half a unit of x. The formula alone would have
returned another value for a quarter of the arguments below that, off
by up to 5.20 units in the last place.
