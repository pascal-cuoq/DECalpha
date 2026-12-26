# Conversion to and from `long double`

Functions `da_of_long_double_approx` and `long_double_of_da_approx`
are provided in `compatibility.c`. They are members of a set of
functions that make heavy use of pre-processing so that, at the time
of testing them, all the host `long double` functions whose results
could vary are replaced with MPFR-based test doubles. These functions
even support, on a host where `long double` maps to binary80, testing
what happens on a host where `long double` maps to binary64, by
substituting `double` for `long double` and `ilogb` for `ilogbl`. But
all these preprocessing shenanigans are only for making the functions
testable. By default, they are straightforward, fast, no-fuss
conversion functions, that do not aim for correctly-rounded results
because they are part of larger computations that introduce their own
errors anyway.

The accuracy of these two conversion functions depends on the behaviour
of the `long double` function they use, `powl`.

# Conversion from double

DEC α provides no correctly rounded conversion from binary
floating-point. Printing a binary64 number (`double` with most
compilers) with `%.34e` and parsing the result with `strtoda` gives
the nearest `da`, but the 35 digits are costly to print, and the C
standard does not guarantee them: it only recommends that `printf`
round correctly up to `DECIMAL_DIG` significant digits, which is 17
where `long double` is `double`, as with MSVC. A `printf` that is
exact to 17 significant digits, as every round-trip formatter must be,
is enough to obtain the nearest `da` to any double `x`, with a second
call for about 4% of doubles.

## The algorithm

1. If |`x`| < 1E-126, print `x` with `%.142f` and parse that. Below
   1E-126, subnormals included, the step between two `da` is 1E-142,
   so this prints at most 16 significant digits and rounds once, to
   that step.
2. Otherwise print `x` with `%.16e`, and let N be the integer that
   its 17 digits form.
   * If N is 40031996687737746, replace its last digit with 9 if |`x`|
     is one of the 16 doubles listed in the implementation below, and
     with 2 otherwise.
   * Else if N is above 40031996687737746 and ends in 5, print `x`
     again with `%.15e`.
   * Else keep the `%.16e` string.

   Parse the last string obtained with `strtoda`.

## Why it works

Up to 40031996687737742, a `da` holds all 17 digits, so `strtoda` is
exact and the only rounding is `printf`'s. Above, a `da` holds 16
digits. Rounding N to 16 digits gives the same result as rounding `x`
unless N ends in 5, because `x` is within half a unit of N; when N
ends in 5, `%.15e` rounds `x` itself to 16 digits.

For N from 40031996687737743 to 40031996687737749, `x` lies between
the last `da` of a decade, …742, and the first of the next, …750.
Their midpoint is …746, and `strtoda` rounds N to the correct side,
except when N is the midpoint itself. In the range of `da`, 32 doubles
print as that midpoint, at most one per decade since doubles there are
more than one unit of the 17th digit apart, and none is exactly on it.
16 of them lie above the midpoint and should round to …750, which the
digit 9 obtains, and 16 lie below and should round to …742, which the
digit 2 obtains. Printing them with 19 digits would also tell their
side, but those digits may be beyond what a particular `printf` gets
right.

The function below was checked against `strtoda` applied to the
exact decimal expansion of each double, printed with `%.800e`, for 10
million doubles: random ones from 1E-146 to 1E130, the neighbours of
17-digit decimals ending in 5 in every decade, and those of the
midpoints and of the powers of ten. Removing any of its three
branches makes some of them differ.

## Cost

With glibc on one particular x86-64 computer, over random doubles from
1E-90 to 1E90, the conversion takes 624 ns, against 871 ns for `%.34e`
followed by `strtoda`. For reference, the baseline is 577 ns for `%.16e`
followed by `strtoda`, which rounds twice.

About 40% of doubles have 17 digits above 40031996687737742, and a
tenth of those end in 5 and need a second call to `snprintf`. Those
that print as 40031996687737746 are of course exceptional: their
existence only adds the cost of a (predictable) test to the average
time.

## Implementation

```c
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include "dec-alpha.h"

/* The doubles in the range of da whose 17 digits are
   40031996687737746 and that lie above that midpoint. */
static const double above_midpoint[16] = {
  0x1.9d7d8fb8b3c3cp-394, 0x1.cb110fa5725b8p-341,
  0x1.1eeaa9c767793p-337, 0x1.5e3d743fe9cf7p-324,
  0x1.462fbc7c9c3f9p-294, 0x1.c4acb69c29c9ep-238,
  0x1.d89d49385dcf5p-62,  0x1.b8280da89536cp-32,
  0x1.f46663afc4acap+11,  0x1.dd37f5698c2c3p+31,
  0x1.d692e876392c9p+134, 0x1.6fa2c59c5caadp+141,
  0x1.db287ddfb6ea8p+227, 0x1.28f94eabd2529p+231,
  0x1.07c4098cb3859p+281, 0x1.c98f885f31efap+340,
};

/* The nearest da to x, from at most 17 printed digits. */
da da_of_double(double x)
{
  char s[160];
  /* Infinities and NaNs print as inf and nan, which strtoda reads. */
  if (!isfinite(x) || x > -1e-126 && x < 1e-126) {
    snprintf(s, sizeof s, "%.142f", x);
    return strtoda(s, 0);
  }
  snprintf(s, sizeof s, "%.16e", x);
  char *p = s + (s[0] == '-');
  uint64_t n = p[0] - '0';
  for (int i = 2; i < 18; i++)
    n = 10 * n + (p[i] - '0');
  if (n == 40031996687737746u) {
    /* Between ...742, the last da of a decade, and ...750, the
       first of the next: ...749 rounds up and ...742 is exact. */
    char d = '2';
    for (int i = 0; i < 16; i++)
      if (fabs(x) == above_midpoint[i])
        d = '9';
    p[17] = d;
  } else if (n > 40031996687737746u && n % 10 == 5)
    snprintf(s, sizeof s, "%.15e", x);
  return strtoda(s, 0);
}
```

## A curiosity

As a curiosity, if you only need very rough order-of-magnitude
conversion between binary64 and da, it is possible to take advantage
of the fact that despite using different bases, they both use a
logarithmic scale of the same nature. The following function converts
a double that is zero or has a magnitude between 5.6E-127 and 5.5857E128
to a da within a factor between 0.7 and 1.41. Below 5.6E-127, the
result is too low, and below 4.25E-127 it is zero. Above 5.5857E128,
infinities included, the result is garbage: a NaN, then from 4.34E129
on a finite negative number.

```c
#include <stdint.h>
#include <string.h>
#include "dec-alpha.h"

da da_of_double_approx(double x) {
  uint64_t r, u, s;
  memcpy(&r, &x, sizeof r);
  s = r & UINT64_C(0x8000000000000000);
  u = r - s;

  if (u < UINT64_C(0x25B26A0C00000000))
    // return +/-0 rather than wrapping around in the formula next
    return (da){s};

  /* 0x268826A14 / 2^32 approximates 2^55 / (2^52·log2 10) */
  u = (u >> 32) * UINT64_C(0x268826A14)
                  - UINT64_C(0x5AC88364B18FF861);
  return (da){u | s};
}
```

This is the opposite transformation, for a da that is zero or normal.
A subnormal da gives a zero, since the formula's double would be too
high. An infinity or a NaN is wrongly converted to a finite double
(between 5.5857E128 and 4.3E129).

```c
#include <stdint.h>
#include <string.h>
#include "dec-alpha.h"

double double_of_da_approx(da x) {
  uint64_t r = x.r, s = r & UINT64_C(0x8000000000000000), u = s;
  r -= s;
  if (r >= DA_DECADE_LO) {
    /* offset and multiply by (2^52·log2 10) / 2^55, the latter
       being approximated by 0x6A4D3C26 / 2^32 */
    u += ((r + UINT64_C(0x5AC88364B18FF861)) >> 32)
         * UINT64_C(0x6A4D3C26);
  }
  double d;
  memcpy(&d, &u, sizeof d);
  return d;
}
```

