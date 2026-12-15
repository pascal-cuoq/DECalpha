The file `dec-alpha.hpp` is the one to include in C++ source code
that uses DEC α. Here is how the library's functions are exposed
with C++ idioms:

`dec-alpha.hpp` provides the operators `+`, `-`, `*`, `/`, their
compound assignments and the comparisons (IEEE 754's, that is, the two
zeroes are equal and a NaN differs from itself). These binary
operators are declared on the C type `da` itself, with no wrapper
class, the other operand being a `da` or an integer, on either
side: of 64 bits at most for `*`, which rounds once, and of 32 bits
at most otherwise, converted exactly. A defaulted `<=>` can
compare a class with a `da` member from C++20 on. The literal suffix
`_da`, from C++14 on, gives the `da` of a decimal literal as a
constant expression: `1.10_da`, `-0._da`, `1e-142_da`. A literal whose
value would be rounded, or is beyond the largest finite value, does
not compile.

`<<` writes a `da` as `num_put` writes a `double`, following
`fixed`, `scientific`, `setprecision`, `setw` and the other flags of
the stream, and `>>` reads what `strtoda` reads, `inf` and `nan`
included. Where the standard library has `std::format`, a `da`
formats as a floating type does, `{:.2f}`, `{:>10}` or `{:+e}`, and
`{}` writes its exact value: `std::format("{}", 0.1_da + 0.2_da)` is
`0.3`. `to_string` writes that text too, and from C++17 on `to_chars`
writes it, or with `fixed` or `scientific` the exact value in that
style, or with a precision what `printf` writes. These need
`dec-alpha-cpp.cpp`, `ldexp`, `fmod`, `pow`, `nextafter`, `erf` and
`tgamma`, below, `da_compatibility.c`, and `sinh`, `cosh`, `tanh`,
`asinh`, `acosh` and `atanh`, below too, `hyperbolic.c`.

Generic code works with `da` as with `double`: `std::numeric_limits`
gives its limits and `std::hash` agrees with `==`, and the functions of
`<cmath>` that DEC α has, from `sqrt` and `fma` to `isnan` and
`nextafter`, are found where generic code calls them after `using
std::sqrt` and the like. C23's `nextup`, `nextdown`, `exp10`,
`exp10m1`, `log10p1`, `powr`, `rootn` and `compoundn` are there too,
the last two taking an `int32_t` n where C23 takes a `long long`: an n
of another type fails to compile. IEEE 754's minimum and maximum take
C23's names `fminimum` and `fmaximum`, and its minimumNumber and
maximumNumber, which return the other operand when one is NaN,
`fminimum_num` and `fmaximum_num`, which are also `fmin` and `fmax`,
DEC α having no signaling NaN. `floor`, `ceil`, `trunc`, `round`,
C23's `roundeven`, `nearbyint`, `rint`, `llround` and `llrint` round
to an integer, the current rounding direction being always ties to
even, and the last two saturate as `int64_of_da` does. `scalbn`
multiplies by a power of ten and `logb` and `ilogb` give the
exponent in radix 10, as `std::numeric_limits<da>::radix` says;
`ldexp` multiplies by a power of two, as in `<cmath>`, rounding once,
2 being no power of ten, and `frexp`, whose significand would be
binary, is absent. `ilogb` gives `FP_ILOGB0` and `FP_ILOGBNAN`,
whatever their values, and `cbrt`, `fmod`, exact, `pow`, which unlike
`powr` takes a negative x to an integer power, `isnormal` and
`fpclassify` are there too, and `erf` and `tgamma`, which go through
`long double`, so that their accuracy depends on the C library, as
`da_compatibility.h` says. From C++20 on, `std::strong_order` orders
`da` values by IEEE 754's totalOrder, as it orders `double` values.
`sin`, `cos`, `tan`, `asin`, `acos`, `atan` and `atan2` take or
return radians, as in `<cmath>`; the trigonometric functions in
degrees are `sind`, `cosd`, `tand`, `asind`, `acosd` and `atan2d`.
`sinh`, `cosh`, `tanh`, `asinh`, `acosh` and `atanh` are those of
`hyperbolic.c`, composed from the library's functions and within the
few units in the last place that `hyperbolic.h` gives for each.

`da_accumulator` is a `da_acc` with `+=`, `-=`, `add_product`, and
`half()` and `times5()`, which divide it by 2 and multiply it by 5
before it is rounded, and `da(a)` and `sqrt(a)` round an accumulator
`a` once: `da_sum(first, last)` sums with it, giving 1 for 1e20, 1
and −1e20, where `std::accumulate` gives 0. From C++17 on,
`da_exactly(f)` returns what `f()` returns, or nothing when the
inexact flag rose during the call, when linked with the objects that
raise it (see the inexact flag in `README.md`), but for `erf` and
`tgamma`, of which the flag tells nothing. The functions that round
to an integer raise it, like every other rounding, when x is not an
integer, where those of `<cmath>` other than `rint` and `llrint` need
not.

`test-cpp.cpp` tests all of these.

The demo `demo-cpp.cpp`, built by `make demo-cpp`, keeps an order book
in a `std::map` keyed by DEC α prices, where a book keyed by `double`
splits a price level: one template keeps both, `da` having the
operators and the stream output of `double`.
