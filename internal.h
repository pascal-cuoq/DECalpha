/* What the files of the library share and their users need not see:
   the 128-bit type, the layout of the representation, and the
   rounding of a fixed-point result. Not installed with dec-alpha.h. */
#ifndef DA_INTERNAL_H
#define DA_INTERNAL_H

#include "dec-alpha.h"

/* A 128-bit unsigned type is needed for access to the 64x64->128
   multiplication and 128/64->64 division that the host processor
   hopefully provides. Prefer the standard C23 type; fall back to the
   GCC/Clang extension for compilers that provide the latter but not the
   former. slll is its signed counterpart, for the signed 64x64->128
   multiplication. */
#if defined(__BITINT_MAXWIDTH__) && __BITINT_MAXWIDTH__ >= 128
typedef unsigned _BitInt(128) ulll;
typedef signed _BitInt(128) slll;
#elif defined(__SIZEOF_INT128__)
typedef __uint128_t ulll;
typedef __int128_t slll;
#else
#error "DEC alpha needs a 128-bit unsigned integer type"
#endif

/* The number of bits of a nonzero x, from the standard C23 function,
   from the count of leading zeros that GCC and Clang provide before
   C23, or from a slow loop in plain C11. */
#if __STDC_VERSION__ >= 202311L
#include <stdbit.h>
#define bit_width(x) ((int)stdc_bit_width_ull(x))
#elif defined(__GNUC__)
#define bit_width(x) (64 - __builtin_clzll(x))
#else
static inline int bit_width(uint64_t x) {
  int w = 0;
  for (; x; x >>= 1) w++;
  return w;
}
#endif

/* NOINLINE keeps a function shared by several callers out of them:
   Clang otherwise copies the kernel of the logarithms into each, 800
   bytes for a call. */
#if defined(__GNUC__)
#define NOINLINE __attribute__((noinline))
#else
#define NOINLINE
#endif

/* X86_64_DIVQ(q, r, hi, lo, d) sets q and r to the quotient and the
   remainder of hi * 2^64 + lo by d, all of 64 bits, with x86-64's divq,
   which requires hi to be below d for the quotient to fit in 64 bits. C
   cannot express that condition: dividing a ulll compiles to a call to
   __udivti3, which tests the operands before reaching the same
   instruction. X86_64_DIVQ exists only where GCC's extended asm, which
   Clang accepts too, targets x86-64, and the divisions are in C
   elsewhere. The divisor is in a register: given "rm", Clang stores it
   to the stack and divides by memory, adding a store and a load to the
   latency, where GCC always picks the register anyway. */
#if defined(__GNUC__) && defined(__x86_64__)
#define X86_64_DIVQ(q, r, hi, lo, d) \
  __asm__("divq %4" : "=a"(q), "=d"(r) \
          : "0"((uint64_t)(lo)), "1"((uint64_t)(hi)), \
            "r"((uint64_t)(d)))
#endif

/* On x86-64 ELF targets, x86-64.S, and on x86-64 macOS,
   x86-64-macOS.S, which to_macOS.ml makes from it, replace da_add
   and da_sub, with the rounding functions, da_mul, da_div,
   da_muldiv, da_fma, da_quantize and int64_of_da, da_remainder,
   da_min and da_max, da_mul_int64 and da_mul_q64 with
   da_ln_of_log10, da_degrees_of_radians and
   da_radians_of_degrees, which call them with a constant,
   da_twice, da_half, da_scaleup and da_scaledown,
   da_succ, da_pred, da_compare and da_total_order,
   da_neg, da_abs and da_copysign, da_sqrt and da_root,
   int64_and_exp_of_da and da_ilogb, strtoda and da_to_string, and
   da_acc_half and da_acc_times5; the C leaves them out, with the
   helpers and tables that only they use, and da_powers, which the
   assembly defines preceded by its own constants. The assembly does
   not raise the inexact flag, so the C stays with DA_INEXACT. It
   needs BMI1, BMI2 and LZCNT, as from -march=x86-64-v3: the C stays
   without them. */
#if defined(__x86_64__) && (defined(__ELF__) || defined(__APPLE__)) \
    && !defined(DA_INEXACT) && defined(__BMI__) && defined(__BMI2__) \
    && defined(__LZCNT__)
#define X86_64_ASM
#endif

#define DECADE_LO DA_DECADE_LO
#define DECADE_HI DA_DECADE_HI

/* After subtracting DECADE_LO from the representation of a normal da,
   shift by EXP_SHIFT to obtain the biased exponent: */
#define EXP_SHIFT 55
#define SIGN_MASK UINT64_C(0x8000000000000000)
#define SD_MASK ((UINT64_C(1) << EXP_SHIFT) - 1)

#define WRAP(sd, exp) \
  ((da){DECADE_LO \
        + ((sd - DECADE_LO) | (uint64_t)(exp) << EXP_SHIFT)})

/* The minimum unbiased exponent: */
#define EXP_MIN (-142)

/* The biased exponent of inf and NaN: */
#define EXP_INFNAN 255

#define HALF (UINT64_C(1) << 63) // half of 2^64, or one half in Q64
#define E14 UINT64_C(100000000000000)
#define E15 UINT64_C(1000000000000000)
#define E16 UINT64_C(10000000000000000)
#define E17 UINT64_C(100000000000000000)

/* The least Q64 fraction v at or above DECADE_LO 10^-16: v 10^16 has
   its integer part in a decade from there on, and v 10^17 below. */
#define VLO ((uint64_t)((((ulll)DECADE_LO << 64) + E16 - 1) / E16))

/* 10^n for n up to 19, the largest that fits in 64 bits, defined in
   dec-alpha.c: */
extern const uint64_t da_powers[20];

/* The closest DEC α value to i * 10^(exp-142), exp being the
   exponent of the representation, with the sign given, 0 or the sign
   bit, zero included: the fast path of da_of_uint64, and the
   normalization of a small integer after a cancellation, both of
   which can then jump to it. Defined in dec-alpha.c, or in
   x86-64.S on x86-64. */
/*@ requires 0 <= exp < EXP_INFNAN; */
da da_of_uint64_and_biased_exp(uint64_t i, int exp, uint64_t sign);

/* The closest DEC α value to m * 10^(exp-142) for any m and any exp,
   infinite or zero when out of range, with the sign given, also for
   m = 0: the rounding of da_mul_int64, of da_mul_q64 for a negative
   exponent, and of da_of_acc. Defined in dec-alpha.c, or in x86-64.S
   on x86-64. */
da da_round_wide(ulll m, int exp, uint64_t sign);

/* The inexact flag, raised where results are rounded when the file
   is compiled with DA_INEXACT defined, and untouched otherwise: */
#ifdef DA_INEXACT
#define INEXACT(cond) (da_inexact |= (cond))
#else
#define INEXACT(cond) ((void)0)
#endif

/* m and e such that the finite positive da of representation r is
   m 10^e, e being EXP_MIN for zero and the subnormals. */
static inline int split(uint64_t r, uint64_t *m) {
  int64_t o = (int64_t)r - (int64_t)DECADE_LO;
  if (o < 0) {
    *m = r;
    return EXP_MIN;
  }
  *m = DECADE_LO + (o & SD_MASK);
  return (int)(o >> EXP_SHIFT) + EXP_MIN;
}

/* m and e such that the finite nonzero positive da of representation
   r is m 10^e with m in a decade, the significand of a subnormal
   being scaled up */
static inline int unpack(uint64_t r, uint64_t *m) {
  int e = split(r, m);
  for (; *m < DECADE_LO; e--) *m *= 10; // a subnormal r
  return e;
}

/* The ex of a da_acc, the accumulator of acc.c, holding A 10^E:
   the sign at bit 63, as in a da, the field f = E + ACC_BIAS in bits
   1 to 30, and the sticky bit s at bit 0, or the infinity or NaN
   itself, m being then ignored, which (ex & ~SIGN_MASK) >=
   DA_R_INFINITY tells, as for a da. The lowest E is -284, that of the
   product of two subnormals, no addition going below the units of its
   operands, and da_acc_half lowering E only above it: 284 is the
   least bias that keeps f non-negative, and it is twice that of a da,
   so that the f of a product is the sum of the exponent fields of its
   factors, and that of a da its field plus 142. */
#define ACC_BIAS 284

/* the exponent field f of a finite ex, below 2^30 */
#define EXPONENT_EX(ex) ((int)((uint32_t)(ex) >> 1))

/* The da nearest to n 2^-64 10^(exp-142), ties to even, the integer
   part of n 2^-64 being in a decade or the holes above it, or below
   the decade when exp is 0. */
static inline da nearest(ulll n, int exp) {
  uint64_t sd = n >> 64, rem = n;
  if (sd >= DECADE_HI) {
    // the candidates are DECADE_HI and the DECADE_LO of the next
    // decade, whose representation is the next one; the midpoint is
    // DECADE_HI + 4, on which DECADE_HI is the even one
    return (da){WRAP(DECADE_HI, exp).r
                + (n > (ulll)(DECADE_HI + 4) << 64)};
  }
  sd += (rem | sd & 1) > HALF; // ties to even, without a branch
  return WRAP(sd, exp);
}

/* The integer nearest to √x, or either of the two nearest when √x is
   within 2^-19 of their midpoint, for x from 2^126 to (2^64 - 1)²,
   with neither floating point nor division: the results of da_sqrt,
   da_asind and da_acosd depend on no rounding mode, and they raise no
   flag of <fenv.h>. Defined in dec-alpha.c, or in x86-64.S on
   x86-64. */
/*@ requires (ulll)1 << 126 <= x <= (ulll)UINT64_MAX * UINT64_MAX; */
uint64_t da_root(ulll x);

#endif
