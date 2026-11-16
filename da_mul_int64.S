/* da_mul_int64 for x86-64 with the System V ABI, and the three
   functions that multiply by a constant through it, replacing those of
   dec-alpha.c, da_sincos.c and da_log.c, which leave them out under
   the same condition. They do not raise the inexact flag: with
   DA_INEXACT, the C stays. On other targets this file assembles to
   nothing. */

#if defined(__x86_64__) && defined(__ELF__) && !defined(DA_INEXACT)

#ifdef __CET__
#include <cet.h>
#else
#define _CET_ENDBR
#endif

/* from dec-alpha.h */
#define DECADE_LO 4003199668773775

        .text

/* da da_radians_of_degrees(da x): x times π/180, to 19 digits; see
   da_sincos.c for the constants of these three functions */
        .globl  da_radians_of_degrees
        .type   da_radians_of_degrees, @function
        .p2align 4
da_radians_of_degrees:
        .cfi_startproc
        _CET_ENDBR
        movabsq $1745329251994329577, %rsi
        movl    $-20, %edx
        jmp     .Lmul_int64             // 8-bit offset
        .cfi_endproc
        .size   da_radians_of_degrees, .-da_radians_of_degrees

/* da da_ln_of_log10(da x): x times ln 10, to 19 digits, see da_log.c */
        .globl  da_ln_of_log10
        .type   da_ln_of_log10, @function
da_ln_of_log10:
        .cfi_startproc
        _CET_ENDBR
        movabsq $2302585092994045684, %rsi
        movl    $-18, %edx
        jmp     .Lmul_int64             // 8-bit offset
        .cfi_endproc
        .size   da_ln_of_log10, .-da_ln_of_log10

/* da da_degrees_of_radians(da x): x times 180/π, to 19 digits, placed
   right before da_mul_int64 to fall through into it */
        .globl  da_degrees_of_radians
        .type   da_degrees_of_radians, @function
da_degrees_of_radians:
        .cfi_startproc
        _CET_ENDBR
        movabsq $5729577951308232088, %rsi
        movl    $-17, %edx
        // falls through into da_mul_int64
        .cfi_endproc
        .size   da_degrees_of_radians, .-da_degrees_of_radians

/* da da_mul_int64(da x, int64_t y, int e): x * y * 10^e with a single
   rounding, x in rdi, y in rsi, e in edx, result in rax: the special
   cases and the product here, the rounding in da_round_wide, shared
   with the conversions, strtoda and fma, which it jumps to. */
        .globl  da_mul_int64
        .type   da_mul_int64, @function
da_mul_int64:
        .cfi_startproc
        _CET_ENDBR
.Lmul_int64:
        movq    %rdi, %rcx
        movq    %rdi, %rax
        movabsq $~((1 << 55) - 1), %r10
        xorq    %rsi, %rcx
        btrq    $63, %rax
        // rax = posx
        shrq    $63, %rcx
        movabsq $DECADE_LO, %r8
        movq    %rax, %r11
        shlq    $63, %rcx
        // rcx = s, the sign of the result: that of x ^ y, and the
        // fourth argument of da_round_wide
        subq    %r8, %r11
        cmovbq  %rax, %r11
        // r11 = posx_offset = posx - DECADE_LO, or posx below
        // DECADE_LO
        andq    %r11, %r10
        shrq    $55, %r11
        // r11 = exp, 255 for a NaN or an infinity
        subq    %r10, %rax
        // rax = sd = posx - (posx_offset & ~SD_MASK), the exponent
        // bits of posx_offset being 0 below DECADE_LO
        cmpb    $255, %r11b
        je      .Lnot_finite
        movq    %rsi, %r10
        addl    %edx, %r11d             // exp + e
        negq    %r10
        cmovsq  %rsi, %r10
        mulq    %r10
        // mulq leaves m in rdx:rax, da_round_wide takes it in rsi:rdi
        movq    %rax, %rdi
        movq    %rdx, %rsi
        // rsi:rdi = m = sd * |y|, below DECADE_HI * 2^63, exact, and
        // zero for x or y zero, which da_round_wide rounds to s
        movl    %r11d, %edx
        jmp     da_round_wide           // (m, exp + e, s)

.Lnot_finite:
        // rax = DECADE_LO + the payload, which is 0 for an infinity;
        // r10 = 255 << 55, the exponent bits of posx_offset
        leaq    (%r8,%r10), %r9         // INFINITY
        leaq    1(%r9), %r10            // NaN
        orq     %rcx, %r9               // the infinity of sign s
        testq   %rsi, %rsi
        cmovzq  %r10, %r9               // NaN for y = 0
        cmpq    %r8, %rax
        cmovaq  %rdi, %r9               // x if NaN
        movq    %r9, %rax
        retq
        .cfi_endproc
        .size   da_mul_int64, .-da_mul_int64

#endif

#ifdef __ELF__
        .section .note.GNU-stack, "", %progbits
#endif
