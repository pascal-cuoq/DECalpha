/* The products by a constant for x86-64 with BMI2 and the System V
   ABI: da_mul_int64 and da_ln_of_log10, which multiplies by a
   constant through it, and da_mul_q64 and its two callers, the
   conversions between degrees and radians, replacing those of
   dec-alpha.c, da_log.c and da_sincos.c, which leave them out under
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
#define DECADE_HI 40031996687737742
#define INFINITY (0x7f80000000000000 + DECADE_LO)

        .text

/* da da_ln_of_log10(da x): x times ln 10, to 19 digits, see da_log.c */
        .globl  da_ln_of_log10
        .type   da_ln_of_log10, @function
        .p2align 4
da_ln_of_log10:
        .cfi_startproc
        _CET_ENDBR
        movabsq $2302585092994045684, %rsi
        movl    $-18, %edx
        // falls through into da_mul_int64
        .cfi_endproc
        .size   da_ln_of_log10, .-da_ln_of_log10

/* da da_mul_int64(da x, int64_t y, int e): x * y * 10^e with a single
   rounding, x in rdi, y in rsi, e in edx, result in rax: the special
   cases and the product here, the rounding in da_round_wide, shared
   with the conversions, strtoda and fma, which it jumps to. */
        .globl  da_mul_int64
        .type   da_mul_int64, @function
da_mul_int64:
        .cfi_startproc
        _CET_ENDBR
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

/* da da_radians_of_degrees(da x): x times π/180, see da_sincos.c */
        .globl  da_radians_of_degrees
        .type   da_radians_of_degrees, @function
        .p2align 4
da_radians_of_degrees:
        .cfi_startproc
        _CET_ENDBR
        movl    $-3, %esi               // e
        movabsq $0x8ba057d4256c4dfa, %rcx
        leal    6(%rsi), %edx           // t = 3
        jmp     .Lmul_q64               // 8-bit offset
        .cfi_endproc
        .size   da_radians_of_degrees, .-da_radians_of_degrees

/* da da_degrees_of_radians(da x): x times 180/π, see da_sincos.c */
        .globl  da_degrees_of_radians
        .type   da_degrees_of_radians, @function
da_degrees_of_radians:
        .cfi_startproc
        _CET_ENDBR
        xorl    %esi, %esi              // e
        movabsq $0xe52ee0d31e0fbdc3, %rcx
        leal    2(%rsi), %edx           // t = 2
        // falls through into da_mul_q64
        .cfi_endproc
        .size   da_degrees_of_radians, .-da_degrees_of_radians

/* da da_mul_q64(da x, int e, int t, uint64_t c): x times
   K = c 2^-(56+t) 10^e, see dec-alpha.c, x in rdi, e in esi, t in
   edx, c in rcx, where the System V ABI passes them, result in rax.
   Only the low 32 bits of rsi and rdx are defined: t is extended
   before it serves as an index. The product here, the
   rounding in da_round, entered past its moves, or in da_round_wide
   for a negative exponent. Its two callers set the arguments and jump
   past its _CET_ENDBR, or fall through it. */
        .globl  da_mul_q64
        .type   da_mul_q64, @function
da_mul_q64:
        .cfi_startproc
        _CET_ENDBR
.Lmul_q64:
        movq    %rdi, %rax
        movabsq $INFINITY - 2, %r10
        btrq    $63, %rax
        // rax = posx
        leaq    -1(%rax), %r9
        cmpq    %r9, %r10
        jb      .Lq64_x
        // posx - 1 is at most INFINITY - 2: x is neither zero, nor an
        // infinity, nor NaN, which K, positive, would leave as they are
        movabsq $DECADE_LO, %r10
        movq    %rdi, %r8
        movq    %rax, %rdi
        xorq    %rax, %r8
        // r8 = the sign of x, that of the result, da_round's fifth
        // argument
        subq    %r10, %rdi
        jb      .Lq64_subnormal
        // rdi = posx - DECADE_LO, the offset of a normal x
        movl    $55, %r9d
        bzhiq   %r9, %rdi, %rax
        // rax = (posx - DECADE_LO) & SD_MASK
        shrq    $55, %rdi
        // rdi = the exponent of x
        addq    %r10, %rax
        // rax = sd, the significand of x
        addl    %edi, %esi
        // esi = exp = the exponent of x + e
.Lq64_product:
        movabsq $100 * DECADE_LO, %rdi
        shlxq   %rdx, %rdi, %rdi
        // rdi = T2 = 100 DECADE_LO 2^t, which hi reaches when hi / 2^t
        // has 2 digits more than a decade; shlx reads the low 6 bits
        // of rdx only, t
        movl    $10, %r9d
        shlxq   %rdx, %r9, %r9
        // r9 = 10 2^t, the divisor p for j = 1
        leaq    (%r9,%r9,4), %r10
        addq    %r10, %r10
        // r10 = 100 2^t, p for j = 2
        shlq    $8, %rax
        // rax = sd 2^8, below 2^64 as sd is below 2^56
        testl   %esi, %esi
        js      .Lq64_wide
        leaq    (%rdi,%rdi,4), %r11
        addq    %r11, %r11
        // r11 = T3 = 1000 DECADE_LO 2^t modulo 2^64, which hi reaches
        // when hi / 2^t has 3 digits more than a decade: for t = 3,
        // the only t for which T3 wraps, it is still above any hi,
        // whose hi / 2^t has then 2 digits more at most
        mulq    %rcx
        // rdx = hi = sd 2^8 c / 2^64, from 128 DECADE_LO to
        // 2560 DECADE_LO
        leaq    (%r10,%r10,4), %rcx
        addq    %rcx, %rcx
        // rcx = 1000 2^t, p for j = 3
        incl    %esi
        cmpq    %rdi, %rdx
        cmovaeq %r10, %r9
        sbbl    $-1, %esi
        cmpq    %r11, %rdx
        cmovaeq %rcx, %r9
        sbbl    $-1, %esi
        // r9 = p = 10^j 2^t, esi = exp + j, each sbb adding 1 - CF, 1
        // for a threshold hi reaches
        movq    %rdx, %rax
        orq     $1, %rax
        // rax = hi | 1, rounded to odd, see dec-alpha.c: T2 and T3,
        // even, are on the same side of it as of hi
        xorl    %edx, %edx              // the high half of m = hi | 1
        movabsq $DECADE_HI, %r10
        jmp     da_round_divq           // (hi | 1, p, exp + j, sign)

.Lq64_x:
        movq    %rdi, %rax
        retq

.Lq64_subnormal:
        // x is subnormal, its significand posx, in rax, below
        // DECADE_LO, in r10: it is multiplied by 10 until it is not,
        // its exponent 0 + e, in esi, decreasing as many times
        leaq    (%rax,%rax,4), %rax
        addq    %rax, %rax
        decl    %esi
        cmpq    %r10, %rax
        jb      .Lq64_subnormal
        jmp     .Lq64_product

.Lq64_wide:
        // exp is negative, the result may be subnormal: da_round_wide
        // takes (hi | 1) 5^t, that is (hi | 1) / 2^t 10^t, with exp - t;
        // t is read before mulq overwrites rdx
        movl    %edx, %r10d
        // r10 = t, extended for the index
        leaq    da_powers(%rip), %r9
        movq    (%r9,%r10,8), %r9
        shrxq   %r10, %r9, %r9
        // r9 = 5^t = 10^t / 2^t
        movl    %esi, %r11d
        subl    %edx, %r11d
        // r11d = exp - t, da_round_wide's second argument
        mulq    %rcx
        orq     $1, %rdx                // hi | 1
        mulxq   %r9, %rdi, %rsi
        // rsi:rdi = (hi | 1) 5^t
        movl    %r11d, %edx
        movq    %r8, %rcx
        jmp     da_round_wide           // ((hi | 1) 5^t, exp - t, sign)
        .cfi_endproc
        .size   da_mul_q64, .-da_mul_q64

#endif

#ifdef __ELF__
        .section .note.GNU-stack, "", %progbits
#endif
