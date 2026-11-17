/* da_round and da_wrap for x86-64 with the System V ABI, replacing
   those of dec-alpha.c, which leaves them out under the same
   condition. They do not raise the inexact flag: with DA_INEXACT, the
   C stays. On other targets this file assembles to nothing. */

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

/* da da_of_uint64_and_biased_exp(uint64_t i, int exp, uint64_t sign):
   the closest da to i * 10^(exp-142), i in rdi, exp, below 255, in
   esi, sign in rdx. An i above DECADE_HI jumps into da_round;
   the others, .Lnarrow, after da_wrap, are exact, and jump into
   da_wrap. */
        .globl  da_of_uint64_and_biased_exp
        .type   da_of_uint64_and_biased_exp, @function
        .p2align 4
da_of_uint64_and_biased_exp:
        .cfi_startproc
        _CET_ENDBR
        movabsq $DECADE_HI, %r10
        cmpq    %r10, %rdi
        jbe     .Lnarrow
        // i has up to 20 digits, 3 more than fit in a decade: j, the
        // number to drop, is that of the thresholds 10^j DECADE_LO, j
        // from 1 to 3, that i reaches, 10 DECADE_LO being DECADE_HI + 8
        movq    %rdx, %r8               // sign, da_round's fifth argument
        leaq    8(%r10), %rax           // 10 DECADE_LO
        xorl    %ecx, %ecx
        leaq    (%rax,%rax,4), %r9
        cmpq    %rax, %rdi
        sbbl    $-1, %ecx
        addq    %r9, %r9                // 100 DECADE_LO
        leaq    (%r9,%r9,4), %r11
        cmpq    %r9, %rdi
        sbbl    $-1, %ecx
        addq    %r11, %r11              // 1000 DECADE_LO
        cmpq    %r11, %rdi
        sbbl    $-1, %ecx
        // ecx = j: each sbb adds 1 - CF, 1 for a threshold i reaches
        leaq    da_powers(%rip), %rax
        movq    (%rax,%rcx,8), %rdx     // p = 10^j
        addl    %esi, %ecx              // exp + j
        xorl    %esi, %esi              // the high half of m = i
        jmp     .Lround_hi              // r10 = DECADE_HI still
        .cfi_endproc
        .size   da_of_uint64_and_biased_exp, .-da_of_uint64_and_biased_exp

/* da da_round_any_exp(ulll m, uint64_t p, int exp, uint64_t sign): as
   da_round, but m / p may be below DECADE_LO, m being then multiplied
   by 10 until it is not, and exp may be negative, denoting a subnormal
   or zero result; m, nonzero, in rsi:rdi, p in rdx, exp in ecx, sign in
   r8. Falls through into da_round. */
        .globl  da_round_any_exp
        .type   da_round_any_exp, @function
da_round_any_exp:
        .cfi_startproc
        _CET_ENDBR
        movq    %rdx, %r9               // p
        movabsq $DECADE_LO, %rax
        mulq    %rdx
        movq    %rax, %r10
        movq    %rdx, %r11
        // r11:r10 = t = DECADE_LO p, which m / p reaches when m does
        stc
        sbbq    %rdi, %rax
        sbbq    %rsi, %rdx
        // CF = t - m - 1 borrows, that is m >= t
        jc      .Lscaled
.Lscale:
        movl    $10, %eax
        mulq    %rdi
        imulq   $10, %rsi, %rsi
        movq    %rax, %rdi
        addq    %rdx, %rsi              // m = 10 m
        decl    %ecx                    // exp - 1
        cmpq    %r10, %rdi
        movq    %rsi, %rax
        sbbq    %r11, %rax
        jb      .Lscale
.Lscaled:
        testl   %ecx, %ecx
        js      .Lsubnormal
        movq    %r9, %rdx               // p, da_round's second argument
        // falls through into da_round
        .cfi_endproc
        .size   da_round_any_exp, .-da_round_any_exp

/* da da_round(ulll m, uint64_t p, int exp, uint64_t sign): m / p *
   10^(exp-142) rounded to the nearest da, ties to even, m in rsi:rdi,
   p in rdx, exp in ecx, sign in r8; m / p is in a decade or the holes
   above it, or below DECADE_LO when exp is 0. Falls through into
   da_wrap. */
        .globl  da_round
        .type   da_round, @function
da_round:
        .cfi_startproc
        _CET_ENDBR
        movabsq $DECADE_HI, %r10
.Lround_hi:
        // from here on r10 = DECADE_HI, which a caller that holds it
        // already jumps past the movabsq with
        movq    %rdx, %r9               // p
        movq    %rsi, %rdx
        movq    %rdi, %rax
        movl    %ecx, %esi              // exp, da_wrap's second argument
        // falls through into da_round_divq

/* da_round past its moves, not a function, reached by a direct jump
   from da_mul_constants.S with m in rdx:rax, p in r9, exp in esi,
   sign in r8 and r10 = DECADE_HI. */
        .globl  da_round_divq
        .hidden da_round_divq
da_round_divq:
        divq    %r9
        // rax = sd = m / p, rdx = rem, the quotient fitting in 64 bits
        // as m / p is below 10 * DECADE_LO
        movq    %rax, %rdi
        cmpq    %r10, %rax
        jae     .Ltop
        subq    %rdx, %r9
        btl     $0, %eax
        sbbq    %rdx, %r9
        // CF = p - rem < rem + (sd & 1), that is 2 rem + (sd & 1) > p:
        // ties to even
.Lround_up:
        movq    %r8, %rdx               // sign
        adcq    $0, %rdi
        // rdi = sd rounded
        // falls through into da_wrap
        .cfi_endproc
        .size   da_round, .-da_round

/* da da_wrap(uint64_t sd, int exp, uint64_t sign): sd * 10^(exp-142),
   or infinity when exp is 255 or more, with the sign given, sd in rdi,
   exp in esi, sign in rdx; sd is in a decade, or below DECADE_LO when
   exp is 0, or DECADE_HI + 1, which da_round passes for the DECADE_LO
   of the next decade, whose representation is the next one. */
        .globl  da_wrap
        .type   da_wrap, @function
da_wrap:
        .cfi_startproc
        _CET_ENDBR
        cmpl    $254, %esi
        jg      .Linfinity
.Lwrap:
        shlq    $55, %rsi
        orq     %rdx, %rsi
        // rsi = exp << 55 | sign: the shift leaves out the upper half of
        // rsi, which the ABI leaves undefined
        leaq    (%rdi,%rsi), %rax
        // rax = sign | DECADE_LO + ((sd - DECADE_LO) | exp << 55), the
        // or being an addition as sd - DECADE_LO is below 2^55 or exp
        // is 0, and DECADE_LO cancelling
        retq

.Ltop:
        // da_round's sd is DECADE_HI or in the holes above it: the
        // candidates are DECADE_HI and the DECADE_LO of the next decade,
        // DECADE_HI + 1 for da_wrap, with DECADE_HI + 4 as the midpoint,
        // on which DECADE_HI is the even one
        subq    %r10, %rdi              // sd - DECADE_HI, 0 to 7
        negq    %rdx                    // CF = rem != 0
        movl    $4, %eax
        sbbq    %rdi, %rax
        // CF = sd - DECADE_HI + (rem != 0) > 4, that is m above
        // (DECADE_HI + 4) * p
        movq    %r10, %rdi
        jmp     .Lround_up

/* da_add's cancellation, not a function, reached by a direct jump
   from da_addsub.S with da_add's registers: m, below DECADE_LO, in
   rax, where mul leaves it, exp in esi already, sign in r9, as mul
   writes rdx. m is exact, and 0 for equal magnitudes, whose
   difference is +0, rax already. Another m falls into .Lnarrow,
   da_of_uint64_and_biased_exp's case for it. */
        .globl  da_add_cancel
        .hidden da_add_cancel
da_add_cancel:
        movq    %rax, %rdi
        movq    %r9, %rdx
        testq   %rax, %rax
        jz      .Lret

.Lnarrow:
        // da_of_uint64_and_biased_exp's i is at most DECADE_HI: exact
        // when at least DECADE_LO, and otherwise scaled by the largest
        // power of ten, 10^k, that keeps every integer of its bit width
        // w at most DECADE_HI, the holes above it holding no multiple
        // of ten: floor(log10(10 DECADE_LO) - w log10(2)), that is
        // floor((68003 - 1233 w) / 4096) within 2^-12, exact for every
        // width up to 52. That leaves i at most one factor of ten short
        // of the decade. Both scalings stop at exp 0, where the result
        // is subnormal.
        movabsq $DECADE_LO, %r9
        cmpq    %r9, %rdi
        jae     .Lwrap
        xorl    %ecx, %ecx
        bsrq    %rdi, %rax              // w - 1, undefined for i = 0
        cmovzl  %ecx, %esi
        // exp = 0 for i = 0, for which bsr sets ZF; it then stays 0,
        // giving the zero of the sign given
        imull   $-1233, %eax, %eax
        addl    $68003 - 1233, %eax
        sarl    $12, %eax
        cmpl    %esi, %eax
        cmoval  %esi, %eax
        // eax = k, at most exp: 0 for i = 0 whatever bsr left, the
        // comparison being unsigned
        leaq    da_powers(%rip), %r11
        imulq   (%r11,%rax,8), %rdi     // m = i * 10^k
        subl    %eax, %esi              // exp - k
        cmovzq  %rcx, %r9
        // r9 = the least significand at exp - k: DECADE_LO, or 0 at
        // exp 0
        leaq    (%rdi,%rdi,4), %rax
        addq    %rax, %rax
        cmpq    %r9, %rdi
        cmovbq  %rax, %rdi
        sbbl    $0, %esi
        // rdi, esi = 10 m, exp - k - 1 for m short of the decade, or
        // m, exp - k
        jmp     .Lwrap

.Linfinity:
        movabsq $INFINITY, %rax
        orq     %rdx, %rax
.Lret:
        // da_add_cancel jumps to this retq alone
        retq

.Lsubnormal:
        // da_round_any_exp's exp is negative: zero below -16, and
        // otherwise the divisor is p 10^-exp, which may exceed 64 bits:
        // m is divided by p first, into a quotient q below 10
        // DECADE_LO, then by 10^-exp, as m' = 10 q + (rem != 0) by
        // 10^(1-exp) at exp 0. That tenth keeps the remainder on the
        // same side of the midpoint, a whole number of units of q,
        // 10^-exp being even.
        cmpl    $-16, %ecx
        jl      .Lunderflow
        movq    %rdi, %rax
        movq    %rsi, %rdx
        divq    %r9
        negq    %rdx                    // CF = rem != 0
        leaq    (%rax,%rax,4), %rdi
        adcq    %rdi, %rdi
        // rdi = m', below 2^64 as q is below 10 DECADE_LO
        xorl    %esi, %esi              // the high half of m'
        negl    %ecx                    // -exp, from 1 to 16
        leaq    da_powers+8(%rip), %rdx
        movq    (%rdx,%rcx,8), %rdx     // 10^(1-exp)
        xorl    %ecx, %ecx              // exp 0
        jmp     da_round

.Lunderflow:
        movq    %r8, %rax               // the zero of the sign given
        retq
        .cfi_endproc
        .size   da_wrap, .-da_wrap

#endif

#ifdef __ELF__
        .section .note.GNU-stack, "", %progbits
#endif
