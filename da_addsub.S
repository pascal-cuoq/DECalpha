/* da_add and da_sub for x86-64 with the System V ABI, replacing those
   of dec-alpha.c, which leaves them out under the same condition. They
   do not raise the inexact flag: with DA_INEXACT, the C stays. On other
   targets this file assembles to nothing. */

#if defined(__x86_64__) && defined(__ELF__) && !defined(DA_INEXACT)

#ifdef __CET__
#include <cet.h>
#else
#define _CET_ENDBR
#endif

/* from dec-alpha.h and da_internal.h */
#define DECADE_LO 4003199668773775
#define DECADE_HI 40031996687737742
#define INFINITY (0x7f80000000000000 + DECADE_LO)
#define NAN (INFINITY + 1)

        .text

/* da da_sub(da x, da y): x + -y, a NaN y being passed unchanged,
   placed right before da_add to fall through into it */
        .globl  da_sub
        .type   da_sub, @function
        .p2align 4
da_sub:
        .cfi_startproc
        _CET_ENDBR
        // doubling y drops its sign: y is NaN iff 2y > 2 INFINITY
        leaq    (%rsi,%rsi), %rcx
        movq    %rsi, %rax
        movabsq $2 * INFINITY, %rdx
        btcq    $63, %rax               // -y
        cmpq    %rcx, %rdx
        cmovaeq %rax, %rsi              // y not NaN: -y
        // falls through into da_add
        .cfi_endproc
        .size   da_sub, .-da_sub

/* da da_add(da x, da y): x in rdi, y in rsi, result in rax */
        .globl  da_add
        .type   da_add, @function
da_add:
        .cfi_startproc
        _CET_ENDBR
        // rax = posx, rcx = posy
        movq    %rdi, %rax
        btrq    $63, %rax
        movq    %rsi, %rcx
        btrq    $63, %rcx
        // r10 = t: -1 for opposite signs, 0 for the same sign
        movq    %rdi, %r10
        xorq    %rsi, %r10
        sarq    $63, %r10
        // rax = l, the larger magnitude, rcx = s, r9 = the sign of l,
        // the operand of magnitude l xor l
        movq    %rdi, %r9
        cmpq    %rcx, %rax
        cmovbq  %rsi, %r9
        movq    %rax, %rdx
        cmovbq  %rcx, %rax
        cmovbq  %rdx, %rcx
        xorq    %rax, %r9
        // r11 = lp.exp, rdi = sp.exp: (r - DECADE_LO) >> 55, or r >> 55
        // = 0 below DECADE_LO. lp.exp = 255: x or y is NaN or infinite.
        movabsq $DECADE_LO, %r8
        movq    %rax, %r11
        subq    %r8, %r11
        cmovbq  %rax, %r11
        shrq    $55, %r11
        cmpl    $255, %r11d
        je      .Lnot_finite
        movq    %rcx, %rdi
        subq    %r8, %rdi
        cmovbq  %rcx, %rdi
        shrq    $55, %rdi
        // rdx = d, rsi = j0 = d + t. l + s or l - s will be in decade
        // j0 or the one above, unless the signs are opposite and d <= 1,
        // where it can be in any decade below j0 + 1.
        movl    %r11d, %edx
        subl    %edi, %edx
        leaq    (%rdx,%r10), %rsi
        cmpl    $16, %esi
        jg      .Lsigned                // s cannot change l
        // rax = lp.sd, rcx = sp.sd ^ t: sd = r - (exp << 55); r11d =
        // sp.exp, to which j will be added
        shlq    $55, %r11
        subq    %r11, %rax
        movl    %edi, %r11d
        shlq    $55, %rdi
        subq    %rdi, %rcx
        xorq    %r10, %rcx
        // rdx:rax = m = lp.sd * 10^d + sp.sd, - sp.sd for t = -1: the
        // 128-bit sp.sd ^ t plus a carry in of -t
#if defined(__PIC__) && !defined(__PIE__)
        movq    da_powers@GOTPCREL(%rip), %rdi  // shared library
#else
        leaq    da_powers(%rip), %rdi
#endif
        mulq    (%rdi,%rdx,8)
        btq     $63, %r10
        adcq    %rcx, %rax
        adcq    %r10, %rdx
        // cancellation: m < DECADE_LO, which takes opposite signs and
        // d <= 1, i.e. j0 + t < 0, where m < 2^64; m is at least
        // 10 DECADE_LO for d >= 2
        leaq    (%rsi,%r10), %rcx
        sarq    $63, %rcx
        andq    %r8, %rcx
        cmpq    %rcx, %rax
        jb      .Lcancel
        // r10:rcx = m; esi = j = j0 + bump,
        // bump = m >= DECADE_LO * 10^(j0+1)
        movq    %rax, %rcx
        movq    %rdx, %r10
        movq    %r8, %rax
        mulq    8(%rdi,%rsi,8)
        cmpq    %rax, %rcx
        movq    %r10, %rax
        sbbq    %rdx, %rax
        sbbl    $-1, %esi
        // r11d = exp = sp.exp + j; rax = sd, rdx = rem, p = 10^j
        movq    (%rdi,%rsi,8), %rdi
        addl    %esi, %r11d
        movq    %r10, %rdx
        movq    %rcx, %rax
        divq    %rdi
        movabsq $DECADE_HI - 1, %rsi
        cmpq    %rsi, %rax
        ja      .Ltop
        // ties to even: sd += 2 * rem + (sd & 1) > p, in 64 bits
        // since rem < p <= 10^17
        btl     $0, %eax
        adcq    %rdx, %rdx
        cmpq    %rdx, %rdi
        adcq    $0, %rax
.Lwrap:
        // WRAP(sd, exp) = DECADE_LO + (sd - DECADE_LO | exp << 55) is
        // sd + (exp << 55), sd - DECADE_LO < 2^55 sharing no bit with
        // exp << 55, or exp being 0 below the decade. The sign, bit 63,
        // is added too.
        cmpl    $254, %r11d
        ja      .Loverflow
        shlq    $55, %r11
        leaq    (%r11,%r9), %rdx
        addq    %rdx, %rax
        retq
.Loverflow:
        // exp = 255: (exp << 55) + DECADE_LO is INFINITY
        shlq    $55, %r11
        addq    %r8, %r11
        leaq    (%r11,%r9), %rax
        retq

.Ltop:
        // top of the decade: DECADE_HI, or DECADE_LO of the next one
        movabsq $DECADE_HI + 4, %rax
        mulq    %rdi
        cmpq    %rcx, %rax
        sbbq    %r10, %rdx
        leaq    1(%rsi), %rax
        cmovbq  %r8, %rax
        adcl    $0, %r11d
        jmp     .Lwrap

.Lnot_finite:
        // lp.exp = 255: l >= INFINITY. x if x is NaN, else y if y is
        // NaN, else NAN for opposite infinities, else l with its sign.
        movabsq $INFINITY, %rdx
        andq    %r10, %rcx              // s for opposite signs, or 0
        leaq    1(%rdx), %r8            // NAN
        cmpq    %rdx, %rcx
        leaq    (%rax,%r9), %r9         // the operand of magnitude l
        cmoveq  %r8, %r9                // opposite infinities
        cmpq    %rdx, %rax
        cmovaq  %rsi, %r9               // a NaN: y, unless x is one
        movq    %rdi, %rcx
        btrq    $63, %rcx
        cmpq    %rdx, %rcx
        cmovaq  %rdi, %r9               // x NaN
        movq    %r9, %rax
        retq

.Lcancel:
        // m, below DECADE_LO, is exact; it is 0 for equal magnitudes,
        // whose difference is +0
        movq    %rax, %rdi
        movl    %r11d, %esi
        movq    %r9, %rdx
        testq   %rax, %rax
        jnz     da_of_uint64_and_biased_exp
        retq

.Lsigned:
        addq    %r9, %rax
        retq
        .cfi_endproc
        .size   da_add, .-da_add

#endif

#ifdef __ELF__
        .section .note.GNU-stack, "", %progbits
#endif
