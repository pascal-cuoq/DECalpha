/* The arithmetic for x86-64 with BMI1, BMI2, LZCNT and the System V
   ABI.

   The functions here do not raise the inexact flag: the C version
   is compiled for the inexact-flag-setting version.

   On other targets, including x86-64 without these extensions, as
   with plain -march=x86-64, or with the 32-bit pointers of the x32
   ABI, this file assembles to nothing but its notes. */

/* endbr64, the target that indirect branches need under the IBT of
   CET, is a NOP on processors without it: it starts every entry in
   every build, which keeps the layout the same with and without CET.
   Only the property note, which tells the linker that this object
   supports IBT and the shadow stack, depends on the build, and
   cet.h emits it. The linker reads that note, not the code, so an
   entry can do without endbr64 if no indirect branch reaches it:
   da_round and da_wrap, local to this file, and da_root, internal
   and .hidden, which no PLT entry would reach even in a shared
   library, none of them having its address taken. The note is there
   on every target: one object without it, even empty, turns both
   off for the whole program. */
#ifdef __CET__
#include <cet.h>
#endif

#if defined(__x86_64__) && defined(__LP64__) && defined(__ELF__) \
    && !defined(DA_INEXACT) && defined(__BMI__) && defined(__BMI2__) \
    && defined(__LZCNT__)

/* from dec-alpha.h */
#define DECADE_LO 4003199668773775
#define DECADE_HI 40031996687737742
#define INFINITY (0x7f80000000000000 + DECADE_LO)

/* const uint64_t da_powers[20]: 10^n for n up to 19, the largest
   that fits in 64 bits, which dec-alpha.c defines when the C stays,
   preceded by INFINITY - 1 and another handy constant, and followed
   by DECADE_LO and tables for the square root. The code names it
   .Lpowers: a shared library does not link a reference relative to
   rip to a symbol that it exports, as it does da_powers.

   The offsets from da_powers are numbers, which the offset macro
   checks against the labels: this works around the issue that
   LLVM's assembler, on macOS, gives a label difference a 32-bit
   displacement, and the layout would differ between the two
   systems. */
#define OFF_INF_M1 -16
#define OFF_DECADE17_HI -8
#define OFF_DECADE_LO 160
#define OFF_SQRT_T 168
#define OFF_SQRT_SQUARE_LO 176
#define OFF_RSQRT_DROP 184
#define OFF_RSQRT 232
        .section .rodata
        .p2align 3
.Lrodata:
.Linf_m1:
        .quad   INFINITY - 1
.Ldecade17_hi:
        // the high word of DECADE_LO 10^17, the least of decade 17:
        // .Lfma_general's threshold
        .quad   0x13bcbf936b38
        .globl  da_powers
        .type   da_powers, @object
da_powers:
.Lpowers:
        .quad   1, 10, 100, 1000, 10000, 100000, 1000000
        .quad   10000000, 100000000, 1000000000, 10000000000
        .quad   100000000000, 1000000000000, 10000000000000
        .quad   100000000000000, 1000000000000000
        .quad   10000000000000000, 100000000000000000
        .quad   1000000000000000000, 10000000000000000000
        .size   da_powers, .-da_powers
.Ldecade_lo:
        .quad   DECADE_LO
.Lsqrt_t:
        // (T - DECADE_LO) << 8 - 2^63, da_sqrt's signed threshold
        .quad   -6145635609514823936
.Lsqrt_square_lo:
        // the low half of (DECADE_HI + 4)^2, da_sqrt's other threshold
        .quad   -2202649417751969980
        // the drops and the values of the seed of da_root, the
        // tables da_rsqrt_drop and da_rsqrt of dec-alpha.c, made by
        // gen_root.c: entry i - 16 of each at reg + 32 + i and reg +
        // 64 + 2i, reg being &da_powers[16]
.Lrsqrt_drop:
        .byte   244, 224, 206, 190, 177, 164, 154, 144, 135, 127, 120, 114
        .byte   108, 102, 97, 93, 88, 84, 81, 77, 74, 71, 69, 66
        .byte   64, 61, 59, 57, 55, 53, 52, 50, 49, 47, 46, 44
        .byte   43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32
.Lrsqrt:
        .short  65511, 63560, 61771, 60123, 58605, 57191, 55880, 54652
        .short  53501, 52420, 51403, 50444, 49535, 48672, 47854, 47079
        .short  46334, 45627, 44954, 44305, 43686, 43091, 42524, 41974
        .short  41447, 40936, 40447, 39974, 39516, 39074, 38650, 38235
        .short  37837, 37447, 37072, 36704, 36351, 36007, 35672, 35347
        .short  35030, 34721, 34421, 34128, 33842, 33563, 33290, 33024
        .size   .Lrodata, .-.Lrodata
        .macro  offset label, off
        .if     \label - da_powers - \off
        .error  "\label is not at da_powers + \off"
        .endif
        .endm
        offset  .Linf_m1, OFF_INF_M1
        offset  .Ldecade17_hi, OFF_DECADE17_HI
        offset  .Ldecade_lo, OFF_DECADE_LO
        offset  .Lsqrt_t, OFF_SQRT_T
        offset  .Lsqrt_square_lo, OFF_SQRT_SQUARE_LO
        offset  .Lrsqrt_drop, OFF_RSQRT_DROP
        offset  .Lrsqrt, OFF_RSQRT

/* The code, aligned to the 64-byte line, the largest window of the
   front ends of Intel and AMD processors: offsets in this file are
   then the same modulo 64 in any program it is linked into. It has
   one unwinding entry: the CIE's rule, the return address at rsp,
   holds at every instruction with nothing pushed; .Lfma_special's
   pushq and each pushq $10 declare theirs. */
        .text
        .p2align 6

/* da da_succ(da x) and da da_pred(da x): the next representation
   towards +inf and towards -inf. da_pred(x) is -da_succ(-x).
   Branch-free: a branch on the sign would mispredict on
   a mix of signs. m is CF shifted to bit 63, and da_succ runs into
   da_pred without a jump: its xorq to r11, which clears CF, takes as
   its immediate da_pred's endbr64 and stc. Of endbr64's bytes, only
   the second can start an instruction (nop %edx), which keeps the two
   decodings apart no longer, hence the swallow of all four. The same
   bytes thus decode two ways: Ice Lake's uop cache holds one at a
   time, Zen 2's and Zen 5's both. */
        .globl  da_succ
        .type   da_succ, @function
da_succ:
	.cfi_startproc	/* phasic */
        endbr64
        .byte   0x49, 0x81              // xorq $imm32, %r11: CF = 0

        .globl  da_pred
        .type   da_pred, @function
da_pred:
        endbr64
        stc
        sbbl    %esi, %esi              // bit 0 = CF
        shlq    $63, %rsi               // m
        movabsq $2 * INFINITY, %rcx
        leaq    1(%rsi), %rdx           // m + 1
        xorq    %rdi, %rsi              // x'
        leaq    1(%rdi), %rax
        leaq    -1(%rdi), %r8
        cmovsq  %r8, %rax               // x' negative: x - 1
        addq    %rsi, %rsi              // 2 posx', CF = sign of x'
        cmovzq  %rdx, %rax              // x' a zero: m + 1
        sbbq    %rcx, %rsi
        // CF = 2 posx' < 2 INFINITY + sign: x' finite, or -inf
        cmovncq %rdi, %rax              // x' NaN or +inf: x
        retq

.Lstrto_match:
        // eax = the number of the first characters of rsi that match
        // the word in rdx, lowercase, packed from its low byte, ZF
        // if they all do. (c ^ w) & ~0x20 is 0 for c = w or c = w
        // - 0x20, the uppercase letter, w being lowercase: c | 0x20
        // = w, as in the C's prefix. A mismatch, the terminator one
        // at the latest, stops the reading.
        xorl    %eax, %eax
.Lstrto_match_char:
        xorb    (%rsi,%rax), %dl
        testb   $0xdf, %dl
        jnz     .Lstrto_match_end
        incl    %eax
        shrq    $8, %rdx
        jnz     .Lstrto_match_char
.Lstrto_match_end:
        retq

/* da da_mul_int64(da x, int64_t y, int e): x * y * 10^e with a single
   rounding, x in rdi, y in rsi, e in edx, result in rax: the special
   cases and the product here, the rounding in da_round_wide, shared
   with the conversions, strtoda and fma, which it jumps to. */
        .globl  da_mul_int64
        .type   da_mul_int64, @function
da_mul_int64:
        endbr64
        movq    %rsi, %r8
        sarq    $63, %r8
        // r8 = n, -1 for a negative y and 0 otherwise
.Lmul_magnitude:
        // also the entry of da_mul_uint64, whose n is 0: x in rdi, y
        // in rsi, e in edx, n in r8
        movl    %edx, %eax              // e
        movq    %rdi, %rdx
        btrq    $63, %rdx
        // rdx = posx
        xorq    %r8, %rsi
        movq    .Ldecade_lo(%rip), %r11
        movq    %rdx, %rcx
        subq    %r8, %rsi
        // rsi = |y| = (y ^ n) - n
        subq    %r11, %rcx
        cmovbq  %rdx, %rcx
        // rcx = posx_offset = posx - DECADE_LO, or posx below
        // DECADE_LO
        xorq    %rdi, %r8
        shrq    $55, %rcx
        // rcx = exp, 255 for a NaN or an infinity
        shrq    $63, %r8
        rorxq   $9, %rcx, %r10          // exp << 55
        rorq    %r8
        // r8 = s, the sign of the result, that of x ^ n, and the
        // sign of .Lround_wide_r8
        subq    %r10, %rdx
        // rdx = sd = posx - (exp << 55), exp being 0 below
        // DECADE_LO: mulx's implicit operand
        cmpb    $255, %cl
        je      .Lnot_finite
        mulxq   %rsi, %rdi, %rsi
        // rsi:rdi = m = sd * |y|, below DECADE_HI * 2^64, exact, and
        // zero for x or y zero, which da_round_wide rounds to s
        leal    (%rcx,%rax), %edx
        jmp     .Lround_wide_r8         // (m, exp + e, s)

.Lnot_finite:
        // rdx = DECADE_LO + the payload, which is 0 for an infinity;
        // r10 = 255 << 55, exp << 55
        leaq    (%r11,%r10), %r9        // INFINITY
        leaq    1(%r9), %r10            // NaN
        orq     %r8, %r9                // the infinity of sign s
        testq   %rsi, %rsi
        cmovzq  %r10, %r9               // NaN for y = 0
        cmpq    %r11, %rdx
        cmovbeq %r9, %rdi               // x stays if NaN
        movq    %rdi, %rax
        retq

/* da da_mul_uint64(da x, uint64_t y, int e): the same for an unsigned
   y, which da_mul_int64's code never negates. */
        .globl  da_mul_uint64
        .type   da_mul_uint64, @function
da_mul_uint64:
        endbr64
        xorl    %r8d, %r8d              // n = 0
        jmp     .Lmul_magnitude

/* int da_compare(da x, da y) and int da_total_order(da x, da y): x
   in rdi, y in rsi, result in eax. As signed integers, x and y are
   in the total order, -0 below +0, unless both are negative, where
   the order is reversed, as in da_min: the signed compare gives the
   result, negated when both are negative. da_compare returns
   DA_UNORDERED for a NaN operand, out of line, and otherwise falls
   into da_total_order with -0 replaced by +0, the only other
   representation of an equal value. */
        .globl  da_compare
        .type   da_compare, @function
da_compare:
        endbr64
        movabsq $2 * INFINITY, %r8
        movq    %rdi, %rdx
        addq    %rdx, %rdx              // 2 posx
        cmovzq  %rdx, %rdi              // -0: +0
        movq    %rsi, %rcx
        addq    %rcx, %rcx              // 2 posy
        cmovzq  %rcx, %rsi
        cmpq    %r8, %rdx
        ja      .Lunordered
        cmpq    %r8, %rcx
        ja      .Lunordered
        // falls through into da_total_order

        .globl  da_total_order
        .type   da_total_order, @function
da_total_order:
        endbr64
        orl     $-1, %ecx
        xorl    %eax, %eax
        cmpq    %rsi, %rdi
        setg    %al
        cmovll  %ecx, %eax              // the order of x and y
        movl    %eax, %edx
        negl    %edx                    // that of y and x
        testq   %rsi, %rdi              // SF: both negative
        cmovsl  %edx, %eax
        retq

.Lunordered:
        // da_compare's NaN operand
        movl    $2, %eax                // DA_UNORDERED
        retq
.Lfma_general:
        // a is below 2^64 or z subnormal, whichever is the coarser:
        // a in rcx:rax, b in r8, r10 = 0, WA in rdi, WB in rsi, d in
        // r11d, nonzero. The coarser becomes a, scaled as in the C to
        // decade 17, but not beyond the unit of b, by 10^k with k =
        // 17 - decade(a): j, the decade of the least integer of the
        // bit width of a, as in da_round_wide, is decade(a) or one
        // below, and a 10^k0 with k0 = 16 - j is in decade 16 or 17,
        // times 10 when below 2^64 times the high word of DECADE_LO
        // 10^17: those up to 1.65e19 below DECADE_LO 10^17 stay in
        // decade 16, 4e-14 short of decade 17, at a unit ten times
        // coarser, which rounds the same, as .Lfma_far explains
        testl   %r11d, %r11d
        movq    %rax, %r9
        cmovsq  %r8, %rax
        cmovsq  %r9, %r8
        cmovsq  %rcx, %r10
        movq    %rdi, %r9
        cmovsq  %rsi, %rdi
        cmovsq  %r9, %rsi
        subq    %r10, %rcx
        // a, the coarser, in rcx:rax, nonzero, b in r10:r8, and their
        // words WA and WB in rdi and rsi
        movl    %r11d, %edx
        negl    %edx
        cmovnsl %edx, %r11d             // |d|
        bsrq    %rax, %r9
        bsrq    %rcx, %rdx
        leal    64(%rdx), %edx
        cmovnzl %edx, %r9d              // w - 1, as in da_round_wide
        imull   $-1233, %r9d, %r9d
        addl    $133539, %r9d
        xorl    %edx, %edx
        sarl    $12, %r9d
        // r9d = k0 = 16 - j, (133539 - 1233 (w-1)) >> 12, from -1,
        // for an a of decade 17, to 32, for a subnormal z of 1
        cmovsl  %edx, %r9d
        decl    %r11d
        cmpl    %r11d, %r9d
        cmoval  %r11d, %r9d
        // r9d = K0 = min(k0, |d| - 1), from 0: a 10^K0 is below
        // DECADE_LO 10^17 when K0 is |d| - 1 below k0, and the
        // product by 10 then reaches the unit of b
        cmpl    $19, %r9d
        jbe     .Lfma_scale
        // 10^K0 exceeds 64 bits: a is a subnormal z, multiplied by
        // 10^17 first
        movq    .Lpowers + 17 * 8(%rip), %rdx
        mulxq   %rax, %rax, %rcx
        subl    $17, %r9d
        subq    $17, %rdi
.Lfma_scale:
        subq    %r9, %rdi
        leaq    .Lpowers(%rip), %r11
        movq    (%r11,%r9,8), %rdx
        mulxq   %rax, %rax, %r9
        imulq   %rdx, %rcx
        addq    %r9, %rcx               // A0 = a 10^K0
        cmpq    OFF_DECADE17_HI(%r11), %rcx
        // CF = A0 hi < that of DECADE_LO 10^17, mov, mulx and lea
        // leaving the flags
        movl    $10, %edx
        mulxq   %rax, %r9, %rdx
        leaq    (%rcx,%rcx,4), %r11
        leaq    (%rdx,%r11,2), %rdx     // 10 A0
        cmovcq  %r9, %rax
        cmovcq  %rdx, %rcx
        sbbq    $0, %rdi
        // A in rcx:rax, and WA at its exponent
        movl    %edi, %r9d
        movl    %edi, %r11d
        subl    %esi, %r11d             // d'
        jnz     .Lfma_far

.Lfma_sum:
        // also .Lfma_general's entry: A and b at the same unit, the
        // exact sum A ± b, A in rcx:rax, b in r10:r8, their words in
        // rdi and rsi, the exponent in r9d. Its sign is that of the
        // larger term, and sa & sb for a sum of 0. Branch-free: on a
        // mix of signs, a branch would mispredict.
        movq    %rdi, %rdx
        xorq    %rsi, %rdx
        sarq    $63, %rdx               // M = -1 for opposite signs
        xorq    %rdx, %r8
        xorq    %rdx, %r10
        subq    %rdx, %r8
        sbbq    %rdx, %r10              // t' = b ^ M - M, that is ± b
        xorl    %edx, %edx
        xorl    %r11d, %r11d
        subq    %rax, %rdx
        sbbq    %rcx, %r11              // -A, not waiting for t'
        subq    %r8, %rdx
        sbbq    %r10, %r11              // -A - t'
        addq    %r8, %rax
        adcq    %r10, %rcx              // A + t', SF = negative
        cmovsq  %rdx, %rax
        cmovsq  %r11, %rcx              // m = |A + t'|
        movq    %rdi, %rdx
        cmovsq  %rsi, %rdx              // the sign of the larger
        andq    %rdi, %rsi
        movq    %rax, %r11
        orq     %rcx, %r11
        cmovzq  %rsi, %rdx              // sa & sb for m = 0
        movq    %rcx, %rsi
        movl    %edx, %ecx
        xorq    %rdx, %rcx              // the sign alone
        movq    %rax, %rdi
        leal    -142(%r9), %edx
        jmp     .Lround_wide            // (m, exp, sign)

/* da_sqrt's blocks out of line. */
.Lsqrt_special:
        // x is zero, infinite, NaN or negative: rax = x - 1, rdx =
        // INFINITY - 1, rcx = NAN. -x - 1 is at most INFINITY - 1 for
        // x negative, finite or -inf, but not -0, whose root is NaN;
        // the others, +0, -0, +inf and NaN, are their own root.
        // Branch-free: a branch would mispredict on a mix of them.
        btcq    $63, %rax               // -x - 1
        cmpq    %rdx, %rax
        cmovaq  %rdi, %rcx
        movq    %rcx, %rax
        retq

.Lsqrt_subnormal:
        // x is subnormal: sd = x, at exp 0, even, with j = 16 and E =
        // 126, M = sd 10^16 reaching DECADE_LO^2 once sd reaches T0 =
        // ceil(DECADE_LO^2 / 10^16): sd is multiplied by 100 until it
        // does, below 9 times, staying below 100 T0 < 2^63, and E
        // goes down by 2 each time; rdx = 10^16 already
        movl    $63, %r11d              // E / 2
        movabsq $1602560758807047, %rsi // T0
        jmp     .Lsqrt_test
.Lsqrt_scale:
        imulq   $100, %rdi, %rdi
        decl    %r11d
.Lsqrt_test:
        cmpq    %rsi, %rdi
        jb      .Lsqrt_scale
        jmp     .Lsqrt_sd

/* da da_sqrt(da x): the square root of x, x in rdi, result in rax.
   With sd and exp the significand and the exponent of x, j of the
   parity of exp, and E = exp + 142 - j, the root is that of M = sd
   10^j, times 10^(E/2 - 142). j is 16 for an even exp, and 15 for an
   odd one unless that leaves M below DECADE_LO^2, where it is 17, so
   that M is from DECADE_LO^2 to 100 DECADE_LO^2 and its root in the
   decade or the holes above it: one product by a power of ten, chosen
   without a branch. da_root, on X = M 4^k from 2^126 up, gives the
   nearest integer n to the root of M or the one below, r, as in the
   C, whose comments explain why: n is r + 1 when M exceeds r² + r,
   that is when X exceeds R² for R = (2r + 1) 2^(k-1). Zero, infinite,
   NaN and negative operands, and subnormal ones, out of line. */
        .globl  da_sqrt
        .type   da_sqrt, @function
da_sqrt:
        endbr64
        movq    .Linf_m1(%rip), %rdx
        leaq    -1(%rdi), %rax
        leaq    2(%rdx), %rcx           // NAN, for .Lsqrt_special
        cmpq    %rdx, %rax
        jae     .Lsqrt_special
        // x is positive and finite, not zero
        leaq    .Lpowers + 16 * 8(%rip), %r10
        // r10 = &da_powers[16], which 10^15, 10^16 and 10^17 are
        // reached from without a 32-bit displacement
        movq    (%r10), %rdx            // 10^16, also for a subnormal
        movq    %rdi, %rax
        subq    OFF_DECADE_LO - 16 * 8(%r10), %rax
        jc      .Lsqrt_subnormal
        // rax = x - DECADE_LO = (sd - DECADE_LO) | exp << 55, x normal
        movq    %rax, %rsi
        shrq    $55, %rsi
        shlq    $55, %rsi
        subq    %rsi, %rdi              // sd
        movq    %rax, %r11
        shrq    $56, %r11               // exp >> 1, CF = exp & 1
        cmovcq  -8(%r10), %rdx        // 10^15 for an odd exp
        adcl    $63, %r11d              // E / 2
        shlq    $8, %rax
        // rax = (sd - DECADE_LO) << 8, with exp & 1 for its sign bit:
        // below the signed constant for an odd exp and sd below T =
        // ceil(DECADE_LO^2 / 10^15), where sd 10^15 is below
        // DECADE_LO^2
        cmpq    OFF_SQRT_T - 16 * 8(%r10), %rax
        cmovlq  8(%r10), %rdx         // 10^17
        leal    -1(%r11), %esi
        cmovll  %esi, %r11d
.Lsqrt_sd:
        // also the end of .Lsqrt_subnormal: rdi = sd, rdx = 10^j,
        // r11d = E / 2
        mulxq   %rdi, %rdi, %rsi        // rsi:rdi = M = sd 10^j
        lzcntq  %rsi, %rcx
        andl    $62, %ecx
        // ecx = 2k, from 16 to 24: X = M 4^k is from 2^126 to
        // (2^64 - 1)^2, as in the C
        shlq    $55, %r11
        // r11 = E << 54, the exponent bits of the root
        cmpq    %rdi, OFF_SQRT_SQUARE_LO - 16 * 8(%r10)
        movabsq $86874992811930, %rdx
        sbbq    %rsi, %rdx
        // CF = M > (DECADE_HI + 4)^2: a root above DECADE_HI rounds to
        // the DECADE_LO of the next decade, the next representation,
        // rather than to DECADE_HI
        adcq    $0, %r11
        // r11 = E << 54 + CF, at no cost to the n + r11 to come: when
        // CF is set, n is above DECADE_HI and gives way to the cap
        // DECADE_HI + r11, the next DECADE_LO
        shldq   %cl, %rdi, %rsi
        shlxq   %rcx, %rdi, %rdi        // rsi:rdi = X
        shrl    %ecx
        decl    %ecx                    // k - 1, from 7 to 11
        callq   .Lroot
        // rax = F, within 1/2 + 2^-19 of the root of X; da_root keeps
        // rsi:rdi, rcx and r11
        shrxq   %rcx, %rax, %rax        // q = F >> (k - 1)
        movq    %rax, %rdx
        orq     $1, %rdx
        shlxq   %rcx, %rdx, %rdx        // R = (2r + 1) 2^(k-1)
        mulxq   %rdx, %r9, %r10         // r10:r9 = R²
        shrq    %rax                    // r = q >> 1 = F >> k
        cmpq    %rdi, %r9
        sbbq    %rsi, %r10
        // CF = X > R²: n = r + 1
        adcq    %r11, %rax              // n, at the exponent of the root
        movabsq $DECADE_HI, %r9
        addq    %r11, %r9
        cmpq    %r9, %rax
        cmovaq  %r9, %rax
        // n above DECADE_HI: DECADE_HI or the next DECADE_LO, the root
        // being at most 10 DECADE_LO
        retq

/* uint64_t da_root(ulll x): the integer root of dec-alpha.c, x in
   rsi:rdi, result in rax, by the C's steps, bit for bit. da_sqrt
   calls .Lroot with r10 = &da_powers[16], and relies on more than
   the ABI promises: da_root writes only rax, rdx and r8 to r10,
   touches no memory but the seed and its return address, and needs
   no alignment of rsp. */
        .globl  da_root
        .hidden da_root
        .type   da_root, @function
da_root:
        leaq    .Lpowers + 16 * 8(%rip), %r10
.Lroot:
        movq    %rsi, %rax
        movq    %rsi, %r8
        shrq    $58, %rax               // i = m >> 58, from 16 to 63
        shlq    $6, %r8
        movzbl  OFF_RSQRT_DROP - 16 - 16 * 8(%r10,%rax), %edx
        movzwl  OFF_RSQRT - 32 - 16 * 8(%r10,%rax,2), %eax
        // rdx = D, rax = V, entry i - 16 of the seed, m = rsi
        shrq    $14, %r8                // φ_t, 50 bits
        imulq   %rdx, %r8               // D φ_t, Q63
        shlq    $47, %rax
        subq    %rdx, %rax              // V << 47 - D
        subq    %r8, %rax               // y, Q63
        leaq    -32(%rsi), %rdx
        mulxq   %rax, %r8, %r8
        shlq    $2, %r8                 // s = 4 hi((m - 32) y), Q63
        movabsq $0xbfffffffffffffff, %r10
        // r10 = K = 3 2^62 - 1, every bit set but bit 62: d below
        // 2^62, s y staying below 1, has its bits among those of K,
        // and K - d is K ^ d
        // the C's two steps
        movq    %r8, %rdx
        mulxq   %rax, %rdx, %rdx        // d = hi(s y), Q62
        xorq    %r10, %rdx              // u = K - d, Q63
        mulxq   %r8, %r8, %r8
        mulxq   %rax, %rax, %rax
        addq    %r8, %r8                // s = 2 hi(s u)
        addq    %rax, %rax              // y = 2 hi(y u)
        movq    %r8, %rdx
        mulxq   %rax, %rdx, %rdx        // d = hi(s y), Q62
        xorq    %r10, %rdx              // u = K - d, Q63
        mulxq   %r8, %r8, %r8
        mulxq   %rax, %rax, %rax
        addq    %r8, %r8                // s = 2 hi(s u)
        addq    %rax, %rax              // y = 2 hi(y u)
        // e = X - s², below 2^86, then F = s + (e >> 24) y 2^-103
        // rounded, within 1/2 + 2^-19 of the root of X
        movq    %r8, %rdx
        mulxq   %r8, %r10, %r9          // r9:r10 = s²
        movq    %rdi, %rdx
        subq    %r10, %rdx
        movq    %rsi, %r10
        sbbq    %r9, %r10               // r10:rdx = e
        shrdq   $24, %r10, %rdx         // e >> 24
        mulxq   %rax, %rax, %rax        // c = hi((e >> 24) y)
        shrq    $39, %rax               // CF = bit 38 of c
        adcq    %r8, %rax               // F
        retq

/* da da_half(da x): x / 2, x in rdi, result in rax, see dec-alpha.c:
   da_mul_int64's decoding, then both candidates, 5 sd at exp - 1 and
   sd / 2 at exp, one chosen by a compare of sd, without a branch,
   and da_wrap's .Lwrap, as exp cannot grow. The second candidate is
   floor((2 sd + (sd & 2)) / 4), sd / 2 plus a half when bit 1 of sd
   is set, when the integer below sd / 2 is odd: that half takes a
   tie up to the even integer above. */
        .globl  da_half
        .type   da_half, @function
da_half:
        endbr64
        movq    %rdi, %rax              // x
        movq    .Ldecade_lo(%rip), %r8
        btrq    $63, %rdi               // posx
        movq    %rdi, %rsi
        subq    %r8, %rsi
        cmovbq  %rdi, %rsi
        // rsi = posx - DECADE_LO, or posx below DECADE_LO
        leaq    -1(%r8,%r8), %r9        // 2 DECADE_LO - 1
        shrq    $55, %rsi
        // rsi = exp, 255 for a NaN or an infinity, ZF = exp is 0
        rorxq   $9, %rsi, %r10          // exp << 55
        cmovzq  %r10, %r9
        // r9 = the bound of the first candidate, 0 at exp 0
        subq    %r10, %rdi
        // rdi = sd
        cmpb    $255, %sil
        je      .Lneg_ret               // x, in rax
        movl    %eax, %edx
        andl    $2, %edx                // sd & 2
        leaq    (%rdx,%rdi,2), %r11
        shrq    $2, %r11
        // r11 = sd / 2, ties to even
        cqto
        shlq    $63, %rdx               // the sign of x
        cmpq    %r9, %rdi
        // CF = sd below the bound; the lea keeps it
        leaq    (%rdi,%rdi,4), %rdi     // 5 sd
        cmovncq %r11, %rdi
        sbbl    $0, %esi
        // rdi = sd of the result, esi = its exp
        jmp     .Lwrap                  // (sd, exp, sign)

/* da da_neg(da x): x with its sign bit flipped, x in rdi, result in
   rax */
        .globl  da_neg
        .type   da_neg, @function
da_neg:
        endbr64
        movq    %rdi, %rax
        btcq    $63, %rax
.Lneg_ret:
        // also the exit of da_twice, da_half, da_up_40ths and
        // da_down_360ths for x infinite or NaN, rax = x
        retq

/* da da_twice(da x): 2x, x in rdi, result in rax, see dec-alpha.c:
   da_mul_int64's decoding on 2 posx, as in da_quantize, which gives 2
   sd, then both candidates, 2 sd clamped to DECADE_HI at exp and
   floor((2 sd + 4) / 10) at exp + 1, one chosen by a compare of 2 sd
   + 4, without a branch, and da_wrap. x stays in rax, for the sign
   and for the exit of an infinity or a NaN, da_neg's retq */
        .globl  da_twice
        .type   da_twice, @function
da_twice:
        endbr64
        movq    %rdi, %rax              // x
        movabsq $2 * DECADE_LO, %r8
        addq    %rdi, %rdi
        // rdi = 2 posx, the sign shifted out
        movq    %rdi, %rsi
        subq    %r8, %rsi
        cmovbq  %rdi, %rsi
        // rsi = 2 (posx - DECADE_LO), or 2 posx below DECADE_LO
        shrq    $56, %rsi
        // rsi = exp, 255 for a NaN or an infinity
        rorxq   $8, %rsi, %r10          // exp << 56
        subq    %r10, %rdi
        // rdi = 2 sd, DECADE_LO cancelling
        cmpb    $255, %sil
        je      .Lneg_ret               // x, in rax
        movabsq $0x199999999999999a, %rdx
        leaq    4(%rdi), %rcx
        mulxq   %rcx, %r9, %r11
        // r11 = floor((2 sd + 4) / 10), the high half of the product
        // by 2^64 / 10 + 2/5, with no shift: for n = 10q + r, r up to
        // 9, n (2^64 / 10 + 2/5) / 2^64 is q + r/10 + (2/5) n / 2^64,
        // below q + 1 for n below 2^62, as 2 sd + 4 is
        leaq    (%r8,%r8,4), %r9        // 10 DECADE_LO = DECADE_HI + 8
        cqto
        leaq    -8(%r9), %r10           // DECADE_HI
        shlq    $63, %rdx               // the sign of x
        cmpq    %r10, %rdi
        cmovaq  %r10, %rdi
        // rdi = min(2 sd, DECADE_HI)
        cmpq    %rcx, %r9
        // CF = 2 sd > DECADE_HI + 4, past the midpoint of the gap
        cmovcq  %r11, %rdi
        adcl    $0, %esi
        // rdi = sd rounded, esi = its exp
        jmp     da_wrap                 // (sd, exp, sign)

/* da da_up_40ths(da x, int w): x w / 40, and da da_down_360ths(da x,
   int w): x w / 360, x in rdi, w in esi, result in rax, see
   da_mul_parts in dec-alpha.c. One body, .Lmul_parts, with d = 400
   and up = 1 for the first, d = 360 and up = 0 for the second:
   da_half's decoding, then p = sd w or 10 p, chosen by a compare of
   p, without a branch, and p / d rounded, for da_wrap.

   No division: C = floor(2^72 / d) and t = p C 2^-72 is p / d less E
   / d, E being p (2^72 mod d) 2^-72, at most 0.42 for d = 360 and
   0.33 for d = 400, as p is at most d (DECADE_HI + 4). The integer
   part of the sum is p / d rounded to nearest, ties to even:
   - t + 1/2 when the integer part of t is even: E takes a tie below
     the next integer, and leaves above it a p that is 1 or more above
     the tie;
   - t + 1/2 + 1 / 2d when it is odd: 1/2 is more than E, which takes
     a tie up, and less than 1, which leaves a p 1 or more below the
     tie where it is.
   When d divides p, E may take the integer part of t one below p / d,
   and either sum has p / d as its integer part. For other d, E can be
   above 1/2, as for d = 420 and d = 460. */
        .globl  da_up_40ths
        .type   da_up_40ths, @function
da_up_40ths:
        endbr64
        movabsq $0xa3d70a3d70a3d70a, %rdx       // C = 2^72 / 400
        movabsq $40 * (DECADE_HI + 4) + 1, %r9
        movl    $1, %ecx                // up
        jmp     .Lmul_parts

        .globl  da_down_360ths
        .type   da_down_360ths, @function
da_down_360ths:
        endbr64
        movabsq $0xb60b60b60b60b60b, %rdx       // C = 2^72 / 360
        movabsq $36 * (DECADE_HI + 4) + 1, %r9
        xorl    %ecx, %ecx              // up
.Lmul_parts:
        // r9 = the bound of the p to multiply by 10
        movq    %rdi, %rax              // x
        movl    %esi, %r11d             // w
        movq    .Ldecade_lo(%rip), %r8
        btrq    $63, %rdi               // posx
        movq    %rdi, %rsi
        subq    %r8, %rsi
        cmovbq  %rdi, %rsi
        // rsi = posx - DECADE_LO, or posx below DECADE_LO
        shrq    $55, %rsi
        // rsi = exp, 255 for a NaN or an infinity
        rorxq   $9, %rsi, %r10          // exp << 55
        subq    %r10, %rdi
        // rdi = sd
        cmpb    $255, %sil
        je      .Lneg_ret               // x, in rax
        addl    %ecx, %esi
        // esi = the exp of p / d
        cmovzq  %rsi, %r9
        // r9 = the bound, 0 at exp 0
        imulq   %r11, %rdi              // p
        leaq    (%rdi,%rdi,4), %r10
        addq    %r10, %r10
        // r10 = 10 p modulo 2^64, exact for a p below the bound
        cmpq    %r9, %rdi
        // CF = p below the bound; the cmov keeps it
        cmovcq  %r10, %rdi
        sbbl    $0, %esi
        // rdi = p, esi = the exp of p / d
        mulxq   %rdi, %r10, %rdi
        // rdi:r10 = t 2^72, the integer part of t starting at bit 8 of
        // rdi
        shrq    %rdx                    // C / 2 = 2^72 / 2d
        xorl    %ecx, %ecx
        btl     $8, %edi
        cmovcq  %rdx, %rcx              // C / 2 when odd, or 0
        addq    %rcx, %r10
        adcq    $128, %rdi              // 128 for 1/2
        shrq    $8, %rdi
        // rdi = q, p / d rounded
        cqto
        shlq    $63, %rdx               // the sign of x
        movabsq $DECADE_HI, %r8
        cmpq    %r8, %rdi
        jbe     da_wrap                 // (sd, exp, sign)
        // q is in the hole above DECADE_HI, and DECADE_HI + 4 at most:
        // it rounds to DECADE_HI, from which only its low byte differs
        movb    $DECADE_HI & 255, %dil
        jmp     da_wrap

/* void da_acc_times5(da_acc *r) and void da_acc_half(da_acc *r): *r
   times 5 and *r / 2, r in rdi, see acc.c, whose layout this
   follows: m at 0 and 8, ex at 16, with the sign at bit 63, f in bits
   1 to 30 and s at bit 0, bits 31 to 62 being zero unless ex is an
   infinity or a NaN, which has bit 62 set. One body, .Lacc_scale,
   takes the ex of the product, 5 m at f: that of *r, and 2 below for
   da_acc_half, f - 1. At f = 0 the borrow runs up to the sign and
   sets bit 62, which the addition of 2 on the other side, m / 2 at
   f + 1, undoes: bit 62 or s set forbids the product, in one test,
   and .Lacc_slow then tells the infinities and NaNs by the ex still
   in memory, any payload plus 2 being no evidence. An even m falls
   through into the shift, and an odd one is multiplied by two mulx,
   the high word of the second with the carry of the first telling
   whether 5 m fits, with no constant: it rarely does not, and m is
   then shifted. Three words are written on either side, each as a
   whole, for the loads of the next operation. */
        .globl  da_acc_times5
        .type   da_acc_times5, @function
da_acc_times5:
        endbr64
        movq    16(%rdi), %rax          // ex
        jmp     .Lacc_scale

        .globl  da_acc_half
        .type   da_acc_half, @function
da_acc_half:
        endbr64
        movq    16(%rdi), %rax
        subq    $2, %rax
        // ex at f - 1, or bits 1 to 62 set and the sign flipped
.Lacc_scale:
        movq    (%rdi), %rsi
        movq    8(%rdi), %rcx           // m in rcx:rsi
        rorxq   $62, %rax, %rdx
        testb   $5, %dl
        jnz     .Lacc_slow              // bit 62 or s
        testb   $1, %sil
        jnz     .Lacc_odd
.Lacc_shift:
        addq    $2, %rax                // ex at f + 1
        testl   %eax, %eax
        js      .Lacc_cap               // f + 1 = 2^30
        movl    %esi, %edx
        andl    $1, %edx
        orq     %rdx, %rax              // s | the bit dropped
        shrdq   $1, %rcx, %rsi
        shrq    %rcx
        movq    %rsi, (%rdi)
        movq    %rcx, 8(%rdi)
        movq    %rax, 16(%rdi)
        retq
.Lacc_odd:
        // m odd and exact, f a field
        movl    $5, %edx
        mulxq   %rsi, %r8, %r9
        mulxq   %rcx, %r10, %r11
        addq    %r9, %r10
        adcq    $0, %r11
        // 5 m in r11:r10:r8, ZF = it fits in r10:r8
        jnz     .Lacc_shift
        movq    %r8, (%rdi)
        movq    %r10, 8(%rdi)
        movq    %rax, 16(%rdi)
        retq
.Lacc_slow:
        // an infinity or a NaN, unchanged, or an inexact m or f - 1
        // below 0, shifted
        testb   $0x40, 23(%rdi)         // bit 62 of the ex of *r
        jz      .Lacc_shift
        retq
.Lacc_cap:
        // da_acc_times5 only, eax = 2^31 | s: E + 1 overflows to an
        // infinity of the sign of *r, but for an exact zero, unchanged
        leal    (%rax,%rax), %edx       // 2 s
        orq     %rsi, %rdx
        orq     %rcx, %rdx
        jz      .Lacc_ret
        orq     $1, %rax
        orq     .Linf_m1(%rip), %rax
        // INFINITY | sign, 2^31 being a bit of INFINITY - 1
        movq    %rax, 16(%rdi)
.Lacc_ret:
        retq

/* da da_sub(da x, da y): x + -y, a NaN y being passed unchanged;
   falls through into da_add */
        .globl  da_sub
        .type   da_sub, @function
da_sub:
        endbr64
        // doubling y drops its sign: y is NaN iff 2y > 2 INFINITY
        leaq    (%rsi,%rsi), %rcx
        movq    %rsi, %rax
        movabsq $2 * INFINITY, %rdx
        btcq    $63, %rax               // -y
        cmpq    %rcx, %rdx
        cmovaeq %rax, %rsi              // y not NaN: -y
        // falls through into da_add

/* da da_add(da x, da y): x in rdi, y in rsi, result in rax */
        .globl  da_add
        .type   da_add, @function
da_add:
        endbr64
.Ladd:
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
        // r11 = lp.exp, rsi = sp.exp: (r - DECADE_LO) >> 55, or r >> 55
        // = 0 below DECADE_LO. lp.exp = 255: x or y is NaN or infinite.
        movq    .Ldecade_lo(%rip), %r8
        movq    %rax, %r11
        subq    %r8, %r11
        cmovbq  %rax, %r11
        shrq    $55, %r11
        cmpb    $255, %r11b
        je      .Ladd_not_finite
        movq    %rcx, %rsi
        subq    %r8, %rsi
        cmovbq  %rcx, %rsi
        shrq    $55, %rsi
        // rdx = d, rdi = j0 = d + t. l + s or l - s will be in decade
        // j0 or the one above, unless the signs are opposite and d <= 1,
        // where it can be in any decade below j0 + 1.
        movl    %r11d, %edx
        subl    %esi, %edx
        leaq    (%rdx,%r10), %rdi
        cmpl    $16, %edi
        jg      .Ladd_signed                // s cannot change l
        // rax = lp.sd, rcx = sp.sd ^ t: sd = r - (exp << 55); esi =
        // sp.exp stays, to which j will be added, and which is
        // .Ladd_cancel's exp
        shlq    $55, %r11
        subq    %r11, %rax
        rorxq   $9, %rsi, %r11
        subq    %r11, %rcx
        xorq    %r10, %rcx
        // rdx:rax = m = lp.sd * 10^d + sp.sd, - sp.sd for t = -1: the
        // 128-bit sp.sd ^ t plus a carry in of -t
        leaq    .Lpowers(%rip), %r11
        mulq    (%r11,%rdx,8)
        btq     %r10, %r10
        // CF = -t: bit 63 of t for t = -1, bit 0 for t = 0
        adcq    %rcx, %rax
        adcq    %r10, %rdx
        // cancellation: m < DECADE_LO, which takes opposite signs and
        // d <= 1, i.e. j0 + t < 0, where m < 2^64; m is at least
        // 10 DECADE_LO for d >= 2
        leaq    (%rdi,%r10), %rcx
        sarq    $63, %rcx
        andq    %r8, %rcx
        cmpq    %rcx, %rax
        jb      .Ladd_cancel
        // edi = j = j0 + bump, bump = m >= DECADE_LO * 10^(j0+1);
        // m stays in rdx:rax for the division, r10 = its high half
        movq    %rdx, %r10
        movq    %r8, %rdx
        mulxq   8(%r11,%rdi,8), %rcx, %rdx
        cmpq    %rcx, %rax
        movq    %r10, %rcx
        sbbq    %rdx, %rcx
        sbbl    $-1, %edi
        // esi = exp = sp.exp + j; rax = sd, rdx = rem, p = 10^j
        addl    %edi, %esi
        movq    (%r11,%rdi,8), %rdi
        movq    %r10, %rdx
        divq    %rdi
        movabsq $DECADE_HI - 1, %r11
        cmpq    %r11, %rax
        ja      .Ladd_top
        // ties to even: sd += 2 * rem + (sd & 1) > p, in 64 bits
        // since rem < p <= 10^17
        btl     $0, %eax
        adcq    %rdx, %rdx
        cmpq    %rdx, %rdi
        adcq    $0, %rax
.Ladd_wrap:
        // WRAP(sd, exp) = DECADE_LO + (sd - DECADE_LO | exp << 55) is
        // sd + (exp << 55), sd - DECADE_LO < 2^55 sharing no bit with
        // exp << 55, or exp being 0 below the decade. The sign, bit 63,
        // is added too. exp is at most 255, lp.exp + 1, l + s being
        // below 2 l: its low byte is all of it.
        cmpb    $255, %sil
        je      .Ladd_overflow
        shlq    $55, %rsi
        addq    %r9, %rsi
        addq    %rsi, %rax
        retq

.Ladd_top:
        // top of the decade: DECADE_HI, or DECADE_LO of the next one
        // rax = sd, rdx = rem, as in da_round's .Ltop
        negq    %rdx                    // CF = rem != 0
        leaq    5(%r11), %rdx           // DECADE_HI + 4
        sbbq    %rax, %rdx
        // CF = sd + (rem != 0) > DECADE_HI + 4
        leaq    1(%r11), %rax
        cmovbq  %r8, %rax
        adcl    $0, %esi
        jmp     .Ladd_wrap
.Ladd_overflow:
        // exp = 255: (exp << 55) + DECADE_LO is INFINITY
        shlq    $55, %rsi
        leaq    (%rsi,%r8), %rax
.Ladd_signed:
        // also s cannot change l: l with its sign
        addq    %r9, %rax
        retq

/* int da_to_string(char buf[DA_STRING_SIZE], da d): buf in rdi, d in
   rsi, length in eax, as in dec-alpha.c, written for size alone. The
   digits, without trailing zeros, go below rsp, in the red zone, and
   are printed with stosb and lodsb at the positions j of their
   values, d.ddd being printed as 0 positions, then an exponent. */
        .globl  da_to_string
        .type   da_to_string, @function
da_to_string:
        endbr64
        leaq    1(%rdi), %r9            // buf + 1, for the length
        movb    $'-', (%rdi)
        btrq    $63, %rsi
        adcq    $0, %rdi                // the '-' stays if negative
        movq    %rsi, %rax
        subq    .Ldecade_lo(%rip), %rax // CF = |d| < DECADE_LO
        movl    $-142, %ecx             // k: the value is sd 10^k
        jc      .Lstring_sd
        movq    %rax, %rdx
        shrq    $55, %rdx               // the exponent
        addl    %edx, %ecx
        shlq    $55, %rdx
        subq    %rdx, %rsi              // sd, DECADE_LO cancelling
        cmpl    $255 - 142, %ecx
        je      .Lstring_infnan
.Lstring_sd:
        movq    %rsi, %rax              // sd
        pushq   $10
        .cfi_def_cfa_offset 16
        popq    %r8
        .cfi_def_cfa_offset 8
        movq    %rsp, %rsi
        testq   %rax, %rax
        jnz     .Lstring_digit
        orl     $-1, %ecx
        // zero, of which .Lstring_digit's loop drops one 0 and
        // raises k to 0, printing as 0
.Lstring_digit:
        xorl    %edx, %edx
        divq    %r8
        cmpl    %esp, %esi              // rsi in the red zone: 32 bits
        jne     .Lstring_store
        testl   %edx, %edx
        jnz     .Lstring_store
        incl    %ecx                    // a trailing 0, dropped
        jmp     .Lstring_next
.Lstring_store:
        addb    $'0', %dl
        decq    %rsi
        movb    %dl, (%rsi)
.Lstring_next:
        testq   %rax, %rax
        jnz     .Lstring_digit
        // the digits are from rsi to rsp, the last at position k
        movl    %esp, %edx
        subl    %esi, %edx
        leal    -1(%rdx,%rcx), %edx
        // edx = x, the position of the first digit. The C prints in
        // positional notation for k >= 0 and x < 17, or k < 0 and
        // x >= -4, that is for x from -4 to 16, as k >= 0 implies
        // x >= 0, and k < 0 x < 16, the digits being 17 at most;
        // d.ddd with an exponent, otherwise, is printed as the
        // digits at positions 0 down to k - x, x then being 0
        xorl    %r10d, %r10d
        leal    4(%rdx), %eax
        cmpl    $21, %eax
        jb      .Lstring_lead_zero
        movl    %edx, %r10d             // x, the exponent to print
        subl    %edx, %ecx
        xorl    %edx, %edx
.Lstring_lead_zero:
        testl   %edx, %edx
        jns     .Lstring_position
        decq    %rsi
        movb    $'0', (%rsi)
        incl    %edx
        jmp     .Lstring_lead_zero
.Lstring_infnan:
        shlq    $9, %rax                // ZF = infinite
        movl    $0x666e69, %eax         // "inf"
        jz      .Lstring_infnan_store
        movl    $0x4e614e, %eax         // "NaN"
.Lstring_infnan_store:
        stosl
        jmp     .Lstring_length
        // x >= 0 now, the 0s above the first digit of a fraction
        // below 1 added to the digits: the positions from x down to
        // 0, then down to k, with the point between 0 and -1, each
        // printing the next digit, or a 0 once there is none left,
        // the trailing 0s of an integer
.Lstring_position:
        cmpl    $-1, %edx
        jne     .Lstring_char
        movb    $'.', %al
        stosb
.Lstring_char:
        movb    $'0', %al
        cmpl    %esp, %esi
        je      .Lstring_put
        lodsb
.Lstring_put:
        stosb
        decl    %edx
        cmpl    %ecx, %edx
        jge     .Lstring_position
        testl   %edx, %edx
        jns     .Lstring_position
        movl    $0x2b45, %eax           // "E+"
        testl   %r10d, %r10d
        jz      .Lstring_end
        jns     .Lstring_exp
        movb    $'-', %ah
        negl    %r10d
.Lstring_exp:
        stosw
        movl    %r10d, %eax
        divb    %r8b
        // al = |x| / 10, ah = |x| % 10, |x| being 142 at most
        cmpb    $10, %al
        jb      .Lstring_exp_digits
        movb    $'1', (%rdi)
        incq    %rdi
        subb    $10, %al
.Lstring_exp_digits:
        addw    $0x3030, %ax
        stosw
.Lstring_end:
        xorl    %eax, %eax
        stosb
.Lstring_length:
        movl    %edi, %eax
        subl    %r9d, %eax
        retq

/* da strtoda(const char *nptr, char **endptr): nptr in rdi, endptr in
   rsi, result in rax, as in dec-alpha.c, written for size alone: the
   other functions of this file are written for speed. The digits go
   to da_round_wide, which it jumps to, as 10 m + sticky at the
   decimal exponent scale + 141. */
        .globl  strtoda
        .type   strtoda, @function
strtoda:
        endbr64
        xchgq   %rsi, %rdi
        // rsi = nptr, the cursor of lodsb, rdi = endptr
        testq   %rdi, %rdi
        jnz     .Lstrto_endptr
        leaq    -8(%rsp), %rdi
        // a null endptr points to a slot of the red zone instead,
        // which the stores below write and nothing reads, so that
        // they need no test; .Lstrto_match's return address goes
        // there too
.Lstrto_endptr:
        movq    %rsi, (%rdi)            // nptr, for no digits
.Lstrto_space:
        lodsb
        cmpb    $' ', %al
        je      .Lstrto_space
        subb    $9, %al
        cmpb    $5, %al
        jb      .Lstrto_space
        // rsi is past the first character c that is not a space, al
        // = c - 9
        subb    $'+' - 9, %al
        testb   $0xfd, %al
        jz      .Lstrto_sign
        // c is not a sign, which is then + and c is not consumed
        decq    %rsi
        xorl    %eax, %eax
.Lstrto_sign:
        shlq    $62, %rax
        // al was 0 for '+', 2 for '-': rax = the sign
        xchgq   %rax, %r8
        movabsq $0x7974696e69666e69, %rdx    // the string "infinity"
        call    .Lstrto_match
        // from here on, bits 8 to 63 of rax are 0: .Lstrto_match
        // returns a count, and lodsb writes al alone
        cmpb    $3, %al
        jb      .Lstrto_nan
        cmpb    $8, %al
        je      .Lstrto_inf
        movb    $3, %al                 // "inf" alone
.Lstrto_inf:
        addq    %rax, %rsi              // CF = 0
.Lstrto_special:
        // rsi = endptr, CF = NaN
        movq    %rsi, (%rdi)
.Lstrto_special_value:
        leaq    1(%r8), %rax            // sign + 1, CF kept
        adcq    .Linf_m1(%rip), %rax    // INFINITY or NaN, signed
        retq
.Lstrto_nan:
        movl    $0x6e616e, %edx         // "nan"
        call    .Lstrto_match           // ZF = all of it matched
        jnz     .Lstrto_number
        addq    %rax, %rsi
        movq    %rsi, (%rdi)            // the endptr unless ) closes
        lodsb
        cmpb    $'(', %al
        jne     .Lstrto_nan_end
.Lstrto_nan_payload:
        lodsb
        leal    -'0'(%rax), %edx
        cmpl    $10, %edx
        jb      .Lstrto_nan_payload
        cmpb    $'_', %al
        je      .Lstrto_nan_payload
        cmpb    $')', %al
        je      .Lstrto_nan_close
        orb     $0x20, %al
        subb    $'a', %al
        cmpb    $26, %al
        jb      .Lstrto_nan_payload     // a letter
.Lstrto_nan_end:
        stc
        jmp     .Lstrto_special_value
.Lstrto_sticky:
        orl     %eax, %r10d             // sticky
        incq    %rcx
        jmp     .Lstrto_scale
.Lstrto_point:
        cmpb    $'.' - '0', %al
        jne     .Lstrto_digits_end
        xorl    $1, %r9d
        jnz     .Lstrto_digit           // the first point
.Lstrto_digits_end:
        testl   %r10d, %r10d
        jnz     .Lstrto_seen
        xchgl   %eax, %edx              // no digits: +0, m being 0
        retq
.Lstrto_nan_close:
        // rsi is past the )
        stc
        jmp     .Lstrto_special

.Lstrto_number:
        // the value is m 10^scale, plus sticky as in the C, and m
        // takes digits while 10 m fits in 63 bits: it stops at 18
        // digits or 19, enough for the rounding, as m has at least
        // 18 when it stops, the C's 19 not being needed
        xorl    %edx, %edx              // m
        xorl    %ecx, %ecx              // scale
        xorl    %r9d, %r9d              // frac
        xorl    %r10d, %r10d
        // r10 = sticky in bits 0 to 3, the or of the digits dropped,
        // and seen in bits 7 to 31
.Lstrto_digit:
        lodsb
        subb    $'0', %al
        cmpb    $9, %al
        ja      .Lstrto_point
        orl     $-128, %r10d            // seen
        imulq   $10, %rdx, %r11
        jo      .Lstrto_sticky
        leaq    (%r11,%rax), %rdx
.Lstrto_scale:
        subq    %r9, %rcx
        jmp     .Lstrto_digit
.Lstrto_seen:
        leaq    -1(%rsi), %r9
        movq    %r9, (%rdi)
        // r9 = the character that stopped the digits, at which the
        // exponent starts if any
        orb     $0x20, %al
        cmpb    $'e' - '0', %al
        jne     .Lstrto_round
        lodsb
        subb    $'+', %al
        testb   $0xfd, %al
        jz      .Lstrto_exp
        decq    %rsi                    // not a sign
.Lstrto_exp:
        xorl    %r11d, %r11d            // e
.Lstrto_exp_digit:
        lodsb
        subb    $'0', %al
        cmpb    $9, %al
        ja      .Lstrto_exp_end
        movq    %rsi, (%rdi)
        cmpq    .Lpowers + 17 * 8(%rip), %r11
        jae     .Lstrto_exp_digit
        imulq   $10, %r11, %r11
        addq    %rax, %r11
        jmp     .Lstrto_exp_digit

/* da da_scaledown(da x, int k): x 10^k, x in rdi, k in esi, from -255
   to 0, result in rax, rounded once, ties to even. As in da_scaleup,
   a normal x with a normal result is x + (k << 55), k << 55 being
   k 2^55 modulo 2^64 from the low 9 bits of k. The other x finite and
   not zero, whose posx is below DECADE_LO + |k| 2^55, are subnormal,
   or have an exp + k below 0: .Lscale_wide rounds them, and for k
   = 0 the least normal x, which it keeps exact. posx - 1, compared
   with that bound minus 1, is the most for zero, which joins
   infinities and NaN above INFINITY - 1, where the cmov keeps x. */
        .globl  da_scaledown
        .type   da_scaledown, @function
da_scaledown:
        endbr64
        movq    .Ldecade_lo(%rip), %r8
        movq    %rdi, %rax              // x
        btrq    $63, %rdi               // posx
        shlq    $55, %rsi               // k << 55
        // CF = bit 9 of k: 1 for k < 0, 0 for k = 0
        leaq    -1(%rdi), %rcx          // posx - 1, 2^64 - 1 for zero
        sbbq    %rsi, %r8
        // r8 = DECADE_LO - 1 + |k| 2^55, the bound minus 1, or
        // DECADE_LO for k = 0, which takes the least normal x too; at
        // k = -255, INFINITY - 1, which an infinity's posx - 1 is not
        // below
        leaq    (%rax,%rsi), %rdx       // x + (k << 55)
        cmpq    %r8, %rcx
        jb      .Lscale_wide
        cmpq    .Linf_m1(%rip), %rcx
        cmovbq  %rdx, %rax
        // rax = x + (k << 55), or x for zero, infinite or NaN
        retq
.Lstrto_exp_end:
        cmpb    $'-', 1(%r9)
        jne     .Lstrto_exp_add
        negq    %r11
.Lstrto_exp_add:
        addq    %r11, %rcx
.Lstrto_round:
        // beyond these bounds, the result is infinite or zero
        // whatever m is
        movl    $300, %edi
        cmpq    %rdi, %rcx
        cmovgq  %rdi, %rcx
        negq    %rdi
        cmpq    %rdi, %rcx
        cmovlq  %rdi, %rcx
        pushq   $10
        .cfi_def_cfa_offset 16
        popq    %rdi
        .cfi_def_cfa_offset 8
        mulxq   %rdi, %rdi, %rsi
        leal    141(%rcx), %edx
        addb    $0x7f, %r10b            // CF = sticky != 0
        adcq    $0, %rdi
        // rsi:rdi = 10 m + sticky, 10 m being even
        jmp     .Lround_wide_r8         // (10 m + sticky, exp, sign)

/* da da_scaleup(da x, int k): x 10^k, x in rdi, k in esi, from 0 to
   254, result in rax. A normal x with a normal result keeps its
   significand: the result is x + (k << 55), the representation's
   exponent field holding exp + k. posx + 2^55
   - DECADE_LO is (exp + 1) << 55 | (sd - DECADE_LO), and k << 55
   added to it sets the sign bit for an exp + k of 255 or more: an
   overflow, which .Lscale_wide rounds to infinity, or x infinite or
   NaN, returned as it is. posx - 1 is below DECADE_LO for a
   subnormal x other than zero, which .Lscale_wide normalises, and
   for the least normal one, which it keeps exact, and is -1 for
   zero, the only value below it as signed, for which the cmov keeps
   x. */
        .globl  da_scaleup
        .type   da_scaleup, @function
da_scaleup:
        endbr64
        movq    .Ldecade_lo(%rip), %r10
        movq    %rdi, %rax              // x
        btrq    $63, %rdi               // posx
        shlq    $55, %rsi               // k << 55
        leaq    -7(%rdi,%r10,8), %rcx
        // rcx = posx + 2^55 - DECADE_LO, 2^55 being 9 DECADE_LO - 7
        leaq    (%rax,%rsi), %rdx       // x + (k << 55)
        addq    %rsi, %rcx
        js      .Lscaleup_big           // exp + k is 255 or more
        leaq    -1(%rdi), %rcx
        cmpq    %r10, %rcx
        jb      .Lscale_wide            // 0 < posx <= DECADE_LO
        cmovgeq %rdx, %rax
        // rax = x + (k << 55), or x for zero
        retq

/* The rounding of da_scaleup and da_scaledown, not a function,
   reached by a jump with x, finite and not zero, in rax, posx in rdi
   and k << 55 in rsi, k being from -255 to 254: da_round_wide rounds
   sd at exp + k, normalising a subnormal x, and gives zero, a
   subnormal or infinity where exp + k is out of range. */
.Lscale_wide:
        movq    %rax, %r8
        xorq    %rdi, %r8               // the sign of x, for da_round
        movq    %rdi, %rdx
        subq    .Ldecade_lo(%rip), %rdx
        cmovbq  %rdi, %rdx
        // rdx = posx - DECADE_LO, or posx below DECADE_LO
        shrq    $55, %rdx               // exp
        rorxq   $9, %rdx, %rcx          // exp << 55
        subq    %rcx, %rdi              // sd
        sarq    $55, %rsi               // k
        addl    %esi, %edx              // exp + k
        xorl    %esi, %esi              // the high half of m
        jmp     .Lround_wide_r8         // (sd, exp + k, sign)

.Lscaleup_big:
        // x is infinite or NaN, or its result overflows
        subq    %rsi, %rcx
        // SF = posx + 2^55 - DECADE_LO is 2^63 or more: x infinite
        // or NaN
        jns     .Lscale_wide
        retq                            // x, in rax

.Lof_exp_wide:
        // da_of_uint64_and_exp's exp, in esi with the sign in rdx, is
        // not one of the representation: da_round_wide rounds to a
        // subnormal or zero, or scales m up.
        movq    %rdx, %rcx              // sign
        movl    %esi, %edx              // exp
        xorl    %esi, %esi              // the high half of m
        // falls through into da_round_wide

/* da da_round_wide(ulll m, int exp, uint64_t sign): m * 10^(exp-142)
   rounded to the nearest da, ties to even, infinite or zero when out
   of range, for any m and any exp from -2^30 to 2^30, m in rsi:rdi,
   exp in edx, sign in rcx. An m at most DECADE_HI is exact at an
   exp of the representation, which .Lnarrow settles; .Lwide_exp
   takes the other exps. A larger m is rounded by da_round, entered
   past its moves, at the decade j' of m, from 0 to 19, unless the
   result is subnormal or zero, which .Lclamp settles; .Lwide_top
   takes the m of 116 bits or more, in decades 19 to 22. */
        .globl  da_round_wide
        .type   da_round_wide, @function
da_round_wide:
        endbr64
.Lround_wide:
        movq    %rcx, %r8               // sign, da_round's fifth argument
.Lround_wide_r8:
        // also the entry of da_mul_int64, da_mul_prepared, strtoda
        // and da_fma, with the sign in r8
        movabsq $DECADE_HI, %r10
.Lround_wide_hi:
        xorl    %eax, %eax
        cmpq    %rdi, %r10
        sbbq    %rsi, %rax
        // CF = 0 - hi - (lo > DECADE_HI) borrows, that is m > DECADE_HI
        jae     .Lwide_small
        // the decade of m is j or j + 1, j that of the least m of its
        // bit width w, 2^(w-1): floor((w-1) log10(2) - log10(DECADE_LO)),
        // that is floor((1233 w - 65140.4) / 4096) within 2^-12, and
        // (1233 (w-1) - 63908) >> 12 for every width up to 128
        bsrq    %rdi, %rcx
        bsrq    %rsi, %rax
        leal    64(%rax), %eax
        cmovnzl %eax, %ecx
        // ecx = w - 1, from 55 to 127, bsr setting ZF for a zero hi,
        // and leaving rax as it was, written above from m, rather
        // than waiting for an older value
        imull   $1233, %ecx, %ecx
        subl    $63908, %ecx
        sarl    $12, %ecx
        // ecx = j, from 0 to 22, m being above DECADE_HI
        cmpl    $19, %ecx
        jae     .Lwide_top
        // j is 18 at most, and j + 1 within da_powers
        leaq    .Lpowers(%rip), %rax
        movq    (%rax,%rcx,8), %r9      // 10^j
        movl    %edx, %r11d             // exp, for .Lclamp
        addl    %edx, %ecx              // exp + j
        leaq    8(%r10), %rax           // 10 DECADE_LO
        mulq    %r9
        // rdx:rax = T = 10 DECADE_LO 10^j, the start of decade j + 1
        subq    %rdi, %rax
        sbbq    %rsi, %rdx
        // CF = T - m borrows, that is m > T: m is in decade j + 1. T
        // itself, taken as the top of decade j, gives the quotient
        // 10 DECADE_LO = DECADE_HI + 8, for which .Ltop returns the
        // same DECADE_LO of decade j + 1
        leaq    (%r9,%r9,4), %rax
        leaq    (%rax,%rax), %rax
        // rax = 10^(j+1), by leas, which leave CF
        cmovcq  %rax, %r9
        // r9 = p = 10^j', j' being the decade of m
        adcl    $0, %ecx
        // ecx = exp + j', the exponent of the result
        js      .Lclamp
        movq    %rdi, %rax
        movq    %rsi, %rdx
        movl    %ecx, %esi
        jmp     .Lround_divq            // (m, 10^j', exp + j', sign)

.Lwide_small:
        // m is at most DECADE_HI, and exact at an exp of the
        // representation; zero, which .Lnarrow would also settle at
        // such an exp, but at the cost of a small m, and .Lclamp with
        // a division at a negative one, returns the sign at once
        testq   %rdi, %rdi
        jz      .Lwide_zero
        cmpl    $254, %edx
        ja      .Lwide_exp
        movl    %edx, %esi
        movq    %r8, %rdx
        jmp     .Lnarrow

.Lclamp:
        // the result of da_round_wide is subnormal or zero: m rsi:rdi,
        // exp r11d, exp + j' ecx, negative, sign r8, r10 = DECADE_HI;
        // j' is 0 from .Lwide_exp, m being below the decade above.
        // m 10^-exp is below DECADE_LO 10^(j'+1+exp), 0.41 for
        // exp + j' below -16, rounding to zero
        cmpl    $-16, %ecx
        jl      .Lclamp_zero
        movl    %r11d, %ecx
        negl    %ecx
        // ecx = -exp, the power of ten to divide by, at most j' + 16:
        // up to 35, and 16 from .Lwide_exp
        movq    %rdi, %rax
        movq    %rsi, %rdx
        xorl    %esi, %esi              // exp 0
        cmpl    $19, %ecx
        ja      .Lsplit
.Lclamp_p:
        leaq    .Lpowers(%rip), %r9
        movq    (%r9,%rcx,8), %r9
        jmp     .Lround_divq            // (m, 10^-exp, 0, sign)

.Lwide_exp:
        // da_round_wide's m is at most DECADE_HI and its exp negative
        // or above 254
        movl    %edx, %r11d
        movl    %edx, %ecx
        testl   %edx, %edx
        js      .Lclamp
        // exp is above 254: m 10^k at exp 254 with k = min(exp, 271)
        // - 254 is the same value, or for an exp above 271 at least
        // 10^17 at 254, overflowing as m 10^(exp-142) does, from 10^129
        // on; m 10^k is below DECADE_LO 10^20, as DECADE_HI 10^17 is
        movl    $271, %eax
        cmpl    %eax, %edx
        cmovll  %edx, %eax
        leaq    .Lpowers - 254 * 8(%rip), %rdx
        movq    (%rdx,%rax,8), %rdx     // 10^k
        mulxq   %rdi, %rdi, %rsi
        movl    $254, %edx
        jmp     .Lround_wide_hi         // r10 = DECADE_HI, r8 = sign

.Lclamp_zero:
.Lwide_zero:
        // r8 = the sign on every path here
        movq    %r8, %rax               // the zero of the sign given
        retq

.Lsplit:
        // 10^-exp exceeds 64 bits: m is divided by 10^17 first, into a
        // quotient q that fits in 64 bits, m being below 10^17 2^64,
        // then by 10^(-exp-16) as m' = 10 q + (rem != 0) at exp 0.
        // That tenth keeps the remainder on the same side of the
        // midpoint, a whole number of units of q, 10^(-exp-17) being
        // even.
        divq    .Lpowers + 17 * 8(%rip)
        movq    %rdx, %r9               // rem
        leal    10(%rsi), %edx          // 10, rsi being 0
        mulq    %rdx
        negq    %r9                     // CF = rem != 0
        adcq    $0, %rax
        // no carry out: the low word of 10 q is even
        // rdx:rax = m'
        subl    $16, %ecx
        jmp     .Lclamp_p

.Lwide_top:
        // m is 2^115 or more, in decade j or j + 1, j from 19 to 22.
        // The start of decade j + 1, DECADE_LO 10^(j+1), is 1000
        // DECADE_LO 10^(j-2), j being clamped to 21: from 126 bits on,
        // m is in decade 22, above DECADE_LO 10^22, the last start
        // below 2^128
        movl    $21, %eax
        cmpl    %eax, %ecx
        cmovgl  %eax, %ecx
        movl    %edx, %r11d             // exp
        leaq    .Lpowers(%rip), %r9     // kept to the end
        movq    -16(%r9,%rcx,8), %rax   // 10^(j-2)
        leaq    8(%r10), %rdx           // 10 DECADE_LO
        imulq   $100, %rdx, %rdx
        mulq    %rdx
        // rdx:rax = T = DECADE_LO 10^(j+1)
        subq    %rdi, %rax
        sbbq    %rsi, %rdx
        // CF = m > T: m is in decade j + 1, T itself being taken as
        // the top of decade j
        adcl    $0, %ecx
        // ecx = j', the decade of m, from 19 to 22
        movl    %r11d, %eax
        negl    %eax
        leal    16(%rcx), %edx
        cmpl    %edx, %eax
        jg      .Lclamp_zero
        // m 10^exp is 0.41 units of 10^-142 or more, -exp being at
        // most j' + 16
        cmpl    %ecx, %eax
        cmovgl  %eax, %ecx
        // ecx = J = max(j', -exp), from 19 to 38, the power of ten to
        // divide by, -exp for a subnormal result
        addl    %ecx, %r11d             // exp + J, 0 for a subnormal
        cmpl    $19, %ecx
        je      .Lwide_19
        // 10^J exceeds 64 bits: m is divided by p = 10^k first,
        // k = min(J - 2, 19), into a quotient q of 65 bits at most,
        // 2^128 being below 2 p 2^64 for k = 19, and m below DECADE_LO
        // 10^21 < p 2^64 for k = 18, then by 10^(J-k) as q | (rem !=
        // 0), the round to odd of m / p: with 2 digits or more left to
        // drop, the midpoints are even multiples of the unit of q, and
        // the open interval between two multiples holds none
        leal    -2(%rcx), %eax
        movl    $19, %edx
        cmpl    %edx, %eax
        cmovgl  %edx, %eax              // k
        subl    %eax, %ecx
        movq    (%r9,%rax,8), %rax      // p
        movq    (%r9,%rcx,8), %r9       // 10^(J-k), from 10^2 to 10^19
        xchgq   %rax, %rcx              // p in rcx
        movq    %rdi, %rax
        movq    %rsi, %rdx
        subq    %rcx, %rdx
        cmovbq  %rsi, %rdx
        sbbl    %edi, %edi
        incl    %edi                    // 1 - CF
        // rdi = the 65th bit of q, the high word of m holding p once
        // at most, and rdx the high word less p if so, below p
        divq    %rcx
        negq    %rdx                    // CF = rem != 0
        sbbl    %ecx, %ecx
        andl    $1, %ecx
        orq     %rcx, %rax
        movq    %rdi, %rdx
        // rdx:rax = q | (rem != 0)
        movl    %r11d, %esi
        jmp     .Lround_divq            // (m', 10^(J-k), exp + J, sign)

.Lwide_19:
        // J = 19: m in decade 19, below DECADE_LO 10^20 < 10^19 2^64
        movq    19 * 8(%r9), %r9
        movq    %rdi, %rax
        movq    %rsi, %rdx
        movl    %r11d, %esi
        jmp     .Lround_divq            // (m, 10^19, exp + 19, sign)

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
        leaq    .Lpowers+8(%rip), %rdx
        movq    (%rdx,%rcx,8), %rdx     // 10^(1-exp)
        xorl    %ecx, %ecx              // exp 0
        jmp     da_round

.Lint64_multiple:
        // int64_of_da with x a multiple of 10^e, rax = exp and ecx =
        // d <= 0; r8 = x, rdi = pos, r11 = &da_powers
        negl    %ecx
        cmpl    $19, %ecx
        ja      .Lint64_saturate
        // rcx = -d, from 0 to 19: a significand of 1 or more times
        // 10^20 or more exceeds 2^63
        shlq    $55, %rax
        movq    %rdi, %rdx
        subq    %rax, %rdx              // sd
        mulxq   (%r11,%rcx,8), %rax, %rdx
        // rdx:rax = sd 10^-d
        btq     $63, %rax
        adcq    $0, %rdx
        jz      .Lint64_signed          // at most INT64_MAX
.Lint64_saturate:
        // INT64_MAX, or INT64_MIN for a negative x, r8 = x
        addq    %r8, %r8
        cmc                             // CF = x is not negative
        sbbq    %rax, %rax              // -1, or 0 for a negative x
        btcq    $63, %rax
        retq

.Lquantize_multiple:
        // da_quantize's x a multiple of 10^e already, r8 = x: x
        // itself, through .Lquantize_x, unless dh marks int64_of_da
        testb   %dh, %dh
        jnz     .Lint64_multiple
.Lquantize_x:
        // da_quantize's x zero, infinite or NaN, r8 = x, ZF = x is
        // infinite: x itself, unless dh marks int64_of_da; bt leaves
        // ZF for .Lint64_special
        btl     $8, %edx
        jc      .Lint64_special
.Lunderflow:
        movq    %r8, %rax               // the zero of the sign given
        retq

.Lint64_special:
        // rax = pos - 1, ZF = x is infinite
        je      .Lint64_saturate        // an infinity
        incq    %rax                    // pos: 0, the result, for zero
        movl    $3, %ecx
        rorq    %rcx                    // -INT64_MAX, for NaN
        cmovnzq %rcx, %rax
        retq

/* int64_t int64_of_da(da x, int e, int mode): x / 10^e rounded to an
   integer in the mode given, x in rdi, e in esi, mode in edx, result
   in rax: da_quantize's body, marked by dh = 1, bit 8 of edx, which
   every valid mode, from 0 to 7, leaves 0 for da_quantize's callers.
   The body reads the mode from dl only, and dh, live until the
   division, sends int64_of_da to its own tails: .Lint64_multiple
   from .Lquantize_multiple, .Lint64_special from .Lquantize_x,
   .Lint64_far from .Lquantize_far, and .Lint64_divide
   from before the division, which repeats it with the rounding of n
   rather than of m. */
        .globl  int64_of_da
        .type   int64_of_da, @function
int64_of_da:
        endbr64
        btsl    $8, %edx                // dh = 1
        jmp     .Lquantize

/* da da_quantize(da x, int e, int mode): x rounded to a multiple of
   10^e in the mode given, x in rdi, e in esi, mode in edx.
   .Lquantize_multiple and .Lquantize_x return r8: x itself, a
   multiple of 10^e already, or zero, infinite or NaN. Once r8 is
   the sign s, the zero of that sign comes from .Lquantize_zero, a
   copy of .Lunderflow. The mode gives the threshold t that rem, plus
   n & 1 for ties to even, must exceed, n and rem being the quotient
   and the remainder of the significand by p = 10^d, for one
   rounding, without a branch, in every mode. The result m, a
   multiple of 10 at the scale of x, is exact with one step at most:
   a tenth above DECADE_HI, for da_wrap, and ten times below
   DECADE_LO, for the end of .Lnarrow, which keeps it at exp 0. */
        .globl  da_quantize
        .type   da_quantize, @function
da_quantize:
        endbr64
.Lquantize:
        movq    %rdi, %r8               // x, for .Lquantize_x
        leaq    .Lpowers(%rip), %r11
        btrq    $63, %rdi               // pos
        leaq    -1(%rdi), %rax
        cmpq    OFF_INF_M1(%r11), %rax
        jae     .Lquantize_x            // zero, infinite or NaN: x
        movq    %rdi, %rax
        xorl    %r10d, %r10d
        subq    .Ldecade_lo(%rip), %rax
        cmovcq  %r10, %rax
        // rax = pos - DECADE_LO when x is normal, CF being then
        // clear, and 0 when it is subnormal
        shrq    $55, %rax               // exp, that of x
        leal    142(%rsi), %ecx
        subl    %eax, %ecx
        // ecx = d = e + 142 - exp, the number of low digits of the
        // significand that 10^e does not resolve
        jle     .Lquantize_multiple     // a multiple of 10^e already
        shrq    $63, %r8
        btl     %r8d, %edx
        adcq    $-1, %r10
        // r10 = the bit of the sign of x in mode, minus 1: 0 when a
        // directed mode rounds x away from zero, -1 otherwise
        rorq    %r8                     // s, for .Lquantize_zero
        cmpl    $16, %ecx
        ja      .Lquantize_far
        movl    %eax, %esi              // exp, da_wrap's second argument
        movq    (%r11,%rcx,8), %r9      // p = 10^d
        shlq    $55, %rax
        subq    %rax, %rdi
        // rdi = sd = pos - (exp << 55), DECADE_LO cancelling
        movzbl  %dl, %ecx               // mode, without int64_of_da's dh
        negq    %rcx
        // rcx = the bit of n that breaks ties, modulo 64: 0 for ties to
        // even, and otherwise 64 - mode, from 57 to 63, n being below
        // 2^52
        leaq    (%r9,%rcx), %r11
        shrq    $1, %r11                // (p - mode) / 2, p being even
        testb   $4, %dl
        cmovnzq %r10, %r11
        // r11 = t: p / 2 - mode to nearest, ties to even or away, 0
        // away from zero, any nonzero rem then rounding up, and
        // 2^64 - 1 towards zero, none then rounding up
        testb   %dh, %dh
        jnz     .Lint64_divide
        leaq    (%rdi,%r9), %r10        // sd + p
        movq    %rdi, %rax
        xorl    %edx, %edx
        divq    %r9
        // rax = n = sd / p, rdx = rem
        subq    %rdx, %rdi              // n p
        subq    %rdx, %r10              // (n + 1) p
        btq     %rcx, %rax
        sbbq    %rdx, %r11
        // CF = t - rem - (n & 1, or 0) borrows: rem + (n & 1) above
        // p / 2 for ties to even, rem at least p / 2 for ties away,
        // rem nonzero away from zero
        cmovcq  %r10, %rdi
        // rdi = m, rounded
        testq   %rdi, %rdi
        jz      .Lquantize_zero         // the zero of the sign s
        movq    .Ldecade_lo(%rip), %r9
        imulq   $10, %r9, %r10
        cmpq    %r10, %rdi
        jae     .Lquantize_tenth        // m, a multiple of 10, above
                                        // DECADE_HI = 10 DECADE_LO - 8
        // m is from 1 to DECADE_HI, at an exp below 255: in the
        // decade, it goes to .Lwrap with no overflow, and below,
        // at most ten times short of it as x is normal, or at exp 0,
        // to .Lnarrow past its scaling by 10^k, k being 0
        movq    %r8, %rdx               // sign
        cmpq    %r9, %rdi
        jae     .Lwrap
        xorl    %eax, %eax              // k
        xorl    %ecx, %ecx
        jmp     .Lnarrow_k

.Lquantize_far:
        // d > 16: sd, below 5 10^16, is below 10^e / 2. The result is
        // the zero of the sign s, or in a directed mode that rounds x
        // away from zero 10^e, 10^16 at exp e + 126, at least 1
        andnl   %edx, %r10d, %eax       // mode, or 0 unless r10 is 0
        testb   %dh, %dh
        jnz     .Lint64_far
        testb   $4, %al
        jz      .Lquantize_zero
        movq    .Lpowers + 16 * 8(%rip), %rdi   // 10^16
        addl    $126, %esi
        jmp     .Lquantize_wrap

.Lint64_divide:
        // int64_of_da, 1 <= d <= 16: the division and the threshold of
        // da_quantize, rounding n
        movq    %rdi, %rax
        xorl    %edx, %edx
        divq    %r9
        btq     %rcx, %rax
        sbbq    %rdx, %r11
        adcq    $0, %rax                // n, rounded
.Lint64_signed:
        // rax = the magnitude of the result, of the sign of r8
        sarq    $63, %r8
        xorq    %r8, %rax
        subq    %r8, %rax
        retq

.Lquantize_tenth:
        // m is above DECADE_HI, from 10 DECADE_LO on, the holes holding
        // no multiple of ten: m / 10 is in the next decade, and the
        // result may overflow
        shrq    $1, %rdi
        movabsq $0xcccccccccccccccd, %rax  // 1/5 modulo 2^64
        imulq   %rax, %rdi
        // rdi = m / 10, exact, m / 2 being a multiple of 5
        incl    %esi
.Lquantize_wrap:
        movq    %r8, %rdx
        jmp     da_wrap

.Lquantize_zero:
        movq    %r8, %rax               // the zero of the sign s
        retq

.Lint64_far:
        // int64_of_da, d > 16: as for da_quantize, 1 in a directed
        // mode that rounds x away from zero, and otherwise 0
        shrl    $2, %eax
        andl    $1, %eax
        jmp     .Lint64_signed

/* da da_abs(da x) and da da_copysign(da x, da y): x with the sign bit
   of y, x in rdi, y in rsi, result in rax; da_abs is da_copysign
   with y = +0. The carry carries the sign of y into the place of
   the one shifted out of x. */
        .globl  da_abs
        .type   da_abs, @function
da_abs:
        endbr64
        xorl    %esi, %esi
        // falls through into da_copysign

        .globl  da_copysign
        .type   da_copysign, @function
da_copysign:
        endbr64
        leaq    (%rdi,%rdi), %rax       // 2 posx
        addq    %rsi, %rsi              // CF = sign of y
        rcrq    $1, %rax
        retq

/* da da_ln_of_log10(da x): x times ln 10, see log.c */
        .globl  da_ln_of_log10
        .type   da_ln_of_log10, @function
da_ln_of_log10:
        endbr64
        movl    $1 * 256 + 93, %esi
        movabsq $0xa242acb89d14024d, %rdx
        movabsq $0x5f1694cfc94f5c08, %rcx
        jmp     .Lmul_prepared

/* da da_radians_of_degrees(da x): x times π/180, see direct_deg.c */
        .globl  da_radians_of_degrees
        .type   da_radians_of_degrees, @function
da_radians_of_degrees:
        endbr64
        movl    $-1 * 256 + 17, %esi
        movabsq $0xa8356b9d63e5dd09, %rdx
        movabsq $0x8687bc51dc7cfa06, %rcx
        jmp     .Lmul_prepared

/* da da_degrees_of_radians(da x): x times 180/π, see direct_deg.c */
        .globl  da_degrees_of_radians
        .type   da_degrees_of_radians, @function
da_degrees_of_radians:
        endbr64
        movl    $2 * 256 + 239, %esi
        movabsq $0x9d1c3cb8509752be, %rdx
        movabsq $0x1533526d90268008, %rcx
        // falls through into da_mul_prepared

/* da da_mul_prepared(da x, int ew, uint64_t c, uint64_t ts):
   x times K = c w 2^-(64+s) 10^e, see dec-alpha.c, x in rdi,
   ew = 256 e + w in esi, c in rdx, mulx's implicit operand, and
   ts = (S - 1 - DECADE_LO) 2^9 + s in rcx, result in rax. The shifts
   by cl are shifts by s, reading the low 6 bits only. No division:
   the comparison with S gives the decade.
   The sign of x needs no masking: x - DECADE_LO has it in bit 63,
   above the exponent of a normal x, and the shift by 9 that isolates
   the significand drops it. rax keeps both, the exponent in al and
   the sign in bit 8, for the shift by 55 that packs the result. The
   bits of rax above these are not zero, and that shift drops them.
   A negative exponent goes to da_round_wide, by a path that favours
   size over speed. */
        .globl  da_mul_prepared
        .type   da_mul_prepared, @function
da_mul_prepared:
        endbr64
.Lmul_prepared:
        movq    .Ldecade_lo(%rip), %r10
        movzbl  %sil, %r8d              // w
        sarl    $8, %esi                // e
        subq    %r10, %rdi
        rorxq   $55, %rdi, %rax
        // al = the exponent of a normal x, at most 254. It is 255 for
        // an infinity or NaN, and for a zero or subnormal x, of either
        // sign, whose subtraction borrows from the bits above
        cmpb    $-1, %al
        je      .Lprepared_special
.Lprepared_product:
        // rdi = sd - DECADE_LO in its low 55 bits, sd being the
        // significand of x, al = the exponent of x, esi = e
        shlq    $9, %rdi
        imull   $10, %r8d, %r9d
        cmpq    %rcx, %rdi
        // CF = sd < S, that is sd <= S - 1, as s is from 1 to 8
        cmovbl  %r9d, %r8d
        sbbl    $0, %esi
        // below S, r8 = 10 w and esi = e - 1
        shrq    $9, %rdi
        addq    %r10, %rdi              // sd
        imulq   %r8, %rdi               // sd w or 10 sd w, below 2^64
        mulxq   %rdi, %rdx, %rdx
        // rdx = hi, the high half of the product by c
        movzbl  %al, %edi
        addl    %esi, %edi
        // edi = exp, the exponent of the result
        cmpl    $254, %edi
        ja      .Lprepared_cold
        shrq    %cl, %rdx
        // CF = bit s - 1 of hi, the last shifted out, s being at least
        // 1, which shrx would not give
        adcq    $0, %rdx
        // rdx = q = hi / 2^s, rounded to nearest, ties away from zero
        movabsq $DECADE_HI, %rdi
        cmpq    %rdi, %rdx
        jbe     .Lprepared_wrap
        // q is in the hole above DECADE_HI, and at most the midpoint
        // that the exact product is below, by the choice of S: it is
        // at most DECADE_HI + 3, and rounds to DECADE_HI, from which
        // only its low byte differs
        movb    $DECADE_HI & 255, %dl
.Lprepared_wrap:
        addl    %esi, %eax
        // exp being from 0 to 254, the sum leaves the sign in bit 8
.Lprepared_pack:
        shlq    $55, %rax               // sign | exp << 55
        addq    %rdx, %rax              // as in da_wrap
.Lprepared_ret:
        retq

.Lprepared_special:
        // x is zero, subnormal, infinite or NaN
        addq    %r10, %rdi              // x
        movq    %rdi, %rax
.Lprepared_scale:
        // the first time, the sum is 2 posx, without the sign: ZF tells
        // a zero x, and SF an infinity or NaN, which K, positive, leaves
        // as they are, in rax. Any other x is subnormal, and so are the
        // next rdi, below DECADE_LO, for which neither jump is taken
        addq    %rdi, %rdi
        jz      .Lprepared_ret
        js      .Lprepared_ret
        // the significand of x, posx, is multiplied by 10 until it is
        // in the decade, the exponent of x being 0 and e, in esi,
        // decreasing as many times
        leaq    (%rdi,%rdi,4), %rdi
        decl    %esi
        cmpq    %r10, %rdi
        jb      .Lprepared_scale
        subq    %r10, %rdi
        shrq    $55, %rax               // the sign in bit 8, exponent 0
        jmp     .Lprepared_product

.Lprepared_cold:
        // exp is negative or above 254, the flags still those of the
        // comparison with 254
        jl      .Lprepared_wide
        // an infinity is DECADE_LO at the exponent 255
        movq    %r10, %rdx
        orb     $-1, %al
        jmp     .Lprepared_pack

.Lprepared_wide:
        // the result may be subnormal: da_round_wide takes
        // (hi | 1) 5^s, that is (hi | 1) / 2^s 10^s, with exp - s
        movb    $0, %al
        shlq    $55, %rax               // sign, eax being 0
        leal    1(%rax), %esi           // 5^0
        xchgq   %rax, %r8               // sign, xchg being the shorter
        orb     $1, %dl                 // hi | 1
.Lprepared_pow5:
        // s times: cl, the low byte of ts, is s, which is at most 8
        leal    (%rsi,%rsi,4), %esi
        decl    %edi
        decb    %cl
        jnz     .Lprepared_pow5
        // esi = 5^s, at most 5^8, and edi = exp - s
        xchgl   %eax, %edi              // exp - s, out of mulx's way
        mulxq   %rsi, %rdi, %rsi
        // rsi:rdi = (hi | 1) 5^s
        xchgl   %eax, %edx              // exp - s
        jmp     .Lround_wide_r8         // ((hi | 1) 5^s, exp - s, sign)

.Lfma_z:
        // z alone is infinite or NaN: the result, whatever the product
        movq    %rdx, %rax
        retq

/* da_fma's blocks out of line. */
.Lfma_special:
        // x or y is infinite or NaN, rax = 2 posx, r10 = 55 and
        // r11 = 2 INFINITY: neither the product nor the sum rounds.
        // z is added first, a NaN z going before the NaN of inf * 0,
        // but not before a NaN x or y, where 55, a number as a da,
        // replaces z. z survives the call on the stack, da_mul
        // writing every other caller-saved register
        cmpq    %r11, %rax
        cmovaq  %r10, %rdx              // x is NaN
        leaq    (%rsi,%rsi), %rcx       // 2 posy
        cmpq    %r11, %rcx
        cmovaq  %r10, %rdx              // y is NaN
        pushq   %rdx
	.cfi_def_cfa_offset 16	/* phasic */
        call    .Lmul
        popq    %rdi                    // z, da_add's x
	.cfi_def_cfa_offset 8	/* phasic */
        movq    %rax, %rsi              // x * y
        jmp     .Ladd

/* da da_fma(da x, da y, da z): x * y + z with a single rounding, x in
   rdi, y in rsi, z in rdx, result in rax: as in the C, the product a
   of the significands, exact in 128 bits, and that of z, b, at the
   unit of the coarser, and the sum, exact, or with the finer term
   divided by q = 10^d', d' the gap left, folded into a tenth of a
   unit, both rounded by da_round_wide. The coarser is scaled less
   often than in the C, which scales it to decade 17 by decade: a
   coarser product of at least 2^64 not at all, b / q being then
   below 2^56 / 10 and the sum above 2^63, and a coarser normal z,
   of decade 0, by 10^min(d, 17), both from the exponents alone, so
   that q, and the division, do not wait for the product. A product
   below 2^64 or a subnormal z, whose decades vary, goes out of line,
   the infinite and NaN operands too.
   Each term has a word, its sign in bit 63 and its exponent plus
   284, from 0 to 508, in the low bits, the other bits 0, which keeps
   both in one register. */
        .globl  da_fma
        .type   da_fma, @function
da_fma:
        endbr64
        movl    $55, %r10d              // bzhi's bit count
        movabsq $2 * INFINITY, %r11
        leaq    (%rdi,%rdi), %rax       // 2 posx
        cmpq    %r11, %rax
        jae     .Lfma_special
        leaq    (%rsi,%rsi), %rcx       // 2 posy
        cmpq    %r11, %rcx
        jae     .Lfma_special
        leaq    (%rdx,%rdx), %r8        // 2 posz
        cmpq    %r11, %r8
        jae     .Lfma_z
        shrq    %rax                    // posx
        shrq    %rcx                    // posy
        shrq    %r8                     // posz
        xorq    %rsi, %rdi
        shrq    $63, %rdi
        rorq    %rdi                    // sa, of the product
        andnq   %rdx, %r8, %rsi         // sb, of z
        // each significand is DECADE_LO + (pos - DECADE_LO mod 2^55),
        // or pos below DECADE_LO, where pos - DECADE_LO is negative,
        // its exponent 0, the cmovsl taking the low half of sb, 0
        movabsq $-DECADE_LO, %r11
        leaq    (%rax,%r11), %r9
        bzhiq   %r10, %r9, %rdx
        subq    %r11, %rdx
        sarq    $55, %r9
        cmovnsq %rdx, %rax              // sdx
        cmovsl  %esi, %r9d              // ex
        addq    %r9, %rdi
        leaq    (%rcx,%r11), %r9
        bzhiq   %r10, %r9, %rdx
        subq    %r11, %rdx
        sarq    $55, %r9
        cmovnsq %rdx, %rcx              // sdy
        cmovsl  %esi, %r9d              // ey
        addq    %r9, %rdi               // WA = sa | ea + 284
        leaq    (%r8,%r11), %r9
        bzhiq   %r10, %r9, %rdx
        subq    %r11, %rdx
        sarq    $55, %r9
        cmovnsq %rdx, %r8               // b = sdz
        cmovsl  %esi, %r9d              // ez
        leaq    142(%rsi,%r9), %rsi     // WB = sb | eb + 284
        // a zero term takes the unit of the other, as in the C, and a
        // zero product the sign sa & sb, which the sum of two zeros
        // returns, and which a nonzero b overrides
        movq    %rdi, %r10
        orq     $0x7fffffff, %r10
        andq    %rsi, %r10              // sa & sb | the exponent of WB
        leaq    -1(%rax), %r9
        leaq    -1(%rcx), %rdx
        orq     %r9, %rdx               // SF = sdx or sdy is 0
        cmovsq  %r10, %rdi
        movq    %rax, %rdx
        mulxq   %rcx, %rax, %rcx        // a
        testq   %r8, %r8
        cmovzq  %rdi, %rsi
        leaq    (%r8,%r11), %rdx        // negative for a subnormal z
        xorl    %r10d, %r10d            // b hi
        movl    %edi, %r9d              // the exponent, for d = 0
        movl    %edi, %r11d
        subl    %esi, %r11d             // d = ea - eb
        jz      .Lfma_sum
        leaq    -1(%rcx), %r9           // negative for a below 2^64
        orq     %r9, %rdx
        js      .Lfma_general
        // a is at least 2^64 and z normal: the coarser is a, or z of
        // decade 0
        movl    $17, %edx
        movl    %r11d, %r9d
        negl    %r9d
        cmpl    %edx, %r9d
        cmovbl  %r9d, %edx
        // edx = kz = min(-d, 17), unsigned: 17 for a coarser product
        subl    %edx, %r9d
        leaq    .Lpowers(%rip), %r10
        movq    (%r10,%rdx,8), %rdx     // 10^kz
        xorl    %r10d, %r10d            // b hi
        testl   %r11d, %r11d
        // SF = z is the coarser, for every cmov below, which mulx,
        // mov and lea leave
        cmovsl  %r9d, %r11d
        // r11d = d', the gap left: d for a coarser product, and -d -
        // kz for a coarser z, 0 when -d is at most 17
        mulxq   %r8, %r9, %rdx          // sdz 10^kz
        cmovsq  %rax, %r8
        cmovsq  %r9, %rax
        movq    %rdi, %r9
        cmovsq  %rsi, %rdi
        cmovsq  %r9, %rsi
        cmovsq  %rcx, %r10
        cmovsq  %rdx, %rcx
        // A, the coarser term, in rcx:rax: a, or sdz 10^kz, in
        // decade 17 unless d' is 0; b, the finer, in r10:r8, and their
        // words in rdi and rsi
        leal    (%rsi,%r11), %r9d       // the exponent of A
        testl   %r11d, %r11d
        jz      .Lfma_sum

.Lfma_far:
        // also .Lfma_general's entry: A in rcx:rax, b in r10:r8, the
        // gap d' in r11d, nonzero, the exponent of A in r9d, and the
        // words of A and b in rdi and rsi. m = 10 (A ± bq) ± sticky,
        // bq and the sticky bit, r != 0, from b = q bq + r, is above
        // DECADE_HI, A being at least 2^64, and rounds as the exact
        // 10 (A ± b / 10^d'), the boundaries of its rounding being
        // multiples of 10: for d' up to 17, q = 10^d', and both are
        // 10 (A ± bq), or strictly between it and the next multiple
        // of 10 towards the sign of b. Beyond, q = 10^17 exceeds b, bq
        // being 0, unless A is a z scaled by 10^17 or more, whose
        // 10 A, a multiple of 10^18, rounds the same with any nonzero
        // change below 4 10^17, as the C explains, or a z of decade 0
        // scaled by 10^16 to the top of decade 16, where
        // .Lfma_general's compare on the high word leaves it: b is
        // then a product below 2^64, and 10 A, z 10^17, rounds to z
        // with any change up to 10 bq + 1, at most 1841, as the
        // exact sum does
        movl    $17, %edx
        cmpl    %edx, %r11d
        cmovbl  %r11d, %edx
        leaq    .Lpowers(%rip), %r11
        movq    (%r11,%rdx,8), %r11     // q = 10^min(d', 17)
        xorq    %rdi, %rsi
        sarq    $63, %rsi               // M = -1 for opposite signs
        movl    %edi, %edx
        xorq    %rdx, %rdi
        subl    $143, %r9d
        orq     %r9, %rdi
        // rdi = the sign of A | the exponent of m, that of A - 1, plus
        // 142, as two's complement in the low half
        movl    $10, %edx
        mulxq   %rax, %r9, %rdx
        leaq    (%rcx,%rcx,4), %rcx
        leaq    (%rdx,%rcx,2), %rcx     // 10 A
        subq    %rsi, %r9
        sbbq    %rsi, %rcx              // 10 A - M
        movq    %r10, %rdx              // b hi
        xorl    %r10d, %r10d            // 10 bq hi
        cmpq    %r11, %rdx
        jae     .Lfma_wide_b
.Lfma_bq:
        movq    %r8, %rax
        divq    %r11
        // rax = bq lo, rdx = r, the quotient fitting in 64 bits as b
        // hi, or its remainder by q, is below q
        negq    %rdx                    // CF = sticky
        movl    $10, %edx
        mulxq   %rax, %rax, %rdx
        adcq    $0, %rax
        adcq    %r10, %rdx              // t = 10 bq + sticky
        xorq    %rsi, %rax
        xorq    %rsi, %rdx
        addq    %r9, %rax
        adcq    %rcx, %rdx
        // rdx:rax = m = 10 A - M + (t ^ M), that is 10 A ± t
        movq    %rdx, %rsi
        movl    %edi, %edx              // the exponent of m + 142
        movq    %rdi, %r8
        xorq    %rdx, %r8               // the sign of A
        movq    %rax, %rdi
        jmp     .Lround_wide_r8
.Lfma_wide_b:
        // b hi reaches q: bq exceeds 64 bits, and the high half of b
        // is divided first, its remainder, below q, starting the
        // dividend of the low half
        movq    %rdx, %rax
        xorl    %edx, %edx
        divq    %r11                    // bq hi, rdx = the remainder
        leaq    (%rax,%rax,4), %r10
        addq    %r10, %r10              // 10 bq hi
        jmp     .Lfma_bq

.Lmuldiv_subnormal_y:
        // y is subnormal: its significand is posy, its exponent 0
        btrq    $63, %rsi               // sdy = posy
        xorl    %ecx, %ecx              // ey
        jmp     .Lmuldiv_z

/* da da_muldiv(da x, da y, da z): x * y / z with a single rounding, x
   in rdi, y in rsi, z in rdx, result in rax: m = sdx * sdy divided by
   p = 10 sdz, by da_mul's decoding of x and product, from .Lmul_x
   on, with sdy for the multiplier and ey - ez + 126 for the term of
   y and z in the exponent, ex + ey - ez + 1 being ex + (ey - ez +
   126) - 125. m / p is from DECADE_LO / 100 to DECADE_HI for normal
   operands, which da_round_any_exp scales up at most twice; a
   subnormal y is decoded out of line, and so are a subnormal z,
   normalised as da_div's y, and the zero, infinite and NaN
   operands. Every register is in use until the exponents of y and z
   are one term: the significands are masked by two shifts, and r10
   is bzhi's 55 for .Lmul_x only. */
        .globl  da_muldiv
        .type   da_muldiv, @function
da_muldiv:
        endbr64
        movq    %rdi, %r8
        xorq    %rsi, %r8
        xorq    %rdx, %r8
        shrq    $63, %r8
        rorq    %r8
        // r8 = s, the sign of the result, da_round_any_exp's sign
        movabsq $2 * INFINITY - 2, %r11
        leaq    -2(%rdi,%rdi), %rax
        cmpq    %r11, %rax
        jae     .Lmuldiv_special
        leaq    -2(%rsi,%rsi), %rcx
        cmpq    %r11, %rcx
        jae     .Lmuldiv_special
        leaq    -2(%rdx,%rdx), %r10
        cmpq    %r11, %r10
        jae     .Lmuldiv_special
        // rax = 2 posx - 2, rcx = 2 posy - 2 and r10 = 2 posz - 2 are
        // below 2 INFINITY - 2: none of x, y and z is zero, infinite
        // or NaN
        movabsq $-DECADE_LO, %r11
        leaq    2(%r11,%r11), %r9       // 2 - 2 DECADE_LO
        addq    %r9, %rcx
        jnc     .Lmuldiv_subnormal_y
        // rcx = 2 (posy - DECADE_LO), the offset of a normal y, doubled
        shrq    $56, %rcx               // ey
        addq    %r11, %rsi
        shlq    $9, %rsi
        shrq    $9, %rsi
        subq    %r11, %rsi
        // rsi = sdy: y - DECADE_LO has the low 55 bits of posy -
        // DECADE_LO, which the shifts keep
.Lmuldiv_z:
        // rsi = sdy, ecx = ey
        addq    %r9, %r10
        jnc     .Lmuldiv_subnormal_z
        shrq    $56, %r10               // ez
        subl    %r10d, %ecx             // ey - ez
        leaq    (%rdx,%r11), %r10
        movq    %rsi, %rdx              // sdy, the multiplier
        shlq    $9, %r10
        shrq    $9, %r10
        subq    %r11, %r10              // sdz
.Lmuldiv_p:
        // r10 = sdz, in a decade, ecx = ey - ez, rdx = sdy
        leaq    (%r10,%r10,4), %rsi
        addq    %rsi, %rsi              // p = 10 sdz
        addl    $126, %ecx              // the term of y and z
        movl    $55, %r10d              // bzhi's bit count
        jmp     .Lmul_x

.Lmuldiv_special:
        // x, y or z is zero, infinite or NaN: x in rdi, y in rsi, z in
        // rdx, s in r8, r11 = 2 INFINITY - 2. Unless one is NaN, an
        // infinite x or y and a zero z push the result up, a zero x
        // or y and an infinite z push it down, and INFINITY - posz
        // stands for z among posx and posy: lo being the least of the
        // three and hi the greatest, lo is 0 or hi is INFINITY, and
        // lo + hi is .Lmul_special's posx + posy, below INFINITY for
        // the zero of sign s, INFINITY for NaN, and above it for the
        // infinity of sign s. Branch-free, as .Lmul_special, whose
        // end it shares.
        leaq    (%rsi,%rsi), %rax
        shrq    $1, %rax                // posy
        leaq    (%rdx,%rdx), %rcx
        shrq    $1, %rcx                // posz
        shrq    $1, %r11
        incq    %r11                    // INFINITY
        cmpq    %r11, %rax
        cmovbeq %rdx, %rsi
        // rsi = y if it is NaN, and else z: the NaN for .Lnan_select
        // to return when x is not one, hi being above INFINITY when
        // an operand is NaN, and only then
        leaq    (%rdi,%rdi), %rdx
        shrq    $1, %rdx                // posx, .Lnan_select's too
        movq    %r11, %r9
        subq    %rcx, %r9
        // r9 = INFINITY - posz, wrapping above INFINITY for a NaN z
        movq    %rdx, %rcx
        cmpq    %rax, %rdx
        cmovaq  %rax, %rcx              // the lesser of posx and posy
        cmovaq  %rdx, %rax              // the greater
        cmpq    %r9, %rcx
        cmovaq  %r9, %rcx               // lo
        cmpq    %r9, %rax
        cmovbq  %r9, %rax               // hi
        leaq    (%rcx,%rax), %r10       // lo + hi
        jmp     .Lmul_special_sum

.Lmuldiv_subnormal_z:
        // z is subnormal: its significand posz, below DECADE_LO and
        // nonzero, is multiplied by 10 until it is not, ez going down
        // from 0, below 17 times, as da_div's y
        movq    %rdx, %r10
        btrq    $63, %r10               // sdz = posz
        movq    %rsi, %rdx              // sdy, the multiplier
.Lmuldiv_scale_z:
        leaq    (%r10,%r10,4), %r10
        addq    %r10, %r10              // 10 sdz
        incl    %ecx                    // ey - (ez - 1)
        movq    %r11, %rsi
        addq    %r10, %rsi              // CF = sdz >= DECADE_LO
        jnc     .Lmuldiv_scale_z
        jmp     .Lmuldiv_p

/* da_int64_and_exp int64_and_exp_of_da(da x): the significand sd and
   the exponent exp of the representation, as m = sd with the sign of
   x and e = exp - 142, x in rdi, m in rax and e in edx. Branch-free:
   with neg all ones for a negative x and pos = |x|, sd is pos -
   (exp << 55), DECADE_LO cancelling, and exp 0 below the decades,
   and m = (sd ^ neg) - neg, negated when neg is all ones. */
        .globl  int64_and_exp_of_da
        .type   int64_and_exp_of_da, @function
int64_and_exp_of_da:
        endbr64
        movq    %rdi, %rax
        cqto                            // neg
        btrq    $63, %rax               // pos
        xorl    %esi, %esi
        movq    %rax, %rcx
        subq    .Ldecade_lo(%rip), %rcx // CF = pos < DECADE_LO
        cmovcq  %rsi, %rcx
        // rcx = pos - DECADE_LO = (sd - DECADE_LO) | exp << 55 for a
        // normal, infinite or NaN x, and 0 below the decades
        shrq    $55, %rcx               // exp
        rorxq   $9, %rcx, %rsi
        subq    %rsi, %rax              // sd
        xorq    %rdx, %rax
        subq    %rdx, %rax              // m
        leal    -142(%rcx), %edx        // e
        retq

.Ladd_not_finite:
        // lp.exp = 255: l >= INFINITY. x if x is NaN, else y if y is
        // NaN, else NAN for opposite infinities, else l with its sign.
        // rdx = posx still, from the swap; r11 = lp.exp = 255 and
        // r8 = DECADE_LO make INFINITY, as in .Ladd_overflow
        shlq    $55, %r11
        addq    %r8, %r11               // INFINITY
        andq    %r10, %rcx              // s for opposite signs, or 0
        addq    %rax, %r9               // the operand of magnitude l
        leaq    1(%r11), %r8            // NAN
        cmpq    %r11, %rcx
        cmoveq  %r8, %r9                // opposite infinities
        // falls through into .Lnan_select, with l in rax
.Lnan_select:
        // also the end of .Lmul_special, da_min, da_max and, through
        // their tail, .Lrem_special:
        // r9 = the result unless x or y is NaN, r11 = INFINITY,
        // rdx = posx, and rax above INFINITY when y is NaN, and only
        // when x or y is: posy, or l; or r11, rdx and rax doubled
        cmpq    %r11, %rax
        cmovaq  %rsi, %r9               // a NaN: y, unless x is one
        cmpq    %r11, %rdx
        cmovaq  %rdi, %r9               // x NaN
        movq    %r9, %rax
        retq

/* da da_max(da x, da y) and da da_min(da x, da y): the greater and
   the lesser of x and y, the first NaN operand if any, x in rdi, y in
   rsi, result in rax. As signed integers, x and y are in the total
   order of their values, -0 being below +0, unless both are negative,
   where the order is reversed: the signed compare selects the result,
   and the other operand when both are negative. da_max differs only
   by the default operand, y instead of x. Both end in da_add's
   .Lnan_select. */
        .globl  da_max
        .type   da_max, @function
da_max:
        endbr64
        movq    %rsi, %r9
        movq    %rdi, %rcx
        jmp     .Lminmax

/* da_remainder's blocks out of line. */
.Lrem_special:
        // x or y is zero, infinite or NaN, r11 = 2 INFINITY - 2. Unless
        // one is NaN, the result is x when posx < posy (x zero and y
        // not, or y infinite and x not), and NaN otherwise (y zero, or
        // x infinite), as for da_div's 0/0 and inf/inf; .Lnan_select,
        // through da_min's tail, settles the NaN operands. The doubled
        // magnitudes drop the sign. Branch-free: the cmov lets the
        // block share that tail, and a branch would mispredict on a
        // mix of zero, infinite and NaN operands.
        leaq    4(%r11), %r9
        shrq    $1, %r9                 // NAN
        leaq    (%rdi,%rdi), %rdx       // 2 posx
        leaq    (%rsi,%rsi), %rax       // 2 posy
        cmpq    %rax, %rdx
        cmovbq  %rdi, %r9               // posx < posy: x
        jmp     .Lnan_select_2inf

.Lrem_subnormal_x:
        // x is subnormal: its significand is posx, below DECADE_LO <
        // 2^55, its exponent 0
        bzhiq   %r10, %rdi, %rdx        // r = posx
        xorl    %ecx, %ecx
        jmp     .Lrem_y

        .globl  da_min
        .type   da_min, @function
da_min:
        endbr64
        movq    %rdi, %r9
        movq    %rsi, %rcx
.Lminmax:
        // r9 = the default operand, rcx = the other
        movq    %r9, %r10
        cmpq    %rsi, %rdi
        cmovgq  %rcx, %r9
        cmovgq  %r10, %rcx
        // r9 = the result unless both are negative, rcx = the other
        testq   %rsi, %rdi
        cmovsq  %rcx, %r9               // both negative: the other
        // doubling x and y drops their sign, as in da_sub
        leaq    (%rdi,%rdi), %rdx       // 2 posx
        leaq    (%rsi,%rsi), %rax       // 2 posy
.Lnan_select_2inf:
        // also the end of .Lrem_special, with rdx and rax
        movabsq $2 * INFINITY, %r11
        jmp     .Lnan_select

/* da da_remainder(da x, da y): x - n * y for the integer n nearest
   x / y, ties to even, x in rdi, y in rsi, result in rax, as in the
   C, which explains why it is exact. With p the significand of y and
   k the exponent of x minus that of y: for k < -1 x itself, for
   k = -1 r the significand of x and p ten times that of y, and
   otherwise r that of x 10^k mod p, by divisions of r 10^j whose
   quotient q fits in 64 bits, j being at most 18 at the first step,
   0 for a subnormal y, then 19. The result, r or p - r, is at most
   DECADE_HI, at an exponent below 255: .Lnarrow settles it. */
        .globl  da_remainder
        .type   da_remainder, @function
da_remainder:
        endbr64
        movabsq $2 * INFINITY - 2, %r11
        leaq    -2(%rdi,%rdi), %rcx     // 2 posx - 2
        cmpq    %r11, %rcx
        jae     .Lrem_special
        leaq    -2(%rsi,%rsi), %rax     // 2 posy - 2
        cmpq    %r11, %rax
        jae     .Lrem_special
        // neither x nor y is zero, infinite or NaN; the split is
        // da_mul's
        movl    $55, %r10d              // bzhi's bit count
        movabsq $-DECADE_LO, %r11
        leaq    2(%r11,%r11), %r9       // 2 - 2 DECADE_LO
        addq    %r9, %rcx
        jnc     .Lrem_subnormal_x
        shrq    $56, %rcx               // the exponent of x
        leaq    (%rdi,%r11), %rdx
        bzhiq   %r10, %rdx, %rdx
        subq    %r11, %rdx              // r, mulx's implicit operand
.Lrem_y:
        addq    %r9, %rax
        jnc     .Lrem_subnormal_y
        shrq    $56, %rax               // e, the exponent of y
        leaq    (%rsi,%r11), %r8
        bzhiq   %r10, %r8, %r8
        subq    %r11, %r8               // p
        movl    $18, %r9d               // the first j at most
.Lrem_k:
        shlq    $63, %r10               // 2^63, 55 being odd
        andq    %rdi, %r10
        // r10 = the sign of x, which also makes it written early
        // for .Lnarrow's bsr
        movl    %eax, %esi              // e, da_wrap's second argument
        subl    %eax, %ecx              // k
        cmpl    $-1, %ecx
        jl      .Lrem_x
        je      .Lrem_tenth
        leaq    .Lpowers(%rip), %r11
.Lrem_step:
        cmpl    %r9d, %ecx
        cmovbl  %ecx, %r9d              // j = min(k, 18, 0 or 19)
        mulxq   (%r11,%r9,8), %rax, %rdx
        // rdx:rax = r 10^j, below p 2^64
        divq    %r8
        // rax = q, rdx = r
        subl    %r9d, %ecx
        movl    $19, %r9d
        jnz     .Lrem_step
.Lrem_tail:
        // rax = q, of the parity of n, rdx = r, r8 = p, esi = e,
        // r10 = the sign of x
        subq    %rdx, %r8
        movq    %r8, %rdi               // p - r
        shrl    %eax                    // CF = q & 1
        sbbq    %rdx, %r8
        // CF = p - r < r + (q & 1), that is 2 r + (q & 1) > p
        cmovncq %rdx, %rdi              // r, or p - r rounding up
        sbbq    %rdx, %rdx              // -CF, cmovnc keeping it
        shlq    $63, %rdx
        xorq    %r10, %rdx
        // rdx = the sign of x, or the opposite one rounding up; for
        // a zero r, that of x
        jmp     .Lnarrow

.Lrem_subnormal_y:
        // y is subnormal: p = posy, e = 0, and x may be far above p:
        // the first j is 0, reducing x to r < p
        bzhiq   %r10, %rsi, %r8
        xorl    %eax, %eax
        xorl    %r9d, %r9d
        jmp     .Lrem_k

.Lrem_tenth:
        // k = -1: n is 0 or 1 for p ten times the significand of y,
        // at the exponent e - 1 of x
        leaq    (%r8,%r8,4), %r8
        addq    %r8, %r8
        decl    %esi
        xorl    %eax, %eax              // q = 0, even
        jmp     .Lrem_tail

.Lrem_x:
        movq    %rdi, %rax              // k < -1: x
        retq

.Ldiv_subnormal_y:
        // y is subnormal: its significand posy, below DECADE_LO and
        // nonzero, is multiplied by 10 until it is not, ey going down
        // from 0, below 17 times
        bzhiq   %r10, %rsi, %rsi        // sdy = posy
        movl    $252, %ecx              // 252 - ey
.Ldiv_scale_y:
        leaq    (%rsi,%rsi,4), %rsi
        addq    %rsi, %rsi              // 10 sdy
        incl    %ecx                    // ey - 1
        movq    %r11, %rdx
        addq    %rsi, %rdx              // CF = sdy >= DECADE_LO
        jnc     .Ldiv_scale_y
        jmp     .Ldiv_x

.Ldiv_special:
        // x or y is zero, infinite or NaN: da_mul's case with
        // INFINITY - posy for posy, which swaps 0 and INFINITY, keeps
        // a finite nonzero y finite and nonzero, and a NaN y above
        // INFINITY: posx + INFINITY - posy, compared to INFINITY, is
        // posx compared to posy, NaN for 0 / 0 and INFINITY / INFINITY
        movq    %r11, %rax
        subq    %rcx, %rax
        shrq    $1, %rax
        // rax = (2 INFINITY - 2 - (2 posy - 2)) / 2 = INFINITY - posy,
        // or 2^63 + INFINITY - posy for a NaN y, the difference
        // wrapping around before the shift
        jmp     .Lmul_special_y

/* da da_div(da x, da y): x / y, x in rdi, y in rsi, result in rax: m
   = sdx * 10^15 divided by p = sdy, by da_mul's decoding of x and
   product, from .Lmul_x on, with 10^15 for the multiplier and
   252 - ey for the term of y in the exponent, ex - ey + 127 being
   ex + (252 - ey) - 125. m / p is from 0.025 DECADE_LO to 2.5
   DECADE_LO for normal operands, which da_round_any_exp scales up at
   most twice; a subnormal y is normalised first, out of line, as
   are zero, infinite and NaN operands, which share .Lmul_special. */
        .globl  da_div
        .type   da_div, @function
da_div:
        endbr64
        movl    $55, %r10d              // bzhi's bit count
        movq    %rdi, %r8
        xorq    %rsi, %r8
        shrq    $63, %r8
        rorq    %r8                     // s
        movabsq $2 * INFINITY - 2, %r11
        leaq    -2(%rdi,%rdi), %rax
        leaq    -2(%rsi,%rsi), %rcx     // for .Ldiv_special too
        cmpq    %r11, %rax
        jae     .Ldiv_special
        cmpq    %r11, %rcx
        jae     .Ldiv_special
        // neither x nor y is zero, infinite or NaN, as in da_mul
        movabsq $-DECADE_LO, %r11
        leaq    2(%r11,%r11), %r9       // 2 - 2 DECADE_LO
        addq    %r9, %rcx
        jnc     .Ldiv_subnormal_y
        notq    %rcx
        shrq    $56, %rcx               // 255 - ey
        // rcx = ~(2 (posy - DECADE_LO)) = (255 - ey) 2^56 + 2^56 - 1 -
        // 2 (posy - DECADE_LO - ey 2^55), the last term below 2^56
        subl    $3, %ecx                // 252 - ey
        addq    %r11, %rsi
        bzhiq   %r10, %rsi, %rsi
        subq    %r11, %rsi              // p = sdy
.Ldiv_x:
        movq    .Lpowers + 15 * 8(%rip), %rdx   // multiplier 10^15
        jmp     .Lmul_x

/* da_mul's blocks out of line; da_add's .Lnan_select ends
   .Lmul_special. da_div shares .Lmul_special and .Lmul_subnormal_x,
   and da_muldiv the end of the first and the second. */
.Lmul_special:
        // da_mul's x or y is zero, infinite or NaN: x in rdi, y in rsi,
        // s in r8, r11 = 2 INFINITY - 2. Unless one is NaN,
        // which .Lnan_select settles with posy in rax and posx in rdx,
        // x or y is 0 or INFINITY, and posx + posy, below 2^64, is
        // below INFINITY for 0 and a finite operand, whose product is
        // the zero of sign s, INFINITY for 0 and INFINITY, whose
        // product is NaN, and above it for INFINITY and anything else,
        // the infinity of sign s. Branch-free: on a mix of zero,
        // infinite and NaN operands, a branch would mispredict.
        leaq    (%rsi,%rsi), %rax
        shrq    $1, %rax                // posy
.Lmul_special_y:
        // also .Ldiv_special's entry, with INFINITY - posy in rax
        leaq    (%rdi,%rdi), %rdx
        shrq    $1, %rdx                // posx
        shrq    $1, %r11
        incq    %r11                    // INFINITY
        leaq    (%rdx,%rax), %r10       // posx + posy
.Lmul_special_sum:
        // also the end of .Lmuldiv_special, with lo + hi in r10
        leaq    (%r8,%r11), %r9         // the infinity of sign s
        leaq    1(%r11), %rcx           // NaN
        cmpq    %r11, %r10
        cmovbq  %r8, %r9                // the zero of sign s
        cmoveq  %rcx, %r9
        jmp     .Lnan_select

.Lmul_subnormal_y:
        // da_mul's y is subnormal: its significand is posy, below
        // DECADE_LO < 2^55, its exponent 0
        bzhiq   %r10, %rsi, %rdx        // sdy = posy
        xorl    %ecx, %ecx              // the exponent of y
        jmp     .Lmul_p

.Lmul_subnormal_x:
        // da_mul's, da_div's or da_muldiv's x is subnormal: its
        // significand is posx, below DECADE_LO < 2^55, its exponent 0
        bzhiq   %r10, %rdi, %rdi        // sdx = posx
        xorl    %eax, %eax              // the exponent of x
        jmp     .Lmul_product

/* da da_mul(da x, da y): x * y, x in rdi, y in rsi, result in rax:
   the product of the significands, exact in 128 bits, rounded by
   da_round_any_exp as m / 10^17, which is from 0.04 DECADE_LO to
   4 DECADE_LO for normal operands; zero, infinite and NaN operands
   and subnormal ones out of line. y is decoded first: the
   decoding of x and the product, from .Lmul_x on, are shared with
   da_div and da_muldiv, which jump there with their own multiplier,
   divisor and exponent term. */
        .globl  da_mul
        .type   da_mul, @function
da_mul:
        endbr64
.Lmul:
        movl    $55, %r10d              // bzhi's bit count
        movq    %rdi, %r8
        xorq    %rsi, %r8
        shrq    $63, %r8
        rorq    %r8
        // r8 = s, the sign of the result, da_round_any_exp's sign
        movabsq $2 * INFINITY - 2, %r11
        leaq    -2(%rdi,%rdi), %rax
        cmpq    %r11, %rax
        jae     .Lmul_special
        leaq    -2(%rsi,%rsi), %rcx
        cmpq    %r11, %rcx
        jae     .Lmul_special
        // rax = 2 posx - 2 and rcx = 2 posy - 2, the sign shifted out,
        // are below 2 INFINITY - 2: neither x nor y is zero, infinite
        // or NaN
        movabsq $-DECADE_LO, %r11
        leaq    2(%r11,%r11), %r9       // 2 - 2 DECADE_LO
        addq    %r9, %rcx
        jnc     .Lmul_subnormal_y
        // CF = 2 posy - 2 - (2 DECADE_LO - 2) does not borrow
        // rcx = 2 (posy - DECADE_LO), the offset of a normal y, doubled
        shrq    $56, %rcx               // the exponent of y
        leaq    (%rsi,%r11), %rdx
        bzhiq   %r10, %rdx, %rdx
        subq    %r11, %rdx              // sdy, mulx's implicit operand
        // rdx = sdy, the significand of y: y - DECADE_LO has the low
        // 55 bits of posy - DECADE_LO, the sign being bit 63
.Lmul_p:
        movq    .Lpowers + 17 * 8(%rip), %rsi   // p = 10^17
.Lmul_x:
        // also da_div's and da_muldiv's entry, as all three multiply
        // x's significand: rdi = x, rax = 2 posx - 2, rdx = the
        // multiplier, ecx = the term of the other operands in the
        // exponent, rsi = p, r8 = s, r9 = 2 - 2 DECADE_LO, r10 = 55,
        // r11 = -DECADE_LO
        addq    %r9, %rax
        jnc     .Lmul_subnormal_x
        shrq    $56, %rax               // the exponent of x
        addq    %r11, %rdi
        bzhiq   %r10, %rdi, %rdi
        subq    %r11, %rdi              // sdx
.Lmul_product:
        leal    -125(%rax,%rcx), %ecx
        // ecx = exp, that of m / p: ex + ey - 125 for da_mul
        movq    %rsi, %r9               // p
        mulxq   %rdi, %rdi, %rsi
        // rsi:rdi = m = sdx times the multiplier, nonzero
        // falls through into da_round_any_exp

/* da_round_any_exp(ulll m, uint64_t p, int exp, uint64_t sign), the
   tail of da_mul, da_div and da_muldiv, which have its only calls:
   as da_round, but m / p may be below DECADE_LO, m being then
   multiplied by 10 until it is not, and exp may be negative,
   denoting a subnormal or zero result; m, nonzero, in rsi:rdi, p in
   r9, exp in ecx, sign in r8, and r11 = -DECADE_LO, as all three
   leave it. Falls through into da_round. */
        movq    %r11, %rdx
        negq    %rdx                    // DECADE_LO, r11 being -DECADE_LO
        mulxq   %r9, %r10, %r11
        // r11:r10 = t = DECADE_LO p, which m / p reaches when m does
        cmpq    %r10, %rdi
        movq    %rsi, %rax
        sbbq    %r11, %rax
        // CF = m < t
        jae     .Lscaled
.Lscale:
        movl    $10, %edx
        mulxq   %rdi, %rdi, %rdx        // rdx:rdi = 10 times the low half
        imulq   $10, %rsi, %rsi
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

/* da da_round(ulll m, uint64_t p, int exp, uint64_t sign): m / p *
   10^(exp-142) rounded to the nearest da, ties to even, m in rsi:rdi,
   p in rdx, exp in ecx, sign in r8; m / p is in a decade or the holes
   above it, or below DECADE_LO when exp is 0. Falls through into
   da_wrap. */
        .type   da_round, @function
da_round:
        movabsq $DECADE_HI, %r10
.Lround_hi:
        // from here on r10 = DECADE_HI, which a caller that holds it
        // already jumps past the movabsq with
        movq    %rdx, %r9               // p
        movq    %rsi, %rdx
        movq    %rdi, %rax
        movl    %ecx, %esi              // exp, da_wrap's second argument
        // falls through into .Lround_divq

/* da_round past its moves, not a function, reached by a direct jump
   from da_round_wide with m in rdx:rax, p in r9, exp in esi, sign in
   r8 and r10 = DECADE_HI. */
.Lround_divq:
        divq    %r9
        // rax = sd = m / p, rdx = rem, the quotient fitting in 64 bits
        // as m / p is below 10 * DECADE_LO
        movq    %rax, %rdi
        cmpq    %r10, %rax
        jae     .Ltop
        subq    %rdx, %r9
        shrl    %eax
        // CF = sd & 1, rax being dead: sd is in rdi, and da_wrap
        // writes rax before reading it
        sbbq    %rdx, %r9
        // CF = p - rem < rem + (sd & 1), that is 2 rem + (sd & 1) > p:
        // ties to even
.Lround_up:
        movq    %r8, %rdx               // sign
        adcq    $0, %rdi
        // rdi = sd rounded
        // falls through into da_wrap

/* da da_wrap(uint64_t sd, int exp, uint64_t sign): sd * 10^(exp-142),
   or infinity when exp is 255 or more, with the sign given, sd in rdi,
   exp in esi, sign in rdx; sd is in a decade, or below DECADE_LO when
   exp is 0, or DECADE_HI + 1, which da_round passes for the DECADE_LO
   of the next decade, whose representation is the next one. */
        .type   da_wrap, @function
da_wrap:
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
.Lret:
        // also .Ladd_cancel's exit for +0: this retq ends nearly every
        // rounding, its line already cached
        retq

.Linfinity:
        leaq    1(%rdx), %rax
        orq     .Linf_m1(%rip), %rax    // INFINITY | sign
        retq

.Ltop:
        // da_round's sd is DECADE_HI or in the holes above it: the
        // candidates are DECADE_HI and the DECADE_LO of the next decade,
        // DECADE_HI + 1 for da_wrap, with DECADE_HI + 4 as the midpoint,
        // on which DECADE_HI is the even one
        negq    %rdx                    // CF = rem != 0
        leaq    4(%r10), %rax           // DECADE_HI + 4
        sbbq    %rdi, %rax
        // CF = sd + (rem != 0) > DECADE_HI + 4, that is m above
        // (DECADE_HI + 4) * p
        movq    %r10, %rdi
        jmp     .Lround_up

/* da_add's cancellation, reached by a jump from da_add with its
   registers: m, below DECADE_LO, in rax, where mul leaves it, exp in
   esi already, sign in r9, as mul writes rdx. m is exact, and 0 for
   equal magnitudes, whose difference is +0, rax already. Another m
   falls into .Lnarrow, da_of_uint64_and_biased_exp's case for it. */
.Ladd_cancel:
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
        movq    .Ldecade_lo(%rip), %r9
        cmpq    %r9, %rdi
        jae     .Lwrap
        xorl    %ecx, %ecx
        bsrq    %rdi, %r10              // w - 1, undefined for i = 0
        // bsr also reads r10, which it may leave as it is: every path
        // here writes r10 early, from this call's data (DECADE_HI, or
        // da_add's t), where rax may still hold the previous result
        cmovzl  %ecx, %esi
        // exp = 0 for i = 0, for which bsr sets ZF; it then stays 0,
        // giving the zero of the sign given
        imull   $-1233, %r10d, %eax
        addl    $68003 - 1233, %eax
        sarl    $12, %eax
        cmpl    %esi, %eax
        cmoval  %esi, %eax
        // eax = k, at most exp: 0 for i = 0 whatever bsr left, the
        // comparison being unsigned
        leaq    .Lpowers(%rip), %r11
        imulq   (%r11,%rax,8), %rdi     // m = i * 10^k
.Lnarrow_k:
        // also da_quantize's entry for an m short of the decade, with
        // k = 0 in eax, rcx = 0 and r9 = DECADE_LO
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

/* da da_of_uint64(uint64_t i): da_of_uint64_and_exp(i, 0), which it
   falls into, i in rdi. */
        .globl  da_of_uint64
        .type   da_of_uint64, @function
da_of_uint64:
        endbr64
        xorl    %esi, %esi              // e
        // falls through into da_of_uint64_and_exp

/* da da_of_uint64_and_exp(uint64_t m, int e): the closest da to
   m * 10^e, m in rdi, e in esi. An exp = e + 142 of the
   representation, from 0 to 254, goes to da_of_uint64_and_biased_exp,
   which it falls into, a 64-bit m having at most 3 digits to drop;
   the others, which round to a subnormal or zero, or scale m up, to
   da_round_wide, through .Lof_exp_wide. */
        .globl  da_of_uint64_and_exp
        .type   da_of_uint64_and_exp, @function
da_of_uint64_and_exp:
        endbr64
        xorl    %edx, %edx              // positive
.Lof_exp:
        // also da_of_int64_and_exp's tail, with the sign in rdx
        addl    $142, %esi
        cmpl    $254, %esi
        ja      .Lof_exp_wide
        // esi = exp, from 0 to 254, the compare being unsigned
        // falls through into da_of_uint64_and_biased_exp

/* da da_of_uint64_and_biased_exp(uint64_t i, int exp, uint64_t sign):
   the closest da to i * 10^(exp-142), i in rdi, exp, below 255, in
   esi, sign in rdx. An i above DECADE_HI jumps into da_round;
   the others, .Lnarrow, are exact, and jump into
   da_wrap. */
        .globl  da_of_uint64_and_biased_exp
        .type   da_of_uint64_and_biased_exp, @function
da_of_uint64_and_biased_exp:
        endbr64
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
        leaq    .Lpowers(%rip), %rax
        movq    (%rax,%rcx,8), %rdx     // p = 10^j
        addl    %esi, %ecx              // exp + j
        xorl    %esi, %esi              // the high half of m = i
        jmp     .Lround_hi              // r10 = DECADE_HI still

/* da da_of_int64(int64_t i): da_of_int64_and_exp(i, 0), which it
   falls into, i in rdi. */
        .globl  da_of_int64
        .type   da_of_int64, @function
da_of_int64:
        endbr64
        xorl    %esi, %esi              // e
        // falls through into da_of_int64_and_exp

/* da da_of_int64_and_exp(int64_t m, int e): the closest da to
   m * 10^e, through da_of_uint64_and_exp's tail with |m| and the
   sign of m; m in rdi, e in esi. */
        .globl  da_of_int64_and_exp
        .type   da_of_int64_and_exp, @function
da_of_int64_and_exp:
        endbr64
        movq    %rdi, %rax
        cqto
        xorq    %rdx, %rdi
        subq    %rdx, %rdi
        // rdi = |m|, 2^63 unsigned for the least int64
        shlq    $63, %rdx               // the sign of m
        jmp     .Lof_exp

.Lilogb_cold:
        // x is zero, subnormal, infinite or NaN: rdi = pos, eax = 511
        // for the first two, 255 for the others, rdx = (pos -
        // DECADE_LO) << 9, 0 for the infinity alone among them
        bsrq    %rdi, %rcx              // w - 1, ZF for a zero
        jz      .Lilogb_zero
        testb   %ah, %ah                // ZF = not subnormal
        jz      .Lilogb_infnan
        // x is subnormal: sd = pos at exp 0, of bit width w from 1 to
        // 52, floor(log10 sd) being t = (1233 w) >> 12 or t - 1, as sd
        // reaches 10^t or not, as in the C
        incl    %ecx
        imull   $1233, %ecx, %eax
        shrl    $12, %eax               // t
        leaq    .Lpowers(%rip), %rdx
        cmpq    (%rdx,%rax,8), %rdi     // CF = sd < 10^t
        sbbl    $142, %eax
        retq
.Lilogb_infnan:
        cmpq    $1, %rdx                // CF = infinite
        sbbl    %eax, %eax
        leal    -0x7fffffff(%rax,%rax), %eax
        // eax = INT_MAX for an infinity, -INT_MAX for NaN
        retq
.Lilogb_zero:
        // a constant, which no operation waits for
        movl    $0x80000000, %eax       // INT_MIN
        retq

/* int da_ilogb(da x): floor(log10 |x|), x in rdi, result in eax. A
   normal sd, from DECADE_LO to DECADE_HI, has 16 or 17 digits:
   da_ilogb is exp - 142 + 15, plus 1 when sd reaches 10^16, one
   compare; the subnormal operands, whose significands span 16 decades,
   and the zero, infinite and NaN ones, out of line. */
        .globl  da_ilogb
        .type   da_ilogb, @function
da_ilogb:
        endbr64
        btrq    $63, %rdi               // pos
        movq    %rdi, %rax
        subq    .Ldecade_lo(%rip), %rax
        movq    %rax, %rdx
        shrq    $55, %rax
        // rax = exp for a normal x, 255 for an infinite or NaN one,
        // and 511 for a zero or subnormal one, pos - DECADE_LO then
        // wrapping around to above 2^64 - 2^55
        shlq    $9, %rdx                // (sd - DECADE_LO) << 9
        cmpb    $254, %al               // 511 is 255 in al too
        ja      .Lilogb_cold
        movabsq $(10000000000000000 - DECADE_LO) << 9, %rcx
        cmpq    %rcx, %rdx              // CF = sd < 10^16
        sbbl    $126, %eax              // exp - 142 + 16 - CF
        retq
	.cfi_endproc	/* phasic */

#endif

#ifdef __ELF__
        .section .note.GNU-stack, "", %progbits
#endif
