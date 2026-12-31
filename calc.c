/* A calculator in reverse Polish notation: each argument is a number,
   pushed on a stack, or an operation on the numbers at the top of the
   stack. At the end, the stack holds at most one number, which is
   printed as by `.`.

     calc 0.1 0.2 + 0.3 =                        1
     calc 1 dup cos + dup cos + dup cos + 2 x    3.1415926535897932
     calc ticks 0.5 cos cos cos ticks rot - .    the ticks taken, then
                                                 0.8026851006823349

   The arguments are translated to one byte of code each before
   anything runs, so that the time between two ticks is that of the
   computation. Built with -DDECIMAL64, the same program computes with
   _Decimal64 instead, through calc-decimal64.h. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#if defined __x86_64__ || defined __i386__
#include <x86intrin.h>
#endif

// For comparing the two decimal systems:

#ifdef DECIMAL64
#include "calc-decimal64.h"
#else
#include "dec-alpha.h"
#endif

enum { LIT, ADD, SUB, MUL, DIV, EQ, FMA, MULDIV, SQRT, FIX, SIN, COS,
       EXP, LN, DEG, RAD, DUP, DROP, SWAP, ROT, DOT, TICKS, NOPS };

/* Each operation, with how many numbers it takes from the top of the
   stack and how many it leaves there. */
static const struct { char name[7]; signed char in, out; } ops[] = {
  [LIT] = {"", 0, 1},      /* a number */
  [ADD] = {"+", 2, 1},     /* x y -> x + y */
  [SUB] = {"-", 2, 1},     /* x y -> x - y */
  [MUL] = {"x", 2, 1},     /* x y -> x * y, x since * is the shell's */
  [DIV] = {"/", 2, 1},     /* x y -> x / y */
  [EQ] = {"=", 2, 1},      /* x y -> 1 if x = y, else 0 */
  [FMA] = {"fma", 3, 1},   /* x y z -> x * y + z, rounded once */
  [MULDIV] = {"muldiv", 3, 1}, /* x y z -> x * y / z, rounded once */
  [SQRT] = {"sqrt", 1, 1},
  [FIX] = {"fix", 2, 1},   /* x n -> x rounded to n decimal places */
  [SIN] = {"sin", 1, 1},   /* in radians */
  [COS] = {"cos", 1, 1},
  [EXP] = {"exp", 1, 1},
  [LN] = {"ln", 1, 1},
  [DEG] = {"deg", 1, 1},   /* radians -> degrees, x * 180 / pi */
  [RAD] = {"rad", 1, 1},   /* degrees -> radians, x * pi / 180 */
  [DUP] = {"dup", 1, 2},   /* x -> x x */
  [DROP] = {"drop", 1, 0},
  [SWAP] = {"swap", 2, 2}, /* x y -> y x */
  [ROT] = {"rot", 3, 3},   /* x y z -> y z x */
  [DOT] = {".", 1, 0},     /* x -> , printing x on a line */
  [TICKS] = {"ticks", 0, 1},
};

static uint64_t ns(void)
{
  struct timespec t;
  timespec_get(&t, TIME_UTC);
  return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
}

/* The time-stamp counter where there is one, nanoseconds elsewhere. */
static uint64_t now(void)
{
#if defined __x86_64__ || defined __i386__
  _mm_lfence();   /* after what came before */
  uint64_t t = __rdtsc();
  _mm_lfence();   /* and before what follows */
  return t;
#else
  return ns();
#endif
}

/* x rounded to n decimal places, ties to even, n being rounded to an
   integer and kept in the range that da_quantize takes. */
static da fix(da x, da n)
{
  int64_t k = int64_of_da(n, 0, DA_TIES_TO_EVEN);
  k = k < -(1 << 29) ? -(1 << 29) : k > 1 << 29 ? 1 << 29 : k;
  return da_quantize(x, (int)-k, DA_TIES_TO_EVEN);
}

/* Where warm_up leaves its result, so that its work is not optimised
   away. */
static volatile da sink;

/* Spins until the processor runs at full speed, which power saving
   lowers between programs: until a fixed piece of work has stopped
   getting faster for 30 ms. The clock may step up only every 20 ms,
   and take 50 ms to reach full speed. The work calls the operations,
   which brings their code and tables into the caches. */
static void warm_up(void)
{
  da x = da_of_int64(1), two = da_of_int64(2);
  da digits = da_of_int64(15);
  uint64_t best = UINT64_MAX, t = ns(), last = t;
  while (t - last < 30000000) {
    for (int i = 0; i < 100; i++) {
      da s = da_sin(x), c = da_cos(x);
      da y = da_log(da_exp(da_fma(s, s, da_mul(c, c))));
      y = da_div(da_sub(da_add(x, two), y), two);
      x = fix(da_sqrt(y), digits);
    }
    uint64_t u = ns();
    if (u - t < best - best / 32) {
      best = u - t;
      last = u;
    }
    t = u;
  }
  sink = x;
}

int main(int argc, char **argv)
{
  int n = argc - 1;
  unsigned char *code = malloc(n + 1);
  da *lits = calloc(n + 1, sizeof *lits);
  if (!code || !lits)
    return EXIT_FAILURE;

  /* Translation, which checks the depth of the stack, so that running
     needs no check. */
  int depth = 0, max = 0, nlits = 0;
  _Bool timed = 0;
  for (int i = 0; i < n; i++) {
    const char *arg = argv[i + 1];
    int op = ADD;
    while (op < NOPS && strcmp(arg, ops[op].name))
      op++;
    if (op == NOPS) {
      char *end;
      lits[nlits++] = strtoda(arg, &end);
      if (end == arg || *end) {
        fprintf(stderr, "calc: %s: neither number nor operation\n",
                arg);
        return EXIT_FAILURE;
      }
      op = LIT;
    }
    if (depth < ops[op].in) {
      fprintf(stderr, "calc: %s needs %d number%s on the stack\n", arg,
              ops[op].in, ops[op].in == 1 ? "" : "s");
      return EXIT_FAILURE;
    }
    depth += ops[op].out - ops[op].in;
    if (depth > max)
      max = depth;
    code[i] = (unsigned char)op;
    if (op == TICKS)
      timed = 1;
  }
  if (depth > 1) {
    fprintf(stderr, "calc: %d numbers left on the stack\n", depth);
    return EXIT_FAILURE;
  }
  /* The number left, if any, is printed by a last `.`. */
  if (depth)
    code[n++] = DOT;

  /* st[0] is not used: top starts there, below the first number. */
  da *st = calloc(max + 1, sizeof *st), *top = st;
  if (!st)
    return EXIT_FAILURE;
  const da *lit = lits;
  if (timed)
    warm_up();
  uint64_t start = now();
  for (int i = 0; i < n; i++)
    switch (code[i]) {
    case LIT: top[1] = *lit; top++; lit++; break;
    case ADD: top--; top[0] = da_add(top[0], top[1]); break;
    case SUB: top--; top[0] = da_sub(top[0], top[1]); break;
    case MUL: top--; top[0] = da_mul(top[0], top[1]); break;
    case DIV: top--; top[0] = da_div(top[0], top[1]); break;
    case EQ:
      top--;
      top[0] = da_of_int64(da_compare(top[0], top[1]) == 0);
      break;
    case FMA: top -= 2; top[0] = da_fma(top[0], top[1], top[2]); break;
    case MULDIV:
      top -= 2;
      top[0] = da_muldiv(top[0], top[1], top[2]);
      break;
    case SQRT: top[0] = da_sqrt(top[0]); break;
    case FIX: top--; top[0] = fix(top[0], top[1]); break;
    case SIN: top[0] = da_sin(top[0]); break;
    case COS: top[0] = da_cos(top[0]); break;
    case EXP: top[0] = da_exp(top[0]); break;
    case LN: top[0] = da_log(top[0]); break;
    case DEG: top[0] = da_degrees_of_radians(top[0]); break;
    case RAD: top[0] = da_radians_of_degrees(top[0]); break;
    case DUP: top[1] = top[0]; top++; break;
    case DROP: top--; break;
    case SWAP: {
      da x = top[-1];
      top[-1] = top[0];
      top[0] = x;
      break;
    }
    case ROT: {
      da x = top[-2];
      top[-2] = top[-1];
      top[-1] = top[0];
      top[0] = x;
      break;
    }
    case DOT: {
      char buf[DA_STRING_SIZE];
      da_to_string(buf, top[0]);
      puts(buf);
      top--;
      break;
    }
    case TICKS:
      /* since start, which keeps it exact for months */
      top[1] = da_of_uint64(now() - start);
      top++;
      break;
    }
  return 0;
}
