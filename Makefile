CC = gcc
CFLAGS = -std=c11 -O2 -Wall -Wextra -Wno-parentheses
CXXFLAGS = -std=c++11 -O2 -Wall -Wextra -Wno-parentheses

# Clang precedes a 64-bit division whose divisor is not constant with
# a test of whether both operands fit in 32 bits, to use the shorter
# division then. The dividends here are significands of 2^32 or more
# but in subnormals: the test, the LLVM feature idivq-to-divl of
# x86, is turned off where the compiler compiles an empty file with
# it silently, Clang for x86, GCC rejecting -Xclang and Clang for
# other targets printing that it ignores the feature. make checks
# once, IDIVQ keeping the flags or nothing.
IDIVQ := -Xclang -target-feature -Xclang -idivq-to-divl
IDIVQ := $(if $(shell $(CC) $(IDIVQ) -c -x c /dev/null -o /dev/null \
                2>&1 || echo no),,$(IDIVQ))
CFLAGS += $(IDIVQ)

# The library is built without and with the inexact flag (see the
# README), and each test program is linked with both, but test-asm,
# which checks x86-64.o against the C of the second, renamed.
# da_compatibility.o, the functions of <math.h> that dec-alpha.h
# lacks, for dec-alpha.hpp, raises no flag itself and serves both.
# da_trig.o, the tables that da_direct_deg.o, da_direct_rad.o and
# da_inv_trig.o share, has no code and serves all three.
# x86-64.o holds da_mul_int64 and da_mul_q64 with the functions
# that call them with a constant, da_ln_of_log10 and the conversions
# between degrees and radians, da_twice and da_half, da_scaleup and
# da_scaledown, and da_round,
# da_wrap and the functions that end in them, da_add and da_sub, with
# da_min and
# da_max, which share da_add's NaN tail, da_mul, da_div and
# da_muldiv, which share da_round_any_exp,
# da_of_uint64_and_biased_exp and da_round_wide with the
# conversions from integers that end in them,
# da_of_uint64, da_of_int64, da_of_uint64_and_exp and
# da_of_int64_and_exp, da_quantize and int64_of_da, da_remainder,
# da_fma, da_succ, da_pred, da_compare and da_total_order, da_neg,
# da_abs and da_copysign, da_sqrt and da_root, which the arcsines and
# arccosines call too, int64_and_exp_of_da and da_ilogb, strtoda and
# da_to_string, da_acc_half and da_acc_times5, on x86-64 ELF targets
# and x86-64 macOS, where dec-alpha.o, da_log.o, da_direct_deg.o and
# da_acc.o leave them out, and nothing elsewhere. None raises the flag,
# so the -inexact objects keep the C ones.
LIB = dec-alpha.o x86-64.o da_printing.o da_direct_deg.o \
      da_direct_rad.o da_inv_trig.o da_trig.o da_log.o da_acc.o
LIB_INEXACT = dec-alpha-inexact.o da_printing-inexact.o \
              da_direct_deg-inexact.o da_direct_rad-inexact.o \
              da_inv_trig-inexact.o da_trig.o da_log-inexact.o \
              da_acc-inexact.o
# test-math-random, whose oracle is MPFR, is built and run where a
# program including mpfr.h links with it, which make checks once;
# make check HAVE_MPFR= leaves it out anyway.
HAVE_MPFR := $(shell echo 'int main(void) { return 0; }' | \
               $(CC) -include mpfr.h -x c -o /dev/null - -lmpfr -lgmp \
                 2>/dev/null && echo yes)
MATH_TESTS = $(if $(HAVE_MPFR),test-math-random test-math-random-inexact \
                               test-math-random-double)
# test-cpp20 is built and run where the C++ compiler accepts
# -std=c++20, which make checks once.
HAVE_CXX20 := $(shell $(CXX) -std=c++20 -fsyntax-only -x c++ /dev/null \
                2>/dev/null && echo yes)
CPP_TESTS = test-cpp14 $(if $(HAVE_CXX20),test-cpp20)
TESTS = test-fixed test-fixed-inexact test-random test-random-inexact \
        $(MATH_TESTS) test-asm
# The -inexact objects, which keep the C of the functions of x86-64.S,
# with every global name prefixed by ref_, definitions and references
# alike, by ref.h: the oracle of test-asm, linked beside the library.
REF = ref-dec-alpha.o ref-da_printing.o ref-da_direct_deg.o \
      ref-da_inv_trig.o ref-da_trig.o ref-da_log.o ref-da_acc.o

# On macOS, x86-64.o comes from x86-64-macOS.S, x86-64.S in the
# syntax of Mach-O, whose C symbols start with an underscore. It is
# committed and made again by to_macOS.sh after an edit of x86-64.S,
# not by make: after a clone, file times are those of the checkout,
# and a rule could ask for ocaml on a Mac that doesn't need it.
ifeq ($(shell uname -s),Darwin)
X86_64_S = x86-64-macOS.S
SYMBOL_PREFIX = _
else
X86_64_S = x86-64.S
SYMBOL_PREFIX =
endif

demo: demo.o $(LIB)
	$(CC) $(CFLAGS) -o $@ $^

# dec-alpha.hpp in C++14, for the literal suffix _da
demo-cpp: demo-cpp.cpp dec-alpha-cpp.o $(LIB)
	$(CXX) $(CXXFLAGS) -std=c++14 -o $@ $(filter %.cpp %.o,$^)

# dec-alpha.hpp in C++14, which has the literal suffix _da, and in
# C++20, which has <=>, to_chars and da_exactly, whose test needs the
# objects that raise the inexact flag
test-cpp14: test-cpp.cpp dec-alpha-cpp.o da_compatibility.o \
            hyperbolic.o $(LIB)
	$(CXX) $(CXXFLAGS) -std=c++14 -o $@ $(filter %.cpp %.o,$^)

test-cpp20: test-cpp.cpp dec-alpha-cpp.o da_compatibility.o \
            hyperbolic.o $(LIB_INEXACT)
	$(CXX) $(CXXFLAGS) -std=c++20 -o $@ $(filter %.cpp %.o,$^)

test-fixed: test-fixed.o hyperbolic.o da_compatibility.o $(LIB)
	$(CC) $(CFLAGS) -o $@ $^ -lm

test-fixed-inexact: test-fixed.o hyperbolic.o da_compatibility.o \
                    $(LIB_INEXACT)
	$(CC) $(CFLAGS) -o $@ $^ -lm

test-random: test-random.o da_compatibility.o $(LIB)
	$(CC) $(CFLAGS) -o $@ $^ -lgmp -lm

test-random-inexact: test-random.o da_compatibility.o $(LIB_INEXACT)
	$(CC) $(CFLAGS) -o $@ $^ -lgmp -lm

test-math-random: test-math-random.o hyperbolic.o \
                  da_compatibility-test.o $(LIB)
	$(CC) $(CFLAGS) -o $@ $^ -lmpfr -lgmp -lm

test-math-random-inexact: test-math-random.o hyperbolic.o \
                          da_compatibility-test.o $(LIB_INEXACT)
	$(CC) $(CFLAGS) -o $@ $^ -lmpfr -lgmp -lm

# da_compatibility.c calling, for the functions of <math.h> whose
# errors C does not bound, those that test-math-random.c defines.
da_compatibility-test.o: da_compatibility.c
	$(CC) $(CFLAGS) -DDA_TEST_MATH -c -o $@ $<

# The functions of da_compatibility.c that go through long double,
# with double instead, for a significand of 53 bits.
test-math-random-double: test-math-random-double.o hyperbolic.o \
                         da_compatibility-test-double.o $(LIB)
	$(CC) $(CFLAGS) -o $@ $^ -lmpfr -lgmp -lm

test-math-random-double.o: test-math-random.c
	$(CC) $(CFLAGS) -DDA_BINARY_FP_DOUBLE -c -o $@ $<

da_compatibility-test-double.o: da_compatibility.c
	$(CC) $(CFLAGS) -DDA_TEST_MATH -DDA_BINARY_FP_DOUBLE -c -o $@ $<

test-asm: test-asm.o $(LIB) $(REF)
	$(CC) $(CFLAGS) -o $@ $^ -lgmp

# A #define of ref_name for every global name of the -inexact
# objects, the defined ones having three fields in nm's output
ref.h: $(LIB_INEXACT)
	nm -g $^ | awk 'NF == 3 { n = $$3; sub(/^$(SYMBOL_PREFIX)/, "", n); \
	  print "#define", n, "ref_" n }' | sort -u > $@

x86-64.o: $(X86_64_S)
	$(CC) $(CFLAGS) -c -o $@ $<

INEXACT = -DDA_INEXACT
da_printing-inexact.o ref-da_printing.o: INEXACT = -DDA_INEXACT_PRINTF

%-inexact.o: %.c
	$(CC) $(CFLAGS) $(INEXACT) -c -o $@ $<

ref-%.o: %.c ref.h
	$(CC) $(CFLAGS) $(INEXACT) -include ref.h -c -o $@ $<

demo.o $(LIB) $(LIB_INEXACT) test-fixed.o test-random.o \
test-math-random.o test-math-random-double.o test-asm.o hyperbolic.o: \
  dec-alpha.h
demo-cpp test-cpp14 test-cpp20 dec-alpha-cpp.o: dec-alpha.h dec-alpha.hpp \
  da_compatibility.h hyperbolic.h
hyperbolic.o test-fixed.o test-math-random.o test-math-random-double.o: \
  hyperbolic.h
da_compatibility.o da_compatibility-test.o \
da_compatibility-test-double.o: dec-alpha.h da_internal.h \
  da_compatibility.h
test-fixed.o test-random.o test-math-random.o \
test-math-random-double.o: da_compatibility.h
$(LIB) $(LIB_INEXACT): da_internal.h
da_direct_deg.o da_direct_deg-inexact.o ref-da_direct_deg.o: da_trig.h
da_inv_trig.o da_inv_trig-inexact.o ref-da_inv_trig.o: da_trig.h
da_trig.o ref-da_trig.o: da_trig.h
da_direct_rad.o da_direct_rad-inexact.o: \
  da_trig.h
# da_sin, da_cos and da_tan, for every finite x, beside the functions
# of the medium range
da_direct_rad.o da_direct_rad-inexact.o: \
  CFLAGS += -DDA_RAD_FULLRANGE
test-random.o test-math-random.o test-math-random-double.o test-asm.o: \
  test-random.h
test-asm.o: da_internal.h

gen_trig: gen_trig.c gen_approx.c
	$(CC) $(CFLAGS) -o $@ $(filter %.c,$^) -lmpfr -lgmp -lm

gen_log: gen_log.c gen_approx.c
	$(CC) $(CFLAGS) -o $@ $(filter %.c,$^) -lmpfr -lgmp -lm

gen_trig gen_log: gen_approx.h

gen_root: gen_root.c
	$(CC) $(CFLAGS) -o $@ $^ -lmpfr -lgmp -lm

.PHONY: check clean
check: $(TESTS) demo-cpp $(CPP_TESTS)
	./test-fixed
	./test-fixed-inexact
	./test-fixed print > print.out
	./test-fixed strings | cmp - print.out
	./test-random
	./test-random-inexact
	for t in $(MATH_TESTS); do ./$$t || exit 1; done
	$(if $(HAVE_MPFR),,@echo "MPFR not found: test-math-random skipped")
	./test-asm
	for t in $(CPP_TESTS); do ./$$t || exit 1; done
	$(if $(HAVE_CXX20),,@echo "-std=c++20 not accepted: test-cpp20 skipped")
	$(CXX) $(CXXFLAGS) -fsyntax-only -x c++ dec-alpha.hpp
	for l in 0x10 017 1.00000000000000001 1e129 1e-143; do \
	  $(CXX) $(CXXFLAGS) -std=c++14 -fsyntax-only -DBAD_LITERAL=$$l \
	    test-cpp.cpp 2>&1 | grep -q '_da: ' || exit 1; \
	done
	for n in 3L 3LL 3u; do \
	  test `$(CXX) $(CXXFLAGS) -std=c++14 -fsyntax-only \
	    -DBAD_EXPONENT=$$n test-cpp.cpp 2>&1 \
	    | grep -c 'deleted function'` = 2 || exit 1; \
	done

clean:
	rm -f demo demo-cpp $(TESTS) test-cpp14 test-cpp20 \
	  gen_trig gen_log gen_root *.o \
	  print.out ref.h
