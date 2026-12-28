# Where make install puts the library: archives in libdir and
# headers in pkgincludedir, as in #include <dec-alpha/dec-alpha.h>,
# below DESTDIR for a staged install.
prefix = /usr/local
exec_prefix = $(prefix)
libdir = $(exec_prefix)/lib
includedir = $(prefix)/include
pkgincludedir = $(includedir)/dec-alpha
INSTALL = install
INSTALL_DATA = $(INSTALL) -m 644

CC = gcc

# -march=native, where $(CC) accepts it: on x86-64 with BMI1, BMI2 and
# LZCNT, it selects x86-64.S (see internal.h). A build for other
# machines, such as a distribution's, sets CFLAGS and CXXFLAGS on
# make's command line with the -march of its baseline instead.
NATIVE := $(if $(shell $(CC) -march=native -c -x c /dev/null \
                 -o /dev/null 2>&1 || echo no),,-march=native)
CFLAGS = -std=c11 -O2 -Wall -Wextra -Wno-parentheses $(NATIVE)
CXXFLAGS = -std=c++11 -O2 -Wall -Wextra -Wno-parentheses $(NATIVE)

# Clang precedes a 64-bit division whose divisor is not constant with
# a test of whether both operands fit in 32 bits, to use the shorter
# division then. The dividends here are significands of 2^32 or more:
# the test is at best useless and at worst (some subnormals in the
# computations) predicts badly.
# The following detects if it is present and turns it off if it is.
# override keeps it, and DA_RAD_FULLRANGE below, when CFLAGS is given
# on make's command line.
IDIVQ := -Xclang -target-feature -Xclang -idivq-to-divl
IDIVQ := $(if $(shell $(CC) $(IDIVQ) -c -x c /dev/null -o /dev/null \
                2>&1 || echo no),,$(IDIVQ))
override CFLAGS += $(IDIVQ)

# The library is built without the inexact flag and with it, with
# none and both of its macros (see README.md). Most test programs are
# built twice, once with each.
# compatibility.o, the functions of <math.h> that dec-alpha.h lacks,
# for dec-alpha.hpp, raises no flag itself and serves both. trig.o,
# the tables that direct_deg.o, direct_rad.o and inv_trig.o share, has
# no code and serves all three. x86-64.o holds the inexact-flag-less
# versions of all of dec-alpha.c and of da_acc_half and da_acc_times5
# from acc.c, plus a couple of functions, implemented by fallthrough
# or a jump, since these are so small anyway: da_ln_of_log10,
# da_degrees_of_radians and da_radians_of_degrees.
LIB = dec-alpha.o x86-64.o printing.o direct_deg.o \
      direct_rad.o inv_trig.o trig.o log.o acc.o
LIB_INEXACT = dec-alpha-inexact.o printing-inexact.o \
              direct_deg-inexact.o direct_rad-inexact.o \
              inv_trig-inexact.o trig.o log-inexact.o \
              acc-inexact.o

# The library as archives, of which a program links only the members
# it needs: libdec-alpha.a or libdec-alpha-inexact.a, the choice of
# the inexact flag, each with compatibility.o and hyperbolic.o,
# which raise no flag themselves, and libdec-alpha++.a, the part of
# dec-alpha.hpp that is not inline, compiled for the C++ library of
# $(CXX), which a C++ program links before the other:
# -ldec-alpha++ -ldec-alpha.
ARCHIVES = libdec-alpha.a libdec-alpha-inexact.a libdec-alpha++.a
HEADERS = dec-alpha.h dec-alpha.hpp compatibility.h hyperbolic.h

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

# The -inexact objects, which keep the C versions of all functions
# with every global name prefixed by ref_, definitions and references
# alike, by ref.h: the oracle of test-asm, linked beside the library.
REF = ref-dec-alpha.o ref-printing.o ref-direct_deg.o \
      ref-inv_trig.o ref-trig.o ref-log.o ref-acc.o

# On macOS, x86-64.o comes from x86-64-macOS.S, x86-64.S in the
# syntax of Mach-O, whose C symbols start with an underscore. It is
# committed and made again by make macOS-asm after an edit of
# x86-64.S or to_macOS.ml, a phony target that no build depends on,
# in order to save a dependency on OCaml for mac users.
ifeq ($(shell uname -s),Darwin)
X86_64_S = x86-64-macOS.S
SYMBOL_PREFIX = _
else
X86_64_S = x86-64.S
SYMBOL_PREFIX =
endif

demo: demo.o $(LIB)
	$(CC) $(CFLAGS) -o $@ $^

calc: calc.o libdec-alpha.a
	$(CC) $(CFLAGS) -o $@ $^

# ar r would keep the members of an older archive that are no longer
# listed.
libdec-alpha.a: $(LIB) compatibility.o hyperbolic.o
libdec-alpha-inexact.a: $(LIB_INEXACT) compatibility.o hyperbolic.o
libdec-alpha++.a: dec-alpha-cpp.o
$(ARCHIVES):
	rm -f $@
	$(AR) rcs $@ $^

# dec-alpha.hpp in C++14, for the literal suffix _da
demo-cpp: demo-cpp.cpp dec-alpha-cpp.o $(LIB)
	$(CXX) $(CXXFLAGS) -std=c++14 -o $@ $(filter %.cpp %.o,$^)

# dec-alpha.hpp in C++14, which has the literal suffix _da, and in
# C++20, which has <=>, to_chars and da_exactly, whose test needs the
# objects that raise the inexact flag
test-cpp14: test-cpp.cpp dec-alpha-cpp.o compatibility.o \
            hyperbolic.o $(LIB)
	$(CXX) $(CXXFLAGS) -std=c++14 -o $@ $(filter %.cpp %.o,$^)

test-cpp20: test-cpp.cpp dec-alpha-cpp.o compatibility.o \
            hyperbolic.o $(LIB_INEXACT)
	$(CXX) $(CXXFLAGS) -std=c++20 -o $@ $(filter %.cpp %.o,$^)

test-fixed: test-fixed.o hyperbolic.o compatibility.o $(LIB)
	$(CC) $(CFLAGS) -o $@ $^ -lm

test-fixed-inexact: test-fixed.o hyperbolic.o compatibility.o \
                    $(LIB_INEXACT)
	$(CC) $(CFLAGS) -o $@ $^ -lm

test-random: test-random.o compatibility.o $(LIB)
	$(CC) $(CFLAGS) -o $@ $^ -lgmp -lm

test-random-inexact: test-random.o compatibility.o $(LIB_INEXACT)
	$(CC) $(CFLAGS) -o $@ $^ -lgmp -lm

test-math-random: test-math-random.o hyperbolic.o \
                  compatibility-test.o $(LIB)
	$(CC) $(CFLAGS) -o $@ $^ -lmpfr -lgmp -lm

test-math-random-inexact: test-math-random.o hyperbolic.o \
                          compatibility-test.o $(LIB_INEXACT)
	$(CC) $(CFLAGS) -o $@ $^ -lmpfr -lgmp -lm

# compatibility.c calling, for the functions of <math.h> whose
# errors C does not bound, those that test-math-random.c defines.
compatibility-test.o: compatibility.c
	$(CC) $(CFLAGS) -DDA_TEST_MATH -c -o $@ $<

# The functions of compatibility.c that go through long double,
# with double instead, for a significand of 53 bits.
test-math-random-double: test-math-random-double.o hyperbolic.o \
                         compatibility-test-double.o $(LIB)
	$(CC) $(CFLAGS) -o $@ $^ -lmpfr -lgmp -lm

test-math-random-double.o: test-math-random.c
	$(CC) $(CFLAGS) -DDA_BINARY_FP_DOUBLE -c -o $@ $<

compatibility-test-double.o: compatibility.c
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

INEXACT = -DDA_INEXACT -DDA_INEXACT_PRINTF

%-inexact.o: %.c
	$(CC) $(CFLAGS) $(INEXACT) -c -o $@ $<

ref-%.o: %.c ref.h
	$(CC) $(CFLAGS) $(INEXACT) -include ref.h -c -o $@ $<

demo.o calc.o $(LIB) $(LIB_INEXACT) test-fixed.o test-random.o \
test-math-random.o test-math-random-double.o test-asm.o hyperbolic.o: \
  dec-alpha.h
demo-cpp test-cpp14 test-cpp20 dec-alpha-cpp.o: dec-alpha.h dec-alpha.hpp \
  compatibility.h hyperbolic.h
hyperbolic.o test-fixed.o test-math-random.o test-math-random-double.o: \
  hyperbolic.h
compatibility.o compatibility-test.o \
compatibility-test-double.o: dec-alpha.h internal.h compatibility.h
test-fixed.o test-random.o test-math-random.o \
test-math-random-double.o: compatibility.h
$(LIB) $(LIB_INEXACT): internal.h
direct_deg.o direct_deg-inexact.o ref-direct_deg.o: trig.h
inv_trig.o inv_trig-inexact.o ref-inv_trig.o: trig.h
trig.o ref-trig.o: trig.h
direct_rad.o direct_rad-inexact.o: trig.h
# da_sin, da_cos and da_tan, for every finite x, beside the functions
# of the medium range
direct_rad.o direct_rad-inexact.o: \
  override CFLAGS += -DDA_RAD_FULLRANGE
test-random.o test-math-random.o test-math-random-double.o test-asm.o: \
  test-random.h
test-asm.o: internal.h

gen_trig: gen_trig.c gen_approx.c
	$(CC) $(CFLAGS) -o $@ $(filter %.c,$^) -lmpfr -lgmp -lm

gen_log: gen_log.c gen_approx.c
	$(CC) $(CFLAGS) -o $@ $(filter %.c,$^) -lmpfr -lgmp -lm

gen_trig gen_log: gen_approx.h

gen_root: gen_root.c
	$(CC) $(CFLAGS) -o $@ $^ -lmpfr -lgmp -lm

# The arguments of da_mul_q64_prepared for the constants on its command
# line, which programs that use the library may need too. It links with
# the library only to check itself, by ./prepare_constant test.
prepare_constant: prepare_constant.o libdec-alpha.a
	$(CC) $(CFLAGS) -o $@ $^ -lgmp

prepare_constant.o: dec-alpha.h test-random.h

.PHONY: check clean install uninstall macOS-asm
check: $(TESTS) prepare_constant demo-cpp $(CPP_TESTS)
	./test-fixed
	./test-fixed-inexact
	./test-fixed print > print.out
	./test-fixed strings | cmp - print.out
	./test-random
	./test-random-inexact
	for t in $(MATH_TESTS); do ./$$t || exit 1; done
	$(if $(HAVE_MPFR),,@echo "MPFR not found: test-math-random skipped")
	./test-asm
	./prepare_constant test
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

install: $(ARCHIVES)
	$(INSTALL) -d $(DESTDIR)$(libdir) $(DESTDIR)$(pkgincludedir)
	$(INSTALL_DATA) $(ARCHIVES) $(DESTDIR)$(libdir)
	$(INSTALL_DATA) $(HEADERS) $(DESTDIR)$(pkgincludedir)

uninstall:
	rm -f $(ARCHIVES:%=$(DESTDIR)$(libdir)/%) \
	  $(HEADERS:%=$(DESTDIR)$(pkgincludedir)/%)
	-rmdir $(DESTDIR)$(pkgincludedir)

macOS-asm:
	ocaml to_macOS.ml x86-64.S > x86-64-macOS.S.tmp
	mv x86-64-macOS.S.tmp x86-64-macOS.S

clean:
	rm -f demo demo-cpp calc $(TESTS) test-cpp14 test-cpp20 $(ARCHIVES) \
	  gen_trig gen_log gen_root prepare_constant *.o \
	  print.out ref.h
