CC = gcc
CFLAGS = -std=c11 -O2 -Wall -Wextra -Wno-parentheses -fno-math-errno

# The library is built without and with the inexact flag (see the
# README), and each test program is linked with both. da_addsub.o
# holds da_add and da_sub on x86-64 ELF targets, where dec-alpha.o
# leaves them out, and nothing elsewhere; da_mul_constants.o likewise
# holds da_mul_int64 and da_mul_q64 with the functions that call them
# with a constant, da_ln_of_log10 and the conversions between degrees
# and radians, left out of dec-alpha.o, da_log.o and da_sincos.o, and
# da_round.o da_round, da_wrap and the two functions that end in them,
# da_round_any_exp and da_of_uint64_and_biased_exp. None raises the
# flag, so the -inexact objects keep the C ones.
LIB = dec-alpha.o da_addsub.o da_mul_constants.o da_round.o \
      da_printing.o da_sincos.o da_log.o
LIB_INEXACT = dec-alpha-inexact.o da_printing-inexact.o \
              da_sincos-inexact.o da_log-inexact.o
TESTS = test-fixed test-fixed-inexact test-random test-random-inexact \
        test-math-random test-math-random-inexact

demo: demo.o $(LIB)
	$(CC) $(CFLAGS) -o $@ $^

test-fixed: test-fixed.o $(LIB)
	$(CC) $(CFLAGS) -o $@ $^

test-fixed-inexact: test-fixed.o $(LIB_INEXACT)
	$(CC) $(CFLAGS) -o $@ $^

test-random: test-random.o $(LIB)
	$(CC) $(CFLAGS) -o $@ $^ -lgmp

test-random-inexact: test-random.o $(LIB_INEXACT)
	$(CC) $(CFLAGS) -o $@ $^ -lgmp

test-math-random: test-math-random.o $(LIB)
	$(CC) $(CFLAGS) -o $@ $^ -lmpfr -lgmp

test-math-random-inexact: test-math-random.o $(LIB_INEXACT)
	$(CC) $(CFLAGS) -o $@ $^ -lmpfr -lgmp

da_addsub.o: da_addsub.S
	$(CC) $(CFLAGS) -c -o $@ $<

da_mul_constants.o: da_mul_constants.S
	$(CC) $(CFLAGS) -c -o $@ $<

da_round.o: da_round.S
	$(CC) $(CFLAGS) -c -o $@ $<

dec-alpha-inexact.o: dec-alpha.c
	$(CC) $(CFLAGS) -DDA_INEXACT -c -o $@ $<

da_printing-inexact.o: da_printing.c
	$(CC) $(CFLAGS) -DDA_INEXACT_PRINTF -c -o $@ $<

da_sincos-inexact.o: da_sincos.c
	$(CC) $(CFLAGS) -DDA_INEXACT -c -o $@ $<

da_log-inexact.o: da_log.c
	$(CC) $(CFLAGS) -DDA_INEXACT -c -o $@ $<

demo.o $(LIB) $(LIB_INEXACT) test-fixed.o test-random.o \
test-math-random.o: dec-alpha.h
$(LIB) $(LIB_INEXACT): da_internal.h
test-random.o test-math-random.o: test-random.h

gen_sincos: gen_sincos.c gen_approx.c
	$(CC) $(CFLAGS) -o $@ $(filter %.c,$^) -lmpfr -lgmp -lm

gen_log: gen_log.c gen_approx.c
	$(CC) $(CFLAGS) -o $@ $(filter %.c,$^) -lmpfr -lgmp -lm

gen_sincos gen_log: gen_approx.h

.PHONY: check clean
check: $(TESTS)
	./test-fixed
	./test-fixed-inexact
	./test-fixed print > print.out
	./test-fixed strings | cmp - print.out
	./test-random
	./test-random-inexact
	./test-math-random
	./test-math-random-inexact

clean:
	rm -f demo $(TESTS) gen_sincos gen_log *.o print.out
