#!/bin/sh
# Compare the two versions of da_succ and da_pred in x86-64.S
# and write findings to bench_succ_pred.txt: run on
# a quiet machine and send that file back.
#
#   sh bench_succ_pred.sh        (from anywhere; CPU=n picks the CPU)
#
# v2: m in rsi, and the overlap through CF. v1 had m in r9 and the
# overlap through a movabsq to r9 whose immediate was da_succ's entry.
#
# The versions: by default da_pred sets m and jumps to da_succ's body;
# with DA_SUCC_OVERLAP da_succ runs into da_pred instead, through a
# xorq to r11, which clears CF, whose immediate is da_pred's endbr64
# and stc (see comment in x86-64.S). The same bytes then decode two
# ways.
#
# Each version is built at 8 alignments, a pad of 0 to 56 bytes before
# the entries, so that no result is the accident of one phase. The
# 2-byte xchg of the DA_SUCC_OVERLAP version keeps the body where the
# other version has it. perf counts core cycles, so the
# CPU frequency does not matter; another load on the CPU or on its SMT
# sibling does.
#
# Needs: x86-64 Linux, gcc, perf with /proc/sys/kernel/perf_event_paranoid
# at 2 or less, taskset (util-linux). Builds in a temporary directory
# and changes nothing in this one but bench_succ_pred.txt.
#
# Cycles per call, least, median and greatest of the 8 pads.
# v1 on i7-1185G7 (Tiger Lake, Willow Cove):
#            succ            pred            alternating     alt. signs
#   jmp      4.67 7.07 7.31  6.01 7.13 8.56  4.95 5.53 6.10  4.96 5.53 6.12
#   overlap  6.67 7.14 7.34  6.04 6.14 6.21  6.68 6.87 7.02  6.68 6.88 7.02
# v2 on Xeon Gold 6312U (Ice Lake):
#            succ            pred            alternating     alt. signs
#   jmp      4.58 6.14 7.01  5.92 6.54 7.61  4.81 5.51 5.51  4.76 5.51 5.51
#   overlap  6.66 6.89 6.98  5.43 6.50 6.50  6.63 6.78 7.18  6.64 6.78 7.24
set -e
cd "$(dirname "$0")"
D=$PWD
OUT=$D/bench_succ_pred.txt
CPU=${CPU:-2}

die() { echo "bench_succ_pred: $*" >&2; exit 1; }
[ "$(uname -m)" = x86_64 ] || die "needs x86-64 Linux"
for t in gcc perf taskset awk sed; do
  command -v $t > /dev/null || die "needs $t: on Debian or Ubuntu,
  sudo apt install gcc linux-tools-common linux-tools-\$(uname -r) \
    util-linux"
done
p=$(cat /proc/sys/kernel/perf_event_paranoid)
[ "$p" -le 2 ] || die "perf_event_paranoid is $p; perf needs 2 or less:
  sudo sysctl kernel.perf_event_paranoid=2"
perf stat -e cycles:u true > /dev/null 2>&1 \
  || die "perf cannot count cycles:u here"
taskset -c $CPU true 2> /dev/null || die "no CPU $CPU: set CPU=n"

W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
model=$(awk -F': ' '/^model name/ { print $2; exit }' /proc/cpuinfo)
case $(awk -F': ' '/^vendor_id/ { print $2; exit }' /proc/cpuinfo) in
  AuthenticAMD) ;;
  *) echo "bench_succ_pred: not an AMD CPU ($model): running anyway" >&2 ;;
esac

cat > "$W/bench.c" <<'EOF'
/* mode 0: da_succ alone, 1: da_pred alone, 2: in turn, positive
   operands, 3: in turn, random signs; 9: a checksum of both on
   operands of every kind, for comparing the two versions. */
#include "dec-alpha.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#define N 4096
static da xs[N];
static uint64_t s = 88172645463325252u;
static uint64_t rnd(void) {
  s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s;
}
int main(int argc, char **argv) {
  int mode = atoi(argv[1]);
  long reps = argc > 2 ? atol(argv[2]) : 20000;
  for (int i = 0; i < N; i++) {
    xs[i].r = DA_DECADE_LO + (rnd() >> 8) % (8 * DA_DECADE_LO)
              + ((uint64_t)(100 + rnd() % 40) << 55);
    if (mode >= 3) xs[i].r |= rnd() & 1ull << 63;
  }
  if (mode == 9) {
    static const uint64_t special[] = { 0, 1, 2, DA_DECADE_LO - 1,
      DA_DECADE_LO, DA_R_INFINITY - 1, DA_R_INFINITY, DA_R_NAN };
    for (int i = 0; i < 8; i++) {
      xs[2 * i].r = special[i]; xs[2 * i + 1].r = special[i] | 1ull << 63;
    }
    uint64_t sum = 0;
    for (int i = 0; i < N; i++)
      sum = sum * 31 + da_succ(xs[i]).r, sum = sum * 31 + da_pred(xs[i]).r;
    printf("%016llx\n", (unsigned long long)sum);
    return 0;
  }
  uint64_t acc = 0;
  for (long rep = 0; rep < reps; rep++)
    for (int i = 0; i < N; i++)
      if (mode == 0) acc += da_succ(xs[i]).r + da_succ(xs[i ^ 1]).r;
      else if (mode == 1) acc += da_pred(xs[i]).r + da_pred(xs[i ^ 1]).r;
      else acc += da_succ(xs[i]).r + da_pred(xs[i]).r;
  return acc == 42;
}
EOF
F="-std=c11 -O2"
gcc $F -I"$D" -c -o "$W/bench.o" "$W/bench.c"
PADS="0 8 16 24 32 40 48 56"
for pad in $PADS; do
  if [ $pad = 0 ]; then cp x86-64.S "$W/x$pad.S"
  else
    sed "/^#ifdef DA_SUCC_OVERLAP\$/i\\
        .skip   $pad, 0xcc
" x86-64.S > "$W/x$pad.S"
  fi
  grep -q "^#ifdef DA_SUCC_OVERLAP\$" "$W/x$pad.S" \
    || die "x86-64.S has no #ifdef DA_SUCC_OVERLAP"
  gcc $F -c -o "$W/jmp$pad.o" "$W/x$pad.S"
  gcc $F -DDA_SUCC_OVERLAP -c -o "$W/overlap$pad.o" "$W/x$pad.S"
  for v in jmp overlap; do
    gcc -o "$W/$v$pad" "$W/bench.o" "$W/$v$pad.o"
  done
done

# the two versions must give the same results
ref=$("$W/jmp0" 9)
for pad in $PADS; do for v in jmp overlap; do
  [ "$("$W/$v$pad" 9)" = "$ref" ] || die "$v at pad $pad differs from jmp"
done; done

cycles() {  # the least cycles:u of 3 runs of "$@" on $CPU
  for r in 1 2 3; do
    taskset -c $CPU perf stat -x, -e cycles:u "$@" 2>&1 > /dev/null \
      | awk -F, '$3 == "cycles:u" { print $1 }'
  done | sort -n | head -1
}
calls=$((2 * 4096 * 20000))
{
  echo "bench_succ_pred v2 (m in rsi, overlap through CF)"
  echo "$model, CPU $CPU, $(date '+%Y-%m-%d %H:%M')"
  echo "kernel $(uname -r); $(gcc --version | head -1); $(perf --version)"
  echo "results agree: checksum $ref"
  echo
  echo "cycles per call, least of 3 runs"
  printf "%-8s %4s %8s %8s %12s %11s\n" \
    version pad succ pred alternating "alt. signs"
} | tee "$OUT"
for pad in $PADS; do for v in jmp overlap; do
  line=$(printf "%-8s %4d" $v $pad)
  for m in 0 1 2 3; do
    line="$line $(awk -v c="$(cycles "$W/$v$pad" $m)" -v n=$calls \
                    'BEGIN { printf "%8.3f", c / n }')"
  done
  echo "$line" | awk '{ printf "%-8s %4s %8s %8s %12s %11s\n",
                               $1, $2, $3, $4, $5, $6 }'
done; done | tee -a "$OUT"

# where the uops come from, alternating, pad 24: the events that this
# perf knows, of Zen's and of Intel's names
E=
for e in de_src_op_disp.op_cache de_src_op_disp.x86_decoder \
         de_src_op_disp.decoder op_cache_hit_miss.op_cache_hit \
         op_cache_hit_miss.op_cache_miss \
         de_dis_uops_from_decoder.opcache_dispatched \
         de_dis_uops_from_decoder.decoder_dispatched \
         ic_tag_hit_miss.instruction_cache_miss \
         idq.dsb_uops idq.mite_uops dsb2mite_switches.count; do
  perf stat -x, -e $e:u true > /dev/null 2>&1 && E="$E${E:+,}$e:u"
done
{
  echo
  if [ -n "$E" ]; then
    echo "front-end events, alternating, pad 24 (counts for one run)"
    for v in jmp overlap; do
      taskset -c $CPU perf stat -x, -e "$E" "$W/${v}24" 2 2>&1 \
          > /dev/null \
        | awk -F, -v v=$v \
            'NF > 2 { printf "%-8s %-50s %15s\n", v, $3, $1 }'
    done
  else
    n=$(perf list 2> /dev/null | grep -c -i -E 'op_cache|opcache')
    echo "no front-end event known to this perf;" \
         "it lists $n op-cache events"
  fi
} | tee -a "$OUT"
echo
echo "bench_succ_pred: written to $OUT; please send that file back."
