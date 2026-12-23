#!/bin/sh
# usage: bench.sh RUNS MODULE... : least B and C in ms (and the mean of the least fifth of the runs) for each book, per module (interleaved)
W=/tmp/claude-0/s/032191005486/scratchpad/work; S=/tmp/claude-0/s/032191005486/scratchpad/speed3
cd /home/user/bend-bootstrap
runs=$1; shift
for b in ${BOOKS:-generics_3200 defs_12800 proofs_3200 compute_1600 trees_400}; do
  for m in "$@"; do : > $S/b.$m.$b; done
  i=0; while [ $i -lt $runs ]; do
    for m in "$@"; do bun src/Solver/scripts/drive.ts $W/$m.wasm B:$W/$b.book C | awk '{printf "%s ", $1} END {print ""}' >> $S/b.$m.$b; done
    i=$((i+1))
  done
  for m in "$@"; do echo "$b $m: $(sort -n $S/b.$m.$b | awk '{b[NR]=$1} END {k=int((NR+4)/5); for(i=1;i<=k;i++)s+=b[i]; printf "B %.0f (%.0f)", b[1], s/k}')  $(sort -n -k2 $S/b.$m.$b | awk '{c[NR]=$2} END {k=int((NR+4)/5); for(i=1;i<=k;i++)s+=c[i]; printf "C %.0f (%.0f)", c[1], s/k}')"; done
done
