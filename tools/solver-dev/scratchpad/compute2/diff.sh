#!/bin/sh
# the differential test of nbe/diff.sh with the host's part: n1 (old protocol) against MODULE with the compute path on and off. usage: diff.sh MODULE
N=/tmp/claude-0/s/032191005486/scratchpad/nbe; W=/tmp/claude-0/s/032191005486/scratchpad/work; C2=/tmp/claude-0/s/032191005486/scratchpad/compute2
for b in proofs_3200 defs_12800 generics_3200 compute_1600 trees_400; do
  grep "/$b\." $N/edits/jobs > $C2/$b.list
  [ -f $C2/out.n1.$b ] || OLD=1 bun $C2/session.ts $W/n1.wasm $W/$b.book $C2/$b.list > $C2/out.n1.$b 2>$C2/err.n1.$b
  bun $C2/session.ts $W/$1.wasm $W/$b.book $C2/$b.list > $C2/out.$1.on.$b 2>$C2/err.$1.on.$b
  COMPUTE=0 bun $C2/session.ts $W/$1.wasm $W/$b.book $C2/$b.list > $C2/out.$1.off.$b 2>$C2/err.$1.off.$b
  echo "$b: $(wc -l < $C2/out.n1.$b) steps; on: $(diff $C2/out.n1.$b $C2/out.$1.on.$b | grep -c '^<') differ, $(cat $C2/err.$1.on.$b); off: $(diff $C2/out.n1.$b $C2/out.$1.off.$b | grep -c '^<') differ, $(cat $C2/err.$1.off.$b); n1: $(cat $C2/err.n1.$b)"
done
