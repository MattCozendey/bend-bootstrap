#!/bin/sh
# m1 with the old host against MODULE with the new host, path on and off, on the 380 edits. usage: diff.sh MODULE
N=/tmp/claude-0/s/032191005486/scratchpad/nbe; W=/tmp/claude-0/s/032191005486/scratchpad/work; D=/tmp/claude-0/s/032191005486/scratchpad/compute3
for b in ${BOOKS:-proofs_3200 defs_12800 generics_3200 compute_1600 trees_400}; do
  grep "/$b\." $N/edits/jobs > $D/$b.list
  [ -f $D/out.m1.on.$b ] || bun $D/session.ts p1 $W/m1.wasm $W/$b.book $D/$b.list > $D/out.m1.on.$b 2>$D/err.m1.on.$b
  [ -f $D/out.m1.off.$b ] || COMPUTE=0 bun $D/session.ts p1 $W/m1.wasm $W/$b.book $D/$b.list > $D/out.m1.off.$b 2>$D/err.m1.off.$b
  bun $D/session.ts p2 $W/$1.wasm $W/$b.book $D/$b.list > $D/out.$1.on.$b 2>$D/err.$1.on.$b
  COMPUTE=0 bun $D/session.ts p2 $W/$1.wasm $W/$b.book $D/$b.list > $D/out.$1.off.$b 2>$D/err.$1.off.$b
  echo "$b: $(wc -l < $D/out.m1.on.$b) steps; on: $(diff $D/out.m1.on.$b $D/out.$1.on.$b | grep -c '^<') differ; off: $(diff $D/out.m1.off.$b $D/out.$1.off.$b | grep -c '^<') differ; m1 on=off: $(diff $D/out.m1.on.$b $D/out.m1.off.$b | grep -c '^<')"
  echo "   m1 on:  $(cat $D/err.m1.on.$b)"; echo "   $1 on: $(cat $D/err.$1.on.$b)"; echo "   m1 off: $(cat $D/err.m1.off.$b)"; echo "   $1 off: $(cat $D/err.$1.off.$b)"
done
