#!/bin/sh
# the 140 one-def edits of compute2/tf (60 true, 60 false, 20 back to true), m1 with the old host against MODULE with the new one. usage: tf.sh MODULE
W=/tmp/claude-0/s/032191005486/scratchpad/work; D=/tmp/claude-0/s/032191005486/scratchpad/compute3; T=/tmp/claude-0/s/032191005486/scratchpad/compute2/tf
for b in trees_400 compute_1600; do
  [ -f $D/tf.m1.on.$b ] || bun $D/session.ts p1 $W/m1.wasm $W/$b.book $T/$b.list > $D/tf.m1.on.$b 2>$D/tferr.m1.on.$b
  [ -f $D/tf.m1.off.$b ] || COMPUTE=0 bun $D/session.ts p1 $W/m1.wasm $W/$b.book $T/$b.list > $D/tf.m1.off.$b 2>$D/tferr.m1.off.$b
  bun $D/session.ts p2 $W/$1.wasm $W/$b.book $T/$b.list > $D/tf.$1.on.$b 2>$D/tferr.$1.on.$b
  COMPUTE=0 bun $D/session.ts p2 $W/$1.wasm $W/$b.book $T/$b.list > $D/tf.$1.off.$b 2>$D/tferr.$1.off.$b
  echo "$b: $(wc -l < $D/tf.m1.on.$b) steps ($(grep -c '^E.* 0' $D/tf.m1.on.$b) refused); on: $(diff $D/tf.m1.on.$b $D/tf.$1.on.$b | grep -c '^<') differ; off: $(diff $D/tf.m1.off.$b $D/tf.$1.off.$b | grep -c '^<') differ"
  echo "   m1 on:  $(cat $D/tferr.m1.on.$b)"; echo "   $1 on: $(cat $D/tferr.$1.on.$b)"; echo "   m1 off: $(cat $D/tferr.m1.off.$b)"; echo "   $1 off: $(cat $D/tferr.$1.off.$b)"
done
