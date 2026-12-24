#!/bin/sh
# the differential test: the same session on the reference module and on MODULE, for each benchmark book. usage: diff.sh MODULE
N=/tmp/claude-0/s/032191005486/scratchpad/nbe; W=/tmp/claude-0/s/032191005486/scratchpad/work
for b in proofs_3200 defs_12800 generics_3200 compute_1600 trees_400; do
  grep "/$b\." $N/edits/jobs > $N/edits/$b.list
  [ -f $N/out.${REF:-reference}.$b ] || bun $N/session.ts $W/${REF:-reference}.wasm $W/$b.book $N/edits/$b.list > $N/out.${REF:-reference}.$b 2>/dev/null
  bun $N/session.ts $W/$1.wasm $W/$b.book $N/edits/$b.list > $N/out.$1.$b 2>$N/err.$1.$b
  echo "$b: $(wc -l < $N/out.$1.$b) steps, $(diff $N/out.${REF:-reference}.$b $N/out.$1.$b | grep -c '^<') differ, $(cat $N/err.$1.$b)"
done
