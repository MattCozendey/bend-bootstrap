#!/bin/sh
# usage: test.sh MODULE : all the differential tests of MODULE against q1
W=/tmp/claude-0/s/032191005486/scratchpad/work; S=/tmp/claude-0/s/032191005486/scratchpad/speed2; P=/tmp/claude-0/s/032191005486/scratchpad
cd /home/user/bend-bootstrap
m=$1
for b in generics_3200 defs_12800 proofs_3200 compute_1600 trees_400; do
  for mode in on off; do
    for x in q1 $m; do
      if [ $x = q1 ] && [ -f $S/c.q1.$mode.$b ]; then continue; fi
      if [ $mode = off ]; then COMPUTE=0 bun src/Solver/scripts/drive.ts $W/$x.wasm B:$W/$b.book C; else bun src/Solver/scripts/drive.ts $W/$x.wasm B:$W/$b.book C; fi | sed -e 's/^[0-9.]* ms\t//' > $S/c.$x.$mode.$b
    done
    cmp -s $S/c.q1.$mode.$b $S/c.$m.$mode.$b && echo "C $b $mode: same ($(tail -1 $S/c.$m.$mode.$b | cut -c1-60))" || echo "C $b $mode: DIFFER"
  done
done
H="B:$W/defs_12800.book C E:$W/edits/hot.bad.book E:$W/edits/hot.same.book E:$W/edits/hot.type.book E:$W/edits/hot.same.book"
for x in q1 $m; do
  if [ $x = q1 ] && [ -f $S/hot.q1 ]; then continue; fi
  bun src/Solver/scripts/drive.ts $W/$x.wasm $H > $S/hot.raw.$x; sed -e 's/^[0-9.]* ms\t//' $S/hot.raw.$x > $S/hot.$x
done
cmp -s $S/hot.q1 $S/hot.$m && echo "hot: same" || echo "hot: DIFFER"; cut -f1,3 $S/hot.raw.$m | cut -c1-90
REF=q1 sh $P/nbe/diff.sh $m
REF=q1 sh $P/nbe/laws.sh $m
sh $P/compute3/diff.sh $m | grep -v "^   "
