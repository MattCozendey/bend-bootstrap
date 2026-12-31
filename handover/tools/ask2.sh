#!/bin/bash
# ask2.sh NAME (in roles/proofs, or a path in src/) : from the repo root. The book of only what the file reaches, laws with their proofs, judged by our solver
# -> .cache/ask/NAME.said and NAME.bendtt. About 1 minute, against 5 for tools/check.ts. A file use-NAME.txt beside this script gives a template its use.
H=$(cd "$(dirname "$0")" && pwd); W=$PWD; S=$W/.cache/ask; mkdir -p $S
case $1 in */*) f=src/${1%.bend}.bend;; *) f=src/Targets/shared/roles/proofs/${1%.bend}.bend;; esac; n=$(basename $f .bend); L=$S/shk-$n
bun tools/bend-synth/preflight.ts $f | grep -v "PREFLIGHT OK" | tail -15
extra=; [ -f $H/use-$n.txt ] && extra=src/Targets/Wasm/tuning.bend
bun $H/shake.ts $W $L $f $extra
[ -f $H/use-$n.txt ] && { sed -i 's/ as M0$/ as M/' $L/root.bend; cat $H/use-$n.txt >> $L/root.bend; }
rm -f $S/$n.bendtt; UNCHECKED=1 timeout 400 bun tools/compile.ts $L/root.bend $S/$n.bendtt 2>&1 | cut -c1-1500
[ -s $S/$n.bendtt ] || { echo "NO BOOK"; exit 1; }
PROGRAM=bin/solver.wasm timeout ${T:-900} bun src/Solver/scripts/solve.ts $S/$n.bendtt ask 2>&1 | grep -v "^found\|^\[" | cut -c1-${WIDTH:-1500} > $S/$n.said; tail -${2:-25} $S/$n.said; grep -q ' found, .* refused, .* unknown' $S/$n.said || echo 'NO VERDICT LINE'
grep -oE '^def [A-Za-z0-9_.]+' $W/$f | cut -c5- | while read d; do e=${d//_/__}; grep -q "$e\b" $S/$n.bendtt || echo "NOT IN THE BOOK: $d"; done
