#!/bin/bash
# ask.sh NAME [LINES]: preflight, reduced book, our solver
cd WORKTREE; P=SCRATCH; D=${DIR:-src/Targets/Pair/proofs/link}
bun tools/bend-synth/preflight.ts $D/$1.bend | tail -15
said=$($P/try.sh $1)
if [ -n "$said" ]; then echo "$said"; exit 1; fi
PROGRAM=${PROGRAM-bin/solver.wasm} timeout 600 bun src/Solver/scripts/solve.ts $P/$1.bendtt ask 2>&1 | grep -v "^found\|^\[" | cut -c1-1200 > $P/$1.said; tail -${2:-25} $P/$1.said; grep -q ' found, .* refused, .* unknown' $P/$1.said || echo 'NO VERDICT LINE'
grep -oE '^def [A-Za-z0-9_.]+' $D/$1.bend | cut -c5- | while read d; do d=${d//_/__}; grep -q "_2f_${1//_/__}_3a_$d\b" $P/$1.bendtt || echo "NOT IN THE BOOK: $d"; done
