#!/bin/bash
# restsmall.sh NAME: the small book of one proof file of wt/rest, with our own solver
S=SCRATCH; W=$S/wt/rest; N="${1:?}"; D=$S/restsmall/$N; rm -rf "$D"; mkdir -p "$D"; cd "$W" || exit 1
m=$(free -m | awk "NR==2{print \$7}"); [ "$m" -ge 6000 ] || { echo "only $m MB free, not started"; exit 2; }
f=src/Targets/Spirv/Build/proofs/$N.bend
bun tools/bend-synth/preflight.ts $f | tail -5
bun $S/roles/shake.ts "$W" "$D/shk" $f || exit 1
UNCHECKED=1 timeout 500 bun tools/compile.ts "$D/shk/root.bend" "$D/book.bendtt" > "$D/err" 2>&1
[ -s "$D/book.bendtt" ] || { cut -c1-600 "$D/err"; echo "NO BOOK; the diagnostic front:"; FRONT=$S/front_diag.wasm UNCHECKED=1 timeout 500 bun tools/compile.ts "$D/shk/root.bend" "$D/diag.bendtt" 2>&1 | cut -c1-1800; exit 1; }
PROGRAM=$W/bin/solver.wasm timeout 900 bun src/Solver/scripts/solve.ts "$D/book.bendtt" ask > "$D/said" 2>&1; echo "solver exit $?"
grep -v '^found' "$D/said" | cut -c1-900 | tail -20; echo "defs in the book: $(grep -cE '^def ' "$D/book.bendtt")"
grep -oE '^def [A-Za-z0-9_.]+' $f | cut -c5- | while read d; do e=${d//_/__}; grep -qF "$e" "$D/book.bendtt" || echo "NOT IN THE BOOK: $d"; done
