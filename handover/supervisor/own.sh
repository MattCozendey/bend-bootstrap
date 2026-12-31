#!/bin/bash
# own.sh FILE..   in the folder of a checkout (your WSL copy): our own solver over the book of each file, with ALL that it imports.
# It is stricter than chk.sh and mostly faster: grow.bend 24 s against 61 s, 5,663 defs judged against 225.
# Not judged: a template (~) that nothing in the book uses with concrete arguments. The number of defs is printed: compare it.
mkdir -p work; bad=0
for f in "$@"; do
  b=$(mktemp work/own.XXXXXX); t=$SECONDS
  if out=$(UNCHECKED=1 bun tools/compile.ts "$f" $b.bendtt 2>&1) && [ -s $b.bendtt ]; then
    FRESH=1 THREADS=1 bun src/Solver/scripts/host.ts bin/solver.wasm $b.bendtt $b.bytes $b.log 2>&1 | grep -aE 'the solver finds|NOT FOUND|rror' | cut -c1-400 | tee $b.said
    grep -qE 'NOT FOUND|rror' $b.said && bad=1; grep -qE "the solver finds [1-9]" $b.said || { echo "NOTHING WAS JUDGED"; bad=1; }
  else echo "NO BOOK: $(echo "$out" | tail -2 | cut -c1-400)"; bad=1; fi
  echo "== $f: $((SECONDS - t)) s"; rm -f $b $b.*
done
exit $bad
