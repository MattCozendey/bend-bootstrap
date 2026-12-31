#!/bin/bash
# whole.sh : from the repo root. The whole book of src/main.bend, judged by our solver (about 10 minutes, 12 GB). Then the defs of the files of roles/proofs/main_* and work_* that are not in it
mkdir -p .cache; rm -f .cache/w.bendtt .cache/w.bytes .cache/w.log
UNCHECKED=1 bun tools/compile.ts src/main.bend .cache/w.bendtt 2>&1 | tail -3 | cut -c1-600; [ -s .cache/w.bendtt ] || { echo NO BOOK; exit 1; }
FRESH=1 THREADS=2 bun src/Solver/scripts/host.ts bin/solver.wasm .cache/w.bendtt .cache/w.bytes .cache/w.log 2>&1 | tail -15 | cut -c1-600
for f in src/Targets/shared/roles/proofs/{main,work}_*.bend; do [ -f $f ] && grep -oE '^def [A-Za-z0-9_.]+' $f | cut -c5- | while read d; do n=$(basename $f .bend); e="${n//_/__}_3a_${d//_/__}"; echo "$e"; done; done > .cache/want.txt
grep -oE '(main|work)__[a-z_]+_3a_[A-Za-z0-9_.]+' .cache/w.bendtt | sort -u > .cache/have.txt
sort -u .cache/want.txt | comm -23 - .cache/have.txt | sed 's/^/NOT IN THE BOOK: /' | head -20; echo "$(wc -l < .cache/want.txt) defs of these files"
