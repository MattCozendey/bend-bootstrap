#!/bin/bash
# roles.sh [FILE ..] : from the repo root. One book of all files of roles/proofs that src/main.bend imports, and of the FILEs, judged by our solver: 3 minutes, against
# 10 for whole.sh, and it fits where src/main.bend is out of memory. It is NOT the whole book: it has only what these files reach, laws with their proofs
S=.cache/roles; mkdir -p $S; rm -f $S/b.bendtt $S/b.bytes $S/b.log
bun handover/tools/shake.ts $PWD $S/src $(grep -oE '^import \./[^ ]*roles/proofs/[^ ]*' src/main.bend | sed 's#import \./#src/#') "$@"
UNCHECKED=1 bun tools/compile.ts $S/src/root.bend $S/b.bendtt 2>&1 | cut -c1-600; [ -s $S/b.bendtt ] || { echo "NO BOOK"; exit 1; }
FRESH=1 THREADS=2 bun src/Solver/scripts/host.ts bin/solver.wasm $S/b.bendtt $S/b.bytes $S/b.log 2>&1 | cut -c1-600 | tail -25
