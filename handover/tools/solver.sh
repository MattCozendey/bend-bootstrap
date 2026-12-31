#!/bin/sh
# solver.sh OUT.wasm: a solver from this source, in half a minute, to try or to forecast with:
#   FRESH=1 THREADS=2 bun src/Solver/scripts/host.ts OUT.wasm BOOK.bendtt .cache/x.bytes .cache/x.log
# It is no accepted solver, and its word is no verdict: bin/solver.wasm and its record bin/solver.json come from tools/selfhost.ts only.
set -e
book=${1%.wasm}.book
REACH=1 bun tools/compile.ts src/Solver/Program/main.bend "$book"
bun src/Compiler/tests/host.ts bin/seed.wasm "$book" "$1" > /dev/null
rm "$book"
ls -l "$1"
