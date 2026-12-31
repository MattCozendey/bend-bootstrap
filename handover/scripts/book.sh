#!/bin/bash
# book.sh: compiles the whole book and judges it. Nothing big may run beside it
cd WORKTREE; rm -f .cache/w.log .cache/w.out
UNCHECKED=1 bun tools/compile.ts src/main.bend .cache/w.bendtt > .cache/w.comp 2>&1 || { echo "compile failed" > .cache/w.out; cat .cache/w.comp >> .cache/w.out; exit 1; }
FRESH=1 THREADS=2 bun src/Solver/scripts/host.ts bin/solver.wasm .cache/w.bendtt .cache/w.bytes .cache/w.log > .cache/w.out 2>&1; echo done >> .cache/w.out
