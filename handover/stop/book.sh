# book.sh: from the root: the whole book, judged by our own solver. Needs 12 GB, nothing beside it
UNCHECKED=1 bun tools/compile.ts src/main.bend .cache/w.bendtt && FRESH=1 THREADS=${THREADS:-2} bun src/Solver/scripts/host.ts bin/solver.wasm .cache/w.bendtt .cache/w.bytes .cache/w.log
echo "exit $?"
