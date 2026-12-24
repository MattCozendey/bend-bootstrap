#!/bin/sh
# builds the session module NAME.wasm from the scratch tree (speed3/tree/src/supersolver.bend)
# usage: xfast.sh NAME
cd /home/user/bend-bootstrap
W=/tmp/claude-0/s/032191005486/scratchpad/work; S=/tmp/claude-0/s/032191005486/scratchpad/speed3
bun bend/bend2/main.ts $S/tree/src/supersolver.bend -o $W/$1.bendtt > $W/$1.log 2>&1 || { echo "bend -o failed"; tail -12 $W/$1.log; exit 1; }
sh -c 'ulimit -s 1953125; BUN_JSC_maxPerThreadStackUsage=2000000000 exec bun src/Solver/scripts/book.ts "$@"' -- $W/$1.bendtt $W/$1.book >> $W/$1.log 2>&1 || { echo "writer failed"; tail -5 $W/$1.log; exit 1; }
bun src/Compiler/tests/host.ts src/main.wasm $W/$1.book $W/$1.wasm >> $W/$1.log 2>&1 || { echo "compile failed"; tail -5 $W/$1.log; exit 1; }
echo "built $W/$1.wasm"
