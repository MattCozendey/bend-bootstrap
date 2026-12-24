#!/bin/sh
# cc.sh TREE NAME [COMPILER]: the compiler of TREE/src/main.bend as $O/NAME.wasm, compiled by COMPILER (src/main.wasm)
O=/tmp/claude-0/s/032191005486/scratchpad/own
cd /home/user/bend-bootstrap
C=${3:-src/main.wasm}
bun bend/bend2/main.ts $O/$1/src/main.bend -o $O/$2.bendtt > $O/$2.log 2>&1 || { echo "bend -o failed"; tail -12 $O/$2.log; exit 1; }
sh -c 'ulimit -s 1953125; BUN_JSC_maxPerThreadStackUsage=2000000000 exec bun src/Solver/scripts/book.ts "$@"' -- $O/$2.bendtt $O/$2.book >> $O/$2.log 2>&1 || { echo "writer failed"; tail -5 $O/$2.log; exit 1; }
bun src/Compiler/tests/host.ts $C $O/$2.book $O/$2.wasm >> $O/$2.log 2>&1 || { echo "compile failed"; tail -5 $O/$2.log; exit 1; }
echo "built $O/$2.wasm"
