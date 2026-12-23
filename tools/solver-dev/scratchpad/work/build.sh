#!/bin/sh
# builds the session module NAME.wasm from src/supersolver.bend. usage: build.sh NAME
cd /home/user/bend-bootstrap && export PATH="$HOME/.elan/bin:$PATH"
W=/tmp/claude-0/s/032191005486/scratchpad/work
bun bend/bend2/main.ts src/supersolver.bend -o $W/$1.bendtt > $W/$1.log 2>&1 || { echo "bend -o failed"; tail -5 $W/$1.log; exit 1; }
BOOK=$W/$1.bendtt OUTPUT=$W/$1.book lake lean src/Book/scripts/Write.lean >> $W/$1.log 2>&1 || { echo "writer failed"; tail -5 $W/$1.log; exit 1; }
bun src/Compiler/tests/host.ts src/main.wasm $W/$1.book $W/$1.wasm >> $W/$1.log 2>&1 || { echo "compile failed"; tail -5 $W/$1.log; exit 1; }
echo "built $W/$1.wasm"
