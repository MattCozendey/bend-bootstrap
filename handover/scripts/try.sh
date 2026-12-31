#!/bin/bash
# try.sh NAME : slim copy of link/NAME.bend, book, solver
cd WORKTREE; S=SCRATCH; D=${DIR:-src/Targets/Pair/proofs/link}
bun $S/slim.ts $PWD $S/slim $D/$1.bend >/dev/null
[ -n "$2" ] && { n=$(grep -n "^def $2(" $S/slim/$D/$1.bend | cut -d: -f1); head -$((n-1)) $S/slim/$D/$1.bend > $S/t; mv $S/t $S/slim/$D/$1.bend; }
printf "import Base\nimport ./$D/$1.bend as M\n" > $S/slim/root_$1.bend
UNCHECKED=1 timeout 300 bun tools/compile.ts $S/slim/root_$1.bend $S/$1.bendtt 2>&1 | grep -v '^\[place' | cut -c1-1500
