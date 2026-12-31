#!/bin/bash
# cutq.sh FILE DEF: compile FILE up to DEF only, in its own slim copy
cd WORKTREE; S=SCRATCH; D=src/Targets/Pair/proofs/link; T=$S/cut/$1.$2
bun $S/slim.ts $PWD $T $D/$1.bend >/dev/null
n=$(grep -n "^def $2(" $T/$D/$1.bend | cut -d: -f1); head -$((n-1)) $T/$D/$1.bend > $T/t; mv $T/t $T/$D/$1.bend
printf "import Base\nimport ./$D/$1.bend as M\n" > $T/root.bend
( time UNCHECKED=1 timeout 100 bun tools/compile.ts $T/root.bend $T/o.bendtt ) 2>&1 | grep -v '^\[place\|user\|sys\|^$' | cut -c1-600 | sed "s/^/$2: /"; ls -la $T/o.bendtt 2>/dev/null | cut -c20-60
