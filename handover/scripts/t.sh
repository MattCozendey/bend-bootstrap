#!/bin/bash
# t.sh NAME: writes NAME.bend from its template and asks it; with a kernel error, the arity check and the first bad def
S=SCRATCH; cd $S/gen; python3 tpl.py $1 || exit 1; cd WORKTREE
DIR= $S/ask.sh $1 30 > $S/$1.t; cut -c1-400 $S/$1.t
if grep -q "kernel cannot" $S/$1.t; then python3 $S/arity.py src/Targets/Pair/proofs/link/$1.bend 2>&1 | head -5; $S/bisect.sh $1 2>&1 | tail -1; fi
