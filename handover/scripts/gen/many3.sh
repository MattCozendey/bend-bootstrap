#!/bin/bash
# many.sh OPS..: writes and asks each op, 4 at a time
cd SCRATCH/gen
one() { timeout 200 python3 l3.py $1 > ../$1.gen 2>&1; tail -${SHOWN:-6} ../$1.gen | cut -c1-400; DIR= ../ask.sh $1 60 > ../$1.ans 2>&1; echo "$1: $(grep -v '^refused\|PREFLIGHT\|^found' ../$1.ans | sed 's/src_2f_Targets_2f_Pair_2f_proofs_2f_link_2f_//' | cut -c1-200 | tail -5)"; }
export -f one; printf '%s\n' "$@" | xargs -P4 -I{} bash -c 'one {}'
