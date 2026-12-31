#!/bin/bash
# askall.sh OPS..: asks each op again, 4 at a time, without writing it
cd SCRATCH/gen
one() { DIR= ../ask.sh $1 60 > ../$1.ans 2>&1; echo "$1: $(tail -1 ../$1.ans | cut -c1-200)"; }
export -f one; printf '%s\n' "$@" | xargs -P4 -I{} bash -c 'one {}'
