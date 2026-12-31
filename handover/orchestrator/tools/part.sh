#!/bin/bash
# part.sh NAME I : writes the book of src/root_I.bend of WT with the new front end, then our solver judges it; one judge at a time
S=SCRATCH; cd $WT; B=$S/out/$1_$2; rm -f $B.*; t0=$SECONDS
FRONT=$WT/.cache/front_new.wasm UNCHECKED=1 bun tools/compile.ts src/root_$2.bend $B.bendtt 2>&1 | tail -4
echo "book $2: $((SECONDS-t0)) s $(stat -c %s $B.bendtt 2>/dev/null)"; [ -s $B.bendtt ] || exit 1
exec 9>$S/judge.lock; flock 9; NEED=6500 $S/judge.sh $1_$2
