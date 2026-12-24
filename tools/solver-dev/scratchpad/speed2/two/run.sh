#!/bin/sh
# usage: run.sh MODULE : the replies on the books with a name that two defs have
T=/tmp/claude-0/s/032191005486/scratchpad/speed2/two; W=/tmp/claude-0/s/032191005486/scratchpad/work
cd /home/user/bend-bootstrap
for b in goodbad badgood third three firsttwo rootdup plain; do
  echo "$b: $(bun src/Solver/scripts/drive.ts $W/$1.wasm B:$T/$b.book C E:$T/e.dup.book E:$T/e.other.book E:$T/e.third.book E:$T/e.dupbad.book E:$T/e.fresh.book C R:dup R:third | cut -f3 | tr '\n' ' ')"
done
