#!/bin/sh
# S on the laws book and each F reply, on the reference module and on MODULE. usage: laws.sh MODULE
N=/tmp/claude-0/s/032191005486/scratchpad/nbe; W=/tmp/claude-0/s/032191005486/scratchpad/work
cd /home/user/bend-bootstrap
steps="B:$W/laws/laws.book C S"
for h in $W/laws/hole.*.book; do steps="$steps F:$h"; done
for m in ${REF:-reference} $1; do bun src/Solver/scripts/drive.ts $W/$m.wasm $steps | sed -e 's/^[0-9.]* ms\t//' > $N/laws.$m; done
echo "laws: $(wc -l < $N/laws.$1) replies, $(diff $N/laws.${REF:-reference} $N/laws.$1 | grep -c '^<') differ"
