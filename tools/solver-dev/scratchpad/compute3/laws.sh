#!/bin/sh
# S on the laws book and each F reply, m1 with the old host against MODULE with the new one, path on and off. usage: laws.sh MODULE
W=/tmp/claude-0/s/032191005486/scratchpad/work; D=/tmp/claude-0/s/032191005486/scratchpad/compute3
steps="B:$W/laws/laws.book C S"
for h in $W/laws/hole.*.book; do steps="$steps F:$h"; done
bun $D/steps.ts p1 $W/m1.wasm $steps > $D/laws.m1.on 2>/dev/null; COMPUTE=0 bun $D/steps.ts p1 $W/m1.wasm $steps > $D/laws.m1.off 2>/dev/null
bun $D/steps.ts p2 $W/$1.wasm $steps > $D/laws.$1.on 2>/dev/null; COMPUTE=0 bun $D/steps.ts p2 $W/$1.wasm $steps > $D/laws.$1.off 2>/dev/null
echo "laws: $(wc -l < $D/laws.$1.on) replies; on: $(diff $D/laws.m1.on $D/laws.$1.on | grep -c '^<') differ; off: $(diff $D/laws.m1.off $D/laws.$1.off | grep -c '^<') differ"
