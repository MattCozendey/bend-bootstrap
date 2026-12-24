#!/bin/sh
# usage: prof.sh MODULE BOOK STEPS N   (STEPS: "B" or "BC")
W=/tmp/claude-0/s/032191005486/scratchpad/work; S=/tmp/claude-0/s/032191005486/scratchpad/speed3
cd /home/user/bend-bootstrap
D=$S/prof.$1.$2.$3; rm -rf $D; mkdir -p $D
if [ "$3" = B ]; then steps="B:$W/$2.book"; else steps="B:$W/$2.book C"; fi
bun --cpu-prof --cpu-prof-dir=$D src/Solver/scripts/drive.ts $W/$1.wasm $steps > /dev/null
python3 $W/prof.py $D ${4:-30}
