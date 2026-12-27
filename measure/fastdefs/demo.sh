#!/bin/bash
# The demo of fast defs: sum.bend compiled by our compiler (bin/front.wasm, command M), and its book compiled by the
# compiler with the swaps of the laws that its def fast names (compiler.bend); each counted on the inputs 100, 1000 and
# 10000.
#   measure/fastdefs/demo.sh [WORK]   (default .cache/fastdefs)
cd "$(dirname "$0")/../.." || exit 1
W=${1:-.cache/fastdefs}
mkdir -p "$W"
bun tools/compile.ts measure/fastdefs/compiler.bend "$W/compiler.wasm" || exit 1
bun tools/compile.ts measure/fastdefs/sum.bend "$W/sum.book" || exit 1
for n in 0064 03e8 2710; do
  COMPILER="$W/compiler.wasm" bun measure/fastdefs/run.ts "$n" measure/fastdefs/sum.bend "$W/sum.book"
done
