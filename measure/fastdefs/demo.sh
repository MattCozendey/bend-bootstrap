#!/bin/bash
# The demo of fast defs: sum.bend's book compiled by our compiler as it is, and with %fast listing the law twice.fast
# (and %steps, so that the compiler asks its solver), each counted on the inputs 100, 1000 and 10000.
#   measure/fastdefs/demo.sh [WORK]   (default .cache/fastdefs)
cd "$(dirname "$0")/../.." || exit 1
W=${1:-.cache/fastdefs}
mkdir -p "$W"
bun tools/compile.ts measure/fastdefs/compiler.bend "$W/compiler.wasm" || exit 1
bun tools/compile.ts measure/fastdefs/sum.bend "$W/sum.book" || exit 1
bun measure/fastdefs/laws.ts "$W/sum.book" 20 "$W/sum_fast.book" twice.fast
for n in 0064 03e8 2710; do
  COMPILER="$W/compiler.wasm" bun measure/fastdefs/run.ts "$n" "$W/sum.book" "$W/sum_fast.book"
done
