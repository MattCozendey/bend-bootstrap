#!/bin/bash
# With FRONT pointing to a newly built front, measure the admitted swaps together.
# Both modules run on the same inputs. A law alone says nothing about speed.
set -eu
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
bun tools/compile.ts measure/suggest/main.bend "$work/suggest.wasm"
bun tools/compile.ts measure/fastdefs/compiler.bend "$work/compiler.wasm"
for name in demo setdemo; do
  file=measure/specswap/$name.bend
  echo "$file"
  bun tools/compile.ts "$file" "$work/$name.book"
  bun tools/compile.ts "$file" "$work/$name.wasm"
  bun measure/suggest/offer.ts "$work/suggest.wasm" "$work/$name.book" "$work/$name-offered.book"
  bun measure/specswap/build.ts "$work/compiler.wasm" "$work/$name-offered.book" "$work/$name-offered.wasm"
  bun measure/specswap/count.ts 100,1000,10000 "$work/$name.wasm" "$work/$name-offered.wasm"
done
