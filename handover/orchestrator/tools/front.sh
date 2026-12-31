#!/bin/sh
# front.sh OUT.wasm: a front end from this source, in half a minute. Each script takes it with FRONT=$PWD/OUT.wasm in the env.
# It is no release: that is tools/frontSelfhost.ts.
set -e
book=${1%.wasm}.book
REACH=1 bun tools/compile.ts src/front.bend "$book"
bun src/Compiler/tests/host.ts bin/seed.wasm "$book" "$1" > /dev/null
rm "$book"
ls -l "$1"
