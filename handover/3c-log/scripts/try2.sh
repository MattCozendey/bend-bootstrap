#!/bin/bash
# As try.sh, then our own front end and solver for the same file. usage: try2.sh FILE
dir="$(cd "$(dirname "$0")" && pwd)"; bash "$dir/try.sh" "$1" | grep -v "^CHECK"
cd "$(cat "$dir/lawspath")"; export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
cp "$dir/$1" src/zz_try.bend; b=.cache/merge/zz_try; rm -f $b.*
UNCHECKED=1 bun tools/compile.ts src/zz_try.bend $b.bendtt 2>&1 | tail -20 | cut -c1-900
[ -s $b.bendtt ] && FRESH=1 THREADS=1 bun src/Solver/scripts/host.ts bin/solver.wasm $b.bendtt $b.bytes $b.slog 2>&1 | tail -20 | cut -c1-1200
grep -aE "~T|Size|size" $b.bendtt | cut -c1-260 | head -30; rm -f src/zz_try.bend
