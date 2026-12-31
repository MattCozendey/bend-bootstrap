#!/bin/bash
# As solve.sh, for the pruned copy (prunecopy.py), in its own folder. usage: solve2.sh PRUNED NAME
set -uo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"; base="$(cat "$dir/lawspath")"
run="/var/tmp/bbmerge-3cl-pruned-$2"; mkdir -p "$run/.cache/merge" "$run/src"
rsync -r --delete "$dir/$1/src/" "$run/src/"
for x in bend tools bin node_modules package.json tsconfig.json; do [ -e "$base/$x" ] && rsync -rl "$base/$x" "$run/"; done
# the TypeScript hosts are part of src
(cd "$base" && find src -name '*.ts' -print0 | rsync -r --from0 --files-from=- . "$run/")
cp -u "$dir/../../bin/"solver.* "$dir/../../bin/"seed.wasm "$dir/../../bin/"front.wasm "$run/bin/" 2>/dev/null
cd "$run"; export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
book=.cache/merge/$2.bendtt; rm -f "$book"
/usr/bin/time -f 'compile %e s peak %M KiB' env UNCHECKED=1 bun tools/compile.ts src/zz_root.bend "$book" 2>&1 | tail -30 | cut -c1-1500
[ -s "$book" ] || exit 1
wc -c "$book"
/usr/bin/time -f 'solver %e s peak %M KiB' env FRESH=1 THREADS=1 bun src/Solver/scripts/host.ts bin/solver.wasm "$book" .cache/merge/$2.bytes .cache/merge/$2.slog 2>&1 | tail -60 | cut -c1-1800
c=${PIPESTATUS[0]}; tail -c 3000 .cache/merge/$2.slog | strings | tail -20 | cut -c1-600; exit $c
