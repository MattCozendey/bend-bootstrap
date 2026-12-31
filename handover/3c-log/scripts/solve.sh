#!/bin/bash
# Make a book of one file and ask our own solver for every def of it. usage: solve.sh ROOT.bend NAME
set -uo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
bash "$dir/sync.sh"
cd "$(cat "$dir/lawspath")"
mkdir -p .cache/merge bin
cp -u "$dir/../../bin/"solver.* "$dir/../../bin/"seed.wasm "$dir/../../bin/"front.wasm bin/ 2>/dev/null
export LEAN_PATH=/var/tmp/bbmerge-0-ms1UghDv/.lake/build/lib/lean
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
case "$1" in root-*) cp "$dir/$1" src/zz_root.bend; set -- src/zz_root.bend "$2";; esac
book=.cache/merge/$2.bendtt
/usr/bin/time -f 'compile %e s peak %M KiB' env UNCHECKED=1 bun tools/compile.ts "$1" "$book" 2>&1 | tail -30 | cut -c1-1500
[ -s "$book" ] || exit 1
wc -c "$book"
/usr/bin/time -f 'solver %e s peak %M KiB' env FRESH=1 THREADS=1 bun src/Solver/scripts/host.ts bin/solver.wasm "$book" .cache/merge/$2.bytes .cache/merge/$2.slog 2>&1 | tail -60 | cut -c1-1800
exit "${PIPESTATUS[0]}"
