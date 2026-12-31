#!/bin/bash
# Make a book of each root, and name the first thing that fails. usage: comp.sh ROOT...
set -uo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
bash "$dir/sync.sh"
cd "$(cat "$dir/lawspath")"
mkdir -p .cache/merge bin
cp -u "$dir/../../bin/"solver.* "$dir/../../bin/"seed.wasm "$dir/../../bin/"front.wasm bin/ 2>/dev/null
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
for f in "$@"; do echo "== $f"; rm -f .cache/merge/comp.book
/usr/bin/time -f '%e s %M KiB' env UNCHECKED=1 bun tools/compile.ts "$f" .cache/merge/comp.book 2>&1 | tail -4 | cut -c1-600; ls -la .cache/merge/comp.book 2>/dev/null | cut -c20-60; done
