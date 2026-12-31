#!/bin/bash
# Memory of front.wasm for each root on its own, at one commit. usage: memat.sh COMMIT ROOT..
set -uo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"; base="$(cat "$dir/lawspath")"; c=$1; shift; run="/var/tmp/bbmerge-3cl-at-$c"; export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
if [ ! -d "$run/src" ]; then mkdir -p "$run"; rsync -a --exclude /src --exclude /tools --exclude .lake --exclude .cache --exclude 'zz*' "$base/" "$run/"; tar -xf "$dir/at-$c.tar" -C "$run" src tools; mkdir -p "$run/bin"; cp "$dir/../../bin/"*.wasm "$run/bin/"; fi
cd "$run"; for r in "$@"; do /usr/bin/time -f '%e s %M KiB' timeout 280 bun WSL_MAIN/.cache/merge/size-mem.ts ${CMD:-U} $r 2>&1 | tail -4 | cut -c1-300; done
