#!/bin/bash
# cntedit.ts for two commits, each in its own clean copy. usage: cntedit.sh BEFORE AFTER
set -uo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"; base="$(cat "$dir/lawspath")"; export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.elan/bin:$PATH"
for r in "$@"; do
  run="/var/tmp/bbmerge-3cl-cnt-$r"; rm -rf "$run"; mkdir -p "$run"
  rsync -a --exclude /src --exclude /tools --exclude .cache --exclude /.lake --exclude 'zz*' "$base/" "$run/"
  [ -e "$base/.lake" ] && ln -s "$base/.lake" "$run/.lake"
  tar -xf "$dir/at-$r.tar" -C "$run" src tools
  mkdir -p "$run/bin"; cp "$dir/../../bin/"*.wasm "$run/bin/"; echo "== $r"; bun "$dir/cntedit.ts" "$run" 2>&1 | tail -20 | cut -c1-400
done
