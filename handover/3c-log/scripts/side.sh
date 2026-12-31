#!/bin/bash
# Check a few files in a copy of its own, beside a running ck job. usage: side.sh FILE..
set -uo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"; here="$(cd "$dir/../.." && pwd)"; base="$(cat "$dir/lawspath")"; run=/var/tmp/bbmerge-3cl-side
mkdir -p "$run"; [ -d "$run/tools" ] || rsync -a --exclude /src --exclude .lake --exclude .cache --exclude 'zz*' "$base/" "$run/"
rsync -rc --delete "$here/src/" "$run/src/"; rsync -rc --delete "$here/tools/" "$run/tools/"; echo synced; cd "$run"
[ "$1" = @ ] && L="$(cat "$dir/$2")" || L="$*"
bun tools/bend-synth/preflight.ts $L 2>&1 | cut -c1-700 | head -60
[ "$1" = @ ] && set -- $(cat "$dir/$2")
for f in "$@"; do echo "== $f"; CHK_TIMEOUT=${T:-150} bash tools/bend-synth/chk.sh "$f" 2>&1 | { tee /var/tmp/3cl-side.out | grep -av '^CHECK \|^\$ sh -c' | cut -c1-1500 | head -${N:-50}; grep -a '^CHECK' /var/tmp/3cl-side.out | tail -1; }; done
