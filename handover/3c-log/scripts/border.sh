#!/bin/bash
# Check the draft of the border in a copy of its own. usage: border.sh DRAFTFOLDER
set -uo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"; src="$(cat "$dir/lawspath")"; run=/var/tmp/bbmerge-3cl-border
mkdir -p "$run"; rsync -a --delete --exclude .lake --exclude .cache --exclude 'zz*' "$src/" "$run/"; cd "$run"
cp "$1/registry.bend" "$1/turns.bend" "$1/home_order.bend" src/Targets/shared/proofs/; cp "$1/border.bend" src/Targets/Spirv/Link/proofs/border.bend
L="src/Targets/shared/proofs/home_order.bend src/Targets/shared/proofs/registry.bend src/Targets/shared/proofs/turns.bend src/Targets/Spirv/Link/proofs/border.bend"
bun tools/bend-synth/preflight.ts $L 2>&1 | cut -c1-600 | head -60
for f in $L; do echo "== $f"; CHK_TIMEOUT=200 bash tools/bend-synth/chk.sh "$f" 2>&1 | grep -v '^CHECK \|^\$ sh -c' | cut -c1-1500 | head -40; done
