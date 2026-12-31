#!/bin/bash
# The WASM log law: the quick checker and front.wasm at commits, then with the proof file of the worktree
set -uo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"; here="$(cd "$dir/../.." && pwd)"; f=src/Targets/Wasm/Build/proof.bend; export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
one(){ CHK_TIMEOUT=300 /usr/bin/time -f 'quick %e s %M KiB' bash tools/bend-synth/chk.sh $f 2>&1 | grep -v '^\$ sh -c\|^CHECK' | tail -4 | cut -c1-300; }
for c in "$@"; do bash "$dir/memat.sh" $c >/dev/null 2>&1; cd "/var/tmp/bbmerge-3cl-at-$c"; echo "== $c"; one; done
cp $f /var/tmp/3cl-keep.bend; cp "$here/$f" $f; echo "== $c with the new proof file"; one; cp /var/tmp/3cl-keep.bend $f
