#!/bin/bash
# Memory of front.wasm for groups of roots at one commit. usage: memgrp.sh COMMIT GROUP..  a group: FILE+FILE+..
set -uo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"; c=$1; shift; run="/var/tmp/bbmerge-3cl-at-$c"; export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
bash "$dir/memat.sh" $c >/dev/null; cd "$run"; k=0
for g in "$@"; do k=$((k+1)); z=src/zz_g$k.bend; { printf '# Root of one check.\n\nimport Base\n'; n=0; for f in ${g//+/ }; do n=$((n+1)); echo "import ./$f as R$n"; done; printf '\ndef main() -> Nat:\n  0n\n'; } > $z
  echo "== $g"; /usr/bin/time -f '%e s %M KiB' timeout 400 bun WSL_MAIN/.cache/merge/size-mem.ts ${CMD:-U} $z 2>&1 | tail -4 | cut -c1-400; rm -f $z; done
