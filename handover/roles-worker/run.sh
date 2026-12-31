#!/bin/bash
# Builds and runs the trials of the helper, on Linux or in WSL. Start it in the root of a checkout of merge/roles-worker (submodule bend present, bun installed).
#   setup            copies the programs to scratch/ and the trials to .cache/merge/out of the checkout, and makes the wrong versions (git clean them after)
#   build NAME..     a program of scratch/ as a WASM module (wbook: 90 s and 1.1 GB; wbook_bad)
#   book FILE..      a .bend program as a book, next to the trials
#   trial FILE.ts .. one trial. MODE=4..7 WORK=.cache/merge/out/wbook_bad.wasm: the wrong versions of the helper
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); out=.cache/merge/out; s=scratch
c=$1; shift
case $c in
  setup) mkdir -p $s $out made; cp "$here"/scratch/*.bend $s/; cp "$here"/out/*.ts $out/; python3 "$here/bad.py" $s/ ;;
  build) printf '%s\n' 'import { runModule } from "../src/Shared/shared.ts";' 'const [n] = process.argv.slice(2);' 'runModule("bin/seed.wasm", `made/${n}.book`, `made/${n}.wasm`);' > made/make.ts
    for f in "$@"; do UNCHECKED=1 REACH=1 bun tools/compile.ts $s/$f.bend made/$f.book; bun made/make.ts $f; cp made/$f.wasm $out/; done ;;
  book) for f in "$@"; do UNCHECKED=1 REACH=1 bun tools/compile.ts $f $out/$(basename $f .bend).book; done ;;
  trial) f=$1; shift; bun $out/$f "$@" ;;
esac
