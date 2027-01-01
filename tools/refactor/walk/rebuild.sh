#!/bin/bash
# makes ~/walk_wasm: this repo with WASM's Build and the engine on the shared walk, and writes what that changes as wasm.patch.
# Run it in WSL: bash tools/refactor/walk/rebuild.sh
H=$(cd "$(dirname "$0")" && pwd); D=$HOME/walk_wasm
sed "s#D=/tmp/walk_wasm#D=$D#" "$H/copy.sh" | grep -v chk.sh > /tmp/copy_walk.sh && bash /tmp/copy_walk.sh || exit 1
mkdir -p /tmp/walk_py && cp "$H"/{gen.py,need.json} /tmp/walk_py/ && sed "s#/tmp/walk_wasm#$D#" "$H/wasm.py" > /tmp/walk_py/wasm.py
cd "$D" && python3 /tmp/walk_py/wasm.py || exit 1
git add -A && git diff --cached --stat | tail -1 && git diff --cached > "$H/wasm.patch"
