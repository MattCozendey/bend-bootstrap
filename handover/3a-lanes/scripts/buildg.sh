set -eu
here=$PWD; run=$(cat .cache/merge/path); out="$here/.cache/lanes"
cp -r src/Targets/. "$run/src/Targets/"
cp src/Compiler/Runtime/lanes.bend "$run/src/Compiler/Runtime/"
cd "$run"
one() { local t=$SECONDS; bun tools/compile.ts "$1" "$2"; echo "$2 $(stat -c %s "$2") bytes $((SECONDS-t)) s"; }
p=src/Targets/shared/tests/progs
[ -n "${PROGS-}" ] && { for f in bitonic work keep share; do UNCHECKED=1 one $p/$f.bend "$out/$f.book"; done; for f in deep count; do UNCHECKED=1 one src/Compiler/tests/progs/$f.bend "$out/$f.book"; done; }
[ -n "${PLAIN-}" ] && one src/Targets/Spirv/tests/compile.bend "$out/spirv-compile.wasm"
one src/Targets/Spirv/tests/compile_group.bend "$out/group-compile.wasm"
