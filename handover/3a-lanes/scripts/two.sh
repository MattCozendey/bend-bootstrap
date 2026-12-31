set -u
run=$(cat .cache/merge/path); here=$PWD
bash .cache/merge/buildonly.sh && cp .cache/lanes/group-compile.wasm .cache/lanes/v/all.wasm
cp .cache/lanes/lanes.noalloc.bend $run/src/Compiler/Runtime/lanes.bend; cd $run; rm -f .cache/lanes/na.wasm; bun tools/compile.ts src/Targets/Spirv/tests/compile_group.bend .cache/lanes/na.wasm 2>&1 | tail -1; cp .cache/lanes/na.wasm $here/.cache/lanes/v/noalloc.wasm; ls -la .cache/lanes/na.wasm
