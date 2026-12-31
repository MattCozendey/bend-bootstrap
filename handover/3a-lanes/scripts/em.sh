set -u
run=$(cat .cache/merge/path); here=$PWD; mkdir -p $run/.cache/lanes/em; cp .cache/lanes/em/*.bend $run/.cache/lanes/em/; cp -r src/Targets/. $run/src/Targets/; cp src/Compiler/Runtime/lanes.bend $run/src/Compiler/Runtime/; cd $run
for f in ${EM-$(cd .cache/lanes/em; ls *.bend)}; do m=${f%.bend}; t=$SECONDS; UNCHECKED=1 timeout 600 bun tools/compile.ts .cache/lanes/em/$m.bend .cache/lanes/em/$m.wasm 2>&1 | tail -2; echo "$m $(stat -c %s .cache/lanes/em/$m.wasm) bytes $((SECONDS-t)) s"; cp .cache/lanes/em/$m.wasm $here/.cache/lanes/em/; done
