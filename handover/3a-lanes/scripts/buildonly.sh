set -u
run=$(cat .cache/merge/path); here=$PWD; cp -r src/Targets/. $run/src/Targets/; cp -r src/Compiler/Runtime/. $run/src/Compiler/Runtime/; cp src/Compiler/Select/forks.bend $run/src/Compiler/Select/; cd $run; export CHK_TIMEOUT=300
bash tools/bend-synth/chk.sh src/Compiler/Runtime/lanes.bend 2>&1 | grep "DONE\|FAIL"; bash tools/bend-synth/chk.sh src/Targets/Spirv/Machine/group.bend 2>&1 | grep -v "^CHECK\|^\$ sh" | tail -5 | cut -c1-300
for f in src/Compiler/Select/forks.bend src/Targets/Spirv/Build/group.bend; do bash tools/bend-synth/chk.sh $f 2>&1 | grep -v "^CHECK\|^\$ sh" | tail -5 | cut -c1-300; done
for t in ${KINDS-group}; do rm -f .cache/lanes/$t-compile.wasm; f=compile_$t; [ $t = spirv ] && f=compile; bun tools/compile.ts src/Targets/Spirv/tests/$f.bend .cache/lanes/$t-compile.wasm 2>&1 | tail -2; cp .cache/lanes/$t-compile.wasm $here/.cache/lanes/; ls -la .cache/lanes/$t-compile.wasm; done
