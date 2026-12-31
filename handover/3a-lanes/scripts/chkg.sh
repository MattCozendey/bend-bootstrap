set -u
run=$(cat .cache/merge/path)
cp --parents src/Compiler/Runtime/lanes.bend src/Targets/Spirv/Machine/group.bend src/Targets/Spirv/Build/group.bend src/Targets/Spirv/tests/compile_group.bend "$run/"
cd "$run"; export CHK_TIMEOUT=600
bun run preflight src/Compiler/Runtime/lanes.bend src/Targets/Spirv/Machine/group.bend src/Targets/Spirv/Build/group.bend src/Targets/Spirv/tests/compile_group.bend
bash tools/bend-synth/chk.sh src/Compiler/Runtime/lanes.bend && bash tools/bend-synth/chk.sh src/Targets/Spirv/Machine/group.bend && bash tools/bend-synth/chk.sh src/Targets/Spirv/Build/group.bend
