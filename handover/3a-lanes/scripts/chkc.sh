set -u
run=$(cat .cache/merge/path)
cp --parents src/Compiler/Runtime/lanes.bend src/Targets/Spirv/Machine/group.bend src/Targets/Spirv/Machine/proofs/group.bend "$run/"
cd "$run"; export CHK_TIMEOUT=600
bash tools/bend-synth/chk.sh src/Targets/Spirv/Machine/proofs/group.bend
