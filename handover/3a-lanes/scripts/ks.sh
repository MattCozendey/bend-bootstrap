set -u
run=$(cat .cache/merge/path); cp -r src/Targets/. $run/src/Targets/; here=$PWD
EM="one.bend group.bend" bash .cache/merge/em.sh
cd $run; export CHK_TIMEOUT=600
bun tools/bend-synth/preflight.ts src/Targets/Spirv/Shader/impl.bend src/Targets/Spirv/Shader/proofs/env.bend
for f in src/Targets/Spirv/Shader/impl.bend src/Targets/Spirv/Shader/proofs/env.bend src/Targets/Spirv/Shader/proofs/tree.bend; do echo "== $f"; timeout 600 bash tools/bend-synth/chk.sh $f 2>&1 | grep -v "^CHECK\|^\$ sh" | tail -6 | cut -c1-300; done
