set -u
run=$(cat .cache/merge/path); fs="src/Shared/proofs/pack.bend src/Targets/Spirv/Build/impl.bend src/Targets/Spirv/Build/proofs/status.bend src/Targets/Spirv/Build/proofs/walk_prog.bend"
cp --parents $fs "$run/"; cd "$run"; export CHK_TIMEOUT=900
for f in $fs; do echo "== $f"; bash tools/bend-synth/chk.sh $f; done
