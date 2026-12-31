source REPOS/bend-bootstrap/.cache/merge/coord-sync.sh
set +e
cp REPOS/bend-bootstrap/.cache/merge/coord-scratch/restores.bend src/Targets/Pair/Model/zz_restores.bend
for f in src/Targets/Pair/Model/zz_restores.bend src/Targets/Pair/steps.bend src/Targets/Pair/live.bend src/coordinator.bend src/Targets/Pair/Model/shipped.bend src/Targets/Pair/Model/proofs/shipped.bend; do echo "== $f"; CHK_DIR=/tmp/bend-chk-coord bash tools/bend-synth/chk.sh $f 2>&1 | grep -vE '^CHECK|^\$ ' | cut -c1-1500 | head -60; done
rm src/Targets/Pair/Model/zz_restores.bend
