source REPOS/bend-bootstrap/.cache/merge/coord-sync.sh
set +e; mkdir -p work
printf "import Base\nimport ./Targets/shared/proofs/reach.bend as A\nimport ./Targets/Pair/Model/proofs/shipped.bend as B\n\ndef main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:\n  i\n" > src/zz_root.bend
UNCHECKED=1 bun tools/compile.ts src/zz_root.bend work/zz.bendtt 2>&1 | tail -3; ls -la work/zz.bendtt; grep -c 'shipped' work/zz.bendtt
FRESH=1 THREADS=1 bun src/Solver/scripts/host.ts bin/solver.wasm work/zz.bendtt work/zz.bytes work/zz.log 2>&1 | tail -15 | cut -c1-600
rm -f src/zz_root.bend
