source REPOS/bend-bootstrap/.cache/merge/coord-sync.sh
set +e; mkdir -p work
printf "import Base\nimport ./Targets/shared/proofs/reach.bend as A\nimport ./Targets/Pair/Model/proofs/shipped.bend as B\n\ndef main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:\n  i\n" > src/zz_root.bend
UNCHECKED=1 timeout 300 bun tools/compile.ts src/coordinator.bend work/coordinator.bendtt 2>&1 | tail -3 | cut -c1-600
bun run bend src/coordinator.bend -o work/coordinator.o.bendtt 2>&1 | tail -3 | cut -c1-600
ls -la work/coordinator*; grep -A3 '^main ' work/coordinator.bendtt | cut -c1-900; grep -A3 '^main ' work/coordinator.o.bendtt | cut -c1-900; grep -c ' =$' work/coordinator*.bendtt
bash REPOS/bend-bootstrap/.cache/merge/own.sh src/coordinator.bend src/zz_root.bend; rm -f src/zz_root.bend
