source REPOS/bend-bootstrap/.cache/merge/coord-sync.sh
set +e; mkdir -p work; S=REPOS/bend-bootstrap/.cache/merge
cp $S/coord-scratch/turns.bend src/zz_turns.bend; cp $S/coord-turns.ts work/
UNCHECKED=1 bun tools/compile.ts src/zz_turns.bend work/turns.wasm 2>&1 | tail -3; rm src/zz_turns.bend
UNCHECKED=1 bun tools/compile.ts src/coordinator.bend work/coordinator.wasm 2>&1 | tail -3
ls -la work/*.wasm; echo "== turns, any number"; bun work/coord-turns.ts work/turns.wasm 1000000
echo "== coordinator (placeholder), at most 2 turns"; bun work/coord-turns.ts work/coordinator.wasm 3
