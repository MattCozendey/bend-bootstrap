# each.sh FILE : asks each def of the built book of FILE alone (memory and 60 s limit); prints those not found
cd "$(git rev-parse --show-toplevel)"; S=.cache/work; n=$(basename $1 .bend); B=$S/bk/$n.bendtt
for d in $(grep -o '^def [A-Za-z0-9_.]*' $1 | cut -c5-); do e=${d//_/__}; q=$(grep -oE "src_[A-Za-z0-9_]*${n//_/__}_3a_$e\b" $B | head -1); [ -z "$q" ] && { echo "nobook $d"; continue; }; PROGRAM=bin/solver.wasm bash handover/worker/mem.sh ${2:-3000} timeout 60 bun src/Solver/scripts/solve.ts $B ask:$q 2>&1 | grep -q "1 found" || echo "no: $d"; done; echo EACHDONE
