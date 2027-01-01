# part.sh FILE.bend DEF...: builds the book of a file (kept in .cache/work/bk) and asks only these defs; out in .cache/work/o_part_NAME
cd "$(git rev-parse --show-toplevel)"; S=.cache/work; mkdir -p $S/bk; f=$1; shift; n=$(basename $f .bend); mkdir -p $S/bk
bun handover/tools/shake.ts $PWD .cache/ask/shk-p-$n $f >/dev/null; rm -f $S/bk/$n.bendtt
UNCHECKED=1 timeout 400 bun tools/compile.ts .cache/ask/shk-p-$n/root.bend $S/bk/$n.bendtt 2>&1 | cut -c1-1200 > $S/o_part_$n
rm -rf .cache/ask/shk-p-$n
[ -f $S/bk/$n.bendtt ] || { echo DONE >> $S/o_part_$n; exit 1; }
q=$(for d in "$@"; do e=${d//_/__}; grep -oE "^(def|-def|\+def|law)? ?src_[A-Za-z0-9_]*${n//_/__}_3a_$e\b" $S/bk/$n.bendtt | head -1 | sed 's/.* //'; done | paste -sd,)
PROGRAM=bin/solver.wasm bash handover/worker/mem.sh 9000 timeout 400 bun src/Solver/scripts/solve.ts $S/bk/$n.bendtt ask:$q 2>&1 | sed 's/src_2f_Targets_2f_Spirv_2f_//g;s/Build_2f_proofs_2f_//g;s/_2f_/\//g;s/_3a_/:/g' | cut -c1-3000 >> $S/o_part_$n
echo DONE >> $S/o_part_$n
