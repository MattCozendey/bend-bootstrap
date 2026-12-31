# all.sh LOG FILES...: generates all lemma files and checks the named ones (paths below src/Targets/Pair) in one job
S=SCRATCH; M=REPO/.cache/merge
cd WORKTREE
for n in views fine sized; do python $S/host/views_gen.py $n; done
for n in host moves facts ports results hidden collect safe fine sized views input launch alone; do python $S/host/gen.py $S/host/$n.txt src/Targets/Pair/Model/proofs/$n.bend; done
l=$1; shift; mv $M/sup3b-$l.log $M/sup3b-$l.old.log 2>/dev/null
bun tools/bend-synth/preflight.ts src/Targets/Pair 2>&1 | tail -8 | cut -c1-300
c="for f in $*; do echo \"== \$f\"; tools/bend-synth/chk.sh src/Targets/Pair/\$f || true; done"
[ -n "$EXTRA" ] && c="$c
$EXTRA"
bash $M/sup3b-run.sh $l "$c" 1 > /dev/null 2>&1
grep -vE '^Windows|^start|oom|^CHECK|^\$ sh|^for|^error: script|^[0-9]+$' $M/sup3b-$l.log | cut -c1-1100
