# usage: t4-lean.sh TARGET..: the Lean and TypeScript files of worktree 4a in the scratch folder, then a build of the targets;
# all output in t4-lean.out
M=REPOS/bend-bootstrap/.cache/merge; W=REPOS/bb-merge/4a
cd "$(cat $M/t4-path)" || exit 1; export PATH="$HOME/.elan/bin:$PATH"
rsync -a --checksum --include='*/' --include='*.lean' --include='*.ts' --exclude='*' $W/src/ src/
lake build "$@" > $M/t4-lean.out 2>&1; r=$?
grep -nE "^(error|✖|- )|sorry" $M/t4-lean.out | cut -c1-400; echo "lake exit $r"; exit $r
