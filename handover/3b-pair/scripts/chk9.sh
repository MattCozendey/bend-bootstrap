# usage: chk4.sh FILE...   as chk.sh, in a run directory of its own with the files of pair4 on top
set -uo pipefail
wt=WORKTREES/3b-pair
bash $wt/.cache/merge/sync.sh || exit 1
run=$(cat $wt/.cache/merge/path); r4=$run-pair4
mkdir -p $r4 && rsync -a --delete $run/ $r4/ && rsync -rc $wt/.cache/merge/pair9/src/ $r4/src/ || exit 1
cd $r4
bun tools/bend-synth/preflight.ts "$@"
code=0
for f in "$@"; do echo "== $f"; bash tools/bend-synth/chk.sh "$f" . || code=1; done
exit $code
