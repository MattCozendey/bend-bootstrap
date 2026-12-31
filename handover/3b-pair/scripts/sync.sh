# copies the changed .bend files of the worktree into the run directory
set -euo pipefail
wt=WORKTREES/3b-pair
run=$(cat "$wt/.cache/merge/path")
rsync -rc --delete --exclude='*.wasm' "$wt/src/" "$run/src/"
rsync -rc "$wt/tools/" "$run/tools/"
mkdir -p "$run/scratch" "$wt/.cache/merge/scratch"
rsync -rc --delete "$wt/.cache/merge/scratch/" "$run/scratch/"
