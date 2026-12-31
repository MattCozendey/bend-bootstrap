# copies the changed .bend files of the worktree into the run directory
set -euo pipefail
wt=WORKTREE_WSL
run=$(cat "$wt/.cache/merge/path")
rsync -rc --delete --include='*/' --include='*.bend' --exclude='*' "$wt/src/" "$run/src/"
mkdir -p "$run/scratch" "$wt/.cache/merge/scratch"
rsync -rc --delete "$wt/.cache/merge/scratch/" "$run/scratch/"
