# copies the changed .bend files of the worktree into the run directory
set -euo pipefail
wt=/mnt/REPOS/bb-merge/roles-codec
run=$(cat "$wt/.cache/merge/path")
rsync -rc --delete --include='*/' --include='*.bend' --exclude='*' "$wt/src/" "$run/src/"
