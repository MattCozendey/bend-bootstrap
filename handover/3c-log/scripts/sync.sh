#!/bin/bash
# Copy this worktree's src and tools into the scratch folder in WSL.
set -euo pipefail
here="$(cd "$(dirname "$0")/../.." && pwd)"
if [ ! -f "$here/.cache/merge/lawspath" ]; then
  run="$(mktemp -d /var/tmp/bbmerge-3cl-laws-XXXXXXXX)"
  cp -a "$(cat "$here/.cache/merge/path")/." "$run/"
  printf '%s\n' "$run" > "$here/.cache/merge/lawspath"
fi
run="$(cat "$here/.cache/merge/lawspath")"
rsync -rc --delete "$here/src/" "$run/src/"
rsync -rc --delete "$here/tools/" "$run/tools/"
echo "synced $run"
