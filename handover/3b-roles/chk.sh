# chk.sh FILE [REGEX] : sync, preflight, check
set -u
wt=WORKTREE_WSL
bash $wt/.cache/merge/sync.sh || exit 3
cd "$(cat $wt/.cache/merge/path)"
export CHK_TIMEOUT=${CHK_TIMEOUT:-300}
bun tools/bend-synth/preflight.ts "$1" || exit 4
bash tools/bend-synth/chk.sh "$@"
