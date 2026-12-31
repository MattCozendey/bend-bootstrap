# preflight and synth on a file of my worktree, then chk.sh for the messages: pw-pre.sh FILE DEF..
source REPOS/bend-bootstrap/.cache/merge/pw-sync.sh
set +e; f=$1; shift
bun run preflight "$f" 2>&1 | grep -v '^\$' | tail -12 | cut -c1-600
for d in "$@"; do echo "-- synth $d"; timeout 120 bun run synth prove "$f" "$d" 2>&1 | grep -v '^\$' | tail -4 | cut -c1-400; done
export CHK_DIR=/tmp/bend-chk-pairwasm
bash tools/bend-synth/chk.sh "$f" . 2>&1 | grep -vE '^CHECK|^\$ ' | cut -c1-1500
