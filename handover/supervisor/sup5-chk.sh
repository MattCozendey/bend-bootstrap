# sup5-chk.sh FILE [REGEX]: preflight and check of one Bend file in a clean copy of merge/5-pairhost
source REPOS/bend-bootstrap/.cache/merge/sup5-pcopy.sh
bun tools/bend-synth/preflight.ts "$1" 2>&1 | tail -30
bash tools/bend-synth/chk.sh "$@" 2>&1 | tail -60
rm -rf "$run"
