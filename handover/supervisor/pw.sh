source REPOS/bend-bootstrap/.cache/merge/pw-sync.sh
set +e
export CHK_DIR=/tmp/bend-chk-pairwasm
while [ $# -gt 0 ]; do echo "== $1 $2"; bash tools/bend-synth/chk.sh "$1" "$2" 2>&1 | awk '/^CHECK/{last=$0;next} /^\$ /{next} /KILLED/{print last} {print}' | cut -c1-1500; shift 2; done
