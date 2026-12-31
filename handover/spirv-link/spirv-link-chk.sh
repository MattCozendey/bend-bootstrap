source $REPOS/bend-bootstrap/.cache/merge/spirv-link-sync.sh
set +e
export CHK_DIR=/tmp/bend-chk-spirv-link
while [ $# -gt 0 ]; do echo "== $1 $2"; bash tools/bend-synth/chk.sh "$1" "$2" 2>&1 | grep -vE '^CHECK|^\$ ' | cut -c1-1300; shift 2; done
