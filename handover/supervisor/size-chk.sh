# size-chk.sh FILE REGEX [FILE REGEX ..]
source REPOS/bend-bootstrap/.cache/merge/size-sync.sh
set +e
export CHK_DIR=/tmp/bend-chk-size
while [ $# -gt 0 ]; do echo "== $1 $2"; bash tools/bend-synth/chk.sh "$1" "$2" > /tmp/szchk.$$ 2>&1; grep -E "^CHECK" /tmp/szchk.$$ | tail -1; grep -vE "^CHECK|^\$ " /tmp/szchk.$$ | cut -c1-900; shift 2; done
