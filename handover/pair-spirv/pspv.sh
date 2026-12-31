# usage: pspv.sh FILE REGEX [FILE REGEX ...]
source ${REPOS:?folder that holds bend-bootstrap and bb-merge, as WSL sees it}/bend-bootstrap/.cache/merge/pspv-sync.sh
set +e
export CHK_DIR=/tmp/bend-chk-pspv
fs=(); a=("$@"); for ((i=0;i<${#a[@]};i+=2)); do fs+=("${a[i]}"); done
bun tools/bend-synth/preflight.ts "${fs[@]}" 2>&1 | cut -c1-1500 | head -${PF:-60}
while [ $# -gt 0 ]; do echo "== $1 $2"; bash tools/bend-synth/chk.sh "$1" "$2" 2>&1 | grep -vE '^CHECK|^\$ ' | cut -c1-${C:-1500}; shift 2; done
