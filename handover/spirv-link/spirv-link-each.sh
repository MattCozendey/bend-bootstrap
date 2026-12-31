# spirv-link-each.sh FILE: each def of the file alone, at most 45 s each
source $REPOS/bend-bootstrap/.cache/merge/spirv-link-sync.sh
set +e
export CHK_DIR=/tmp/bend-chk-spirv-link
for d in $(grep -oE '^def [A-Za-z_.0-9]+' "$1" | cut -c5-); do
  [ -n "$2" ] && ! echo "$d" | grep -qE "$2" && continue
  t=$(date +%s%N); (sleep 45; pkill -f "chkdefs.*$1") > /dev/null 2>&1 & w=$!; r=$(bash tools/bend-synth/chk.sh "$1" "^${d//./\\.}\$" 2>&1 | grep -vE '^CHECK|^\$ ' | cut -c1-900); u=$(( ($(date +%s%N) - t) / 1000000 ))
  echo "$d ${u}ms $(echo "$r" | tail -12 | grep -v '^error: script')"; pkill -P $w 2>/dev/null; kill $w 2>/dev/null
done
