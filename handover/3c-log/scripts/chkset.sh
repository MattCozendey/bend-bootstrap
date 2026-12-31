#!/bin/bash
# Preflight and check files in the scratch copy. usage: chkset.sh LISTFILE  (each line: FILE [REGEX])
set -uo pipefail
list="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
dir="$(cd "$(dirname "$0")" && pwd)"
bash "$dir/sync.sh"
cd "$(cat "$dir/lawspath")"
bun tools/bend-synth/preflight.ts $(awk '{print $1}' "$list" | sort -u) || exit 1
bad=0
while read -r f re; do
  echo "== $f $re"
  o="$(bash tools/bend-synth/chk.sh "$f" $re 2>&1)"; c=$?
  echo "$o" | grep -v '^CHECK \|^\$ sh -c' | cut -c1-1800 | head -60
  [ $c = 0 ] || { bad=1; echo "FAILED $f (last: $(echo "$o" | grep '^CHECK ' | tail -1))"; }
done < "$list"
exit $bad
