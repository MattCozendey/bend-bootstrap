#!/bin/bash
# coord-chk.sh NAME [-Small|-Light] FILE REGEX ...: checks files of coord-join, and waits for its turn and for memory
M=REPOS/bend-bootstrap/.cache/merge; n=$1; s=$2; shift 2
a=""; for x in "$@"; do a="$a '$x'"; done
for t in $(seq 1 60); do
  o=$(pwsh -NoProfile -File $M/run.ps1 $s -Name $n -Command "bash REPOS/bend-bootstrap/.cache/merge/coord-duty.sh" 2>&1); c=$?
  if echo "$o" | grep -qE 'below 6 GiB|exclusive job waits|free .* slots|being used by another'; then sleep 20; continue; fi
  sed -n '3,$p' $M/$n.log | tail -${TAILN:-60}; exit $c
done
echo "no turn after 20 minutes"; exit 9
