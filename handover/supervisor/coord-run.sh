#!/bin/bash
# coord-run.sh NAME -Small|-Light SCRIPT: runs a script of .cache/merge through run.ps1, and waits for its turn
M=REPOS/bend-bootstrap/.cache/merge
for t in $(seq 1 200); do
  o=$(pwsh -NoProfile -File $M/run.ps1 $2 -Name $1 -Command "bash REPOS/bend-bootstrap/.cache/merge/$3" 2>&1); c=$?
  if echo "$o" | grep -qE 'below 6 GiB|exclusive job waits|free .* slots|being used by another'; then sleep 5; continue; fi
  sed -n '3,$p' $M/$1.log | tail -${TAILN:-60}; exit $c
done
echo "no turn after 20 minutes"; exit 9
