#!/bin/bash
# usage: pw-run.sh NAME -Small|-Light COMMAND: run.ps1 that tries again for up to 15 minutes while there is no slot or no memory
cd REPOS/bend-bootstrap/.cache/merge
for k in $(seq 1 45); do o=$(pwsh -NoProfile -File run.ps1 -Name "$1" $2 -Command "$3" 2>&1); echo "$o" | grep -qE 'Try again in|Need [0-9] free|below 6 GiB|being used by another' || break; sleep 20; done
echo "$o" | tail -3 | cut -c1-300; echo =====; grep -v '^Windows' $1.log | cut -c1-${W:-1200} | tail -${L:-60}
