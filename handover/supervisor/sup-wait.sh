#!/bin/bash
# waits for a free slot, then runs one of my checks. usage: sup-wait.sh NAME SCRIPT
cd REPOS/bend-bootstrap
for i in $(seq 90); do
  pwsh.exe -NoProfile -File .cache/merge/run-sup2.ps1 -Name $1 -Light -Command "bash REPOS/bend-bootstrap/.cache/merge/$2" > .cache/merge/$1.out 2>&1; r=$?
  if grep -qE 'No light job slot|being used by another|below 6 GiB|cannot access the file' .cache/merge/$1.out; then sleep 10; continue; fi
  tail -12 .cache/merge/$1.log; echo "end $r"; exit $r
done; echo "no slot in 15 minutes"; exit 9
