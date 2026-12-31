#!/bin/bash
# usage: sup3b-job.sh NAME FILE [-Light]. Runs the commands of FILE through run.ps1 as they are, waits for the slot
M=REPOS/bend-bootstrap/.cache/merge
for i in $(seq 1 200); do
  out=$(pwsh -NoProfile -Command "& '$(cygpath -w $M/run.ps1)' -Name 'sup3b-$1' $3 -Command (Get-Content -Raw '$(cygpath -w $2)'); exit \$LASTEXITCODE" 2>&1); code=$?
  if echo "$out" | grep -qE 'free [0-9]+M slots|below 6 G|being used by|heavy.lock'; then sleep 15; continue; fi
  echo "$out" | tail -40; exit $code
done
exit 9
