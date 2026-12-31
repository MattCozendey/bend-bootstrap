#!/bin/bash
# usage: sup3b-run.sh NAME COMMAND, from the worktree. One light job, waits for a slot.
M=REPOS/bend-bootstrap/.cache/merge
for i in $(seq 1 700); do
  out=$(pwsh -NoProfile -File "$M/run.ps1" -Name "sup3b-$1" ${SLOT:--Light} -Command "source REPOS/bend-bootstrap/.cache/merge/sup3b-sync.sh
$2" 2>&1); code=$?
  if echo "$out" | grep -qE 'free light slots|free [0-9]+M slots|below 6 G|being used by|heavy.lock|exclusive job|Try again'; then sleep 4; continue; fi
  echo "$out" | tail -${3:-45}; exit $code
done
exit 9
