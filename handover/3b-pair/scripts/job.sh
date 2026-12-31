#!/bin/bash
# usage: job.sh NAME -Small|-Light|-Double COMMAND   waits for a slot of run.ps1, then runs COMMAND in WSL
root=REPOS/bend-bootstrap/.cache/merge
out=WORKTREES/3b-pair/.cache/merge/$1.out
for i in $(seq 200); do
  pwsh.exe -NoProfile -File $root/run.ps1 -Name $1 $2 -Command "$3" > $out 2>&1; r=$?
  if grep -qE 'Need [0-9] free|being used by another|below 6 G|exclusive job waits' $out; then sleep 8; continue; fi
  cat $root/$1.log | grep -v '^start' | cut -c1-1200 | tail -${TAILN:-60}; echo "end $r"; exit $r
done; echo "no slot"; exit 9
