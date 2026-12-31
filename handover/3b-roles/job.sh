#!/bin/bash
# job.sh NAME -Small|-Light|-Double COMMAND   waits for a slot of run.ps1, then runs COMMAND in WSL. An old log never counts: it is deleted first
root=REPO/.cache/merge
cd WORKTREE
out=.cache/merge/$1.out
for i in $(seq 90); do
  rm -f $root/$1.log
  pwsh.exe -NoProfile -File $root/run.ps1 -Name $1 $2 -Command "$3" > $out 2>&1; r=$?
  if ! grep -q '^exit [0-9]* at' $root/$1.log 2>/dev/null; then sleep 7; continue; fi
  grep -v '^start' $root/$1.log | cut -c1-1200 | tail -${TAILN:-60}; echo "end $r"; exit $r
done; echo "no slot, NO VERDICT"; tail -3 $out; exit 9
