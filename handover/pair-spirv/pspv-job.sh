#!/bin/bash
# usage: pspv-job.sh NAME -Small|-Light FILE REGEX ...   waits for a slot of run.ps1
root=${REPOS_WIN:?the same folder, as Windows sees it}/bend-bootstrap/.cache/merge
n=$1; m=$2; shift 2; q=""; for a in "$@"; do q="$q '$a'"; done
for i in $(seq 200); do
  o=$(pwsh.exe -NoProfile -File $root/run.ps1 -Name pspv-$n $m -Command "C=${C:-1500} bash ${REPOS:?folder that holds bend-bootstrap and bb-merge, as WSL sees it}/bend-bootstrap/.cache/merge/pspv.sh$q" 2>&1); r=$?
  if grep -qE 'Need [0-9] free|being used by another|below 6 G|exclusive job waits' <<<"$o"; then sleep 8; continue; fi
  grep -vE '^start|^Windows free|^oom_kill 0|^[0-9]+$' $root/pspv-$n.log | cut -c1-${C:-1500} | tail -${T:-60}; exit $r
done; echo "no slot"; exit 9
