#!/bin/bash
# usage: lanes-native-go.sh NAME MODE FILE REGEX [FILE REGEX ...]; MODE: -Small or -Light. Waits for a slot, checks, shows the end of NAME.log
cd REPOS/bend-bootstrap/.cache/merge
n=$1; m=$2; shift 2; q=''; for a in "$@"; do q="$q '$a'"; done
rm -f $n.log
for k in $(seq 1 200); do
  o=$(pwsh -NoProfile -File run.ps1 -Name "$n" "$m" -Command "bash REPOS/bend-bootstrap/.cache/merge/lanes-native.sh$q" 2>&1)
  [ -f $n.log ] && break
  sleep 7
done
[ -f $n.log ] || echo "$o" | tail -4
grep -v '^Windows free' $n.log | cut -c1-1400 | tail -${TAIL:-60}
