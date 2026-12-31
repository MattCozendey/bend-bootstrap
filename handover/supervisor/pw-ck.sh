#!/bin/bash
# usage: pw-ck.sh NAME [-Light] FILE REGEX [FILE REGEX ...]; files below src/Targets
n=$1; shift; m=-Small; [ "$1" = -Light ] && { m=-Light; shift; }
a=""; while [ $# -gt 0 ]; do a="$a 'src/Targets/$1' '$2'"; shift 2; done
for k in $(seq 1 30); do
  o=$(pwsh -NoProfile -File REPOS/bend-bootstrap/.cache/merge/run.ps1 -Name "$n" $m -Command "bash REPOS/bend-bootstrap/.cache/merge/pw.sh $a" 2>&1); r=$?
  echo "$o" | grep -qE 'Try again in a moment|Need [0-9] free|below 6 GiB' || break; sleep 20
done
echo "$o" | tail -5 | cut -c1-300; echo "exit $r"; grep -vE '^Windows free|^start ' REPOS/bend-bootstrap/.cache/merge/$n.log | tail -${L:-60}
