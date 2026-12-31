#!/bin/bash
# usage: sup3b-chk.sh NAME FILE [REGEX]: checks one file of the worktree
M=REPOS/bend-bootstrap/.cache/merge
mv -f $M/sup3b-$1.log $M/sup3b-$1.old.log 2>/dev/null
bash $M/sup3b-run.sh "$1" "tools/bend-synth/chk.sh $2 $3" ${4:-90} > /dev/null
grep -vE '^CHECK|^\$ sh|oom_kill|^error|^start|^[0-9]+$|^tools/|^Windows' $M/sup3b-$1.log
