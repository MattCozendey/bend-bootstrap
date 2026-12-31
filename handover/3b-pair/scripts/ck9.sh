#!/bin/bash
# ck.sh NAME FILES... : small check with a short print
cd WORKTREES/3b-pair
W=WORKTREES/3b-pair/.cache/merge; n=$1; shift
bash .cache/merge/job.sh $n -Small "bash $W/chk9.sh $*" 2>&1 | grep -vE '^\$|^CHECK|^Windows free|^PREFLIGHT OK|^oom_kill|^exit|^[0-9]+$|^end' | tail -${T:-60} | cut -c1-${C:-900}
