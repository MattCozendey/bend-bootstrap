#!/bin/bash
# sync.sh: the scripts of the scratch folder into handover/scripts, with the two paths taken out
S=SCRATCH; R=WORKTREE; H=$R/handover/scripts
mkdir -p $H/gen $H/test; cp $S/{slim.ts,ask.sh,try.sh,cutq.sh,sync.sh} $H/; cp $S/gen/*.py $S/gen/*.bend $H/gen/; cp $R/.cache/{ops.ts,judge.bend,judge_ops.bend} $H/test/
sed -i "s|$S|SCRATCH|g; s|$R|WORKTREE|g" $H/*.sh $H/*.ts $H/gen/* $H/test/*
