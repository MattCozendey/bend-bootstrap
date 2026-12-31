#!/bin/bash
# sync.sh: the scripts of the scratch folder into handover/scripts, with the two paths taken out
S=SCRATCH; R=WORKTREE; H=$R/handover/scripts
mkdir -p $H/gen $H/test; cp $S/{slim.ts,ask.sh,try.sh,cutq.sh,sync.sh} $H/; cp $S/gen/*.py $S/gen/*.bend $S/gen/*.tpl $S/gen/alias.txt $S/gen/macros.txt $H/gen/; cp $S/{t.sh,commit.sh,arity.py,bisect.sh,book.sh} $H/; cp $R/.cache/{ops.ts,judge.bend,judge_ops.bend} $H/test/
sed -i "s|$S|SCRATCH|g; s|$R|WORKTREE|g" $H/*.sh $H/*.ts $H/*.py $H/gen/* $H/test/*
