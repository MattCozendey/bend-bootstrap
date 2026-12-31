# own.sh OVERLAY FILE...: our own solver on files of the drafts (OVERLAY: - or pair8). In WSL, through job.sh
wt=WORKTREES/3b-pair; bash $wt/.cache/merge/sync.sh || exit 1
run=$(cat $wt/.cache/merge/path); o=$1; shift
if [ $o != - ]; then mkdir -p $run-$o; rsync -a --delete $run/ $run-$o/ && rsync -rc $wt/.cache/merge/$o/src/ $run-$o/src/; run=$run-$o; fi
cd $run && time bun tools/check.ts "$@"
