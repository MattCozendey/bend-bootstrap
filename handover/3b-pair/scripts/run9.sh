# run7.sh NAME FILES: check drafts of pair9 and show what failed
cd WORKTREES/3b-pair/.cache/merge; n=$1; shift
bash ck9.sh $n "$@" >/dev/null 2>&1; L=REPOS/bend-bootstrap/.cache/merge/$n.log
grep -A7 'issue(s)\|==== FAIL\|LOADFAIL' $L | grep -v '^CHECK\|^\$' | cut -c1-${C:-330} | head -${H:-90}; grep DONE $L; tail -3 $L | grep exit
