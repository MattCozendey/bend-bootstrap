# m.sh BRANCH OURS_REGEX THEIRS_REGEX : merges the head; conflicts in handover and Pair: ours; main.bend: union
S=${WORK:-/tmp/round}; b=$1; h=$(git rev-parse --short=9 origin/wip/$b)
git merge --no-commit --no-ff origin/wip/$b > $S/m.log 2>&1
for f in $(git diff --name-only --diff-filter=U); do
  side=""
  case $f in handover/*|src/Targets/Pair/*) side=ours;; src/main.bend) side=union;; esac
  [ -n "$2" ] && echo $f | grep -qE "$2" && side=ours
  [ -n "$3" ] && echo $f | grep -qE "$3" && side=theirs
  case $side in
   union) git show :1:$f > $S/x1; git show :2:$f > $S/x2; git show :3:$f > $S/x3; git merge-file --union $S/x2 $S/x1 $S/x3; awk '!/^import/||!s[$0]++' $S/x2 > $f; git add $f;;
   ours|theirs) if git checkout --$side -- $f 2>/dev/null; then git add $f; else git rm -q --cached $f; rm -f $f; fi;;
   *) a=$(git log --no-merges -1 --format=%ct HEAD -- $f); c=$(git log --no-merges -1 --format=%ct origin/wip/$b -- $f); if git cat-file -e :1:$f 2>/dev/null; then git show :1:$f; else :; fi > $S/x1; git show :2:$f > $S/x2 2>/dev/null; git show :3:$f > $S/x3 2>/dev/null; n=$(git merge-file -p $S/x2 $S/x1 $S/x3 | grep -c "^<<<<<<<"); if [ "${c:-0}" -gt "${a:-0}" ]; then w=theirs; else w=ours; fi; echo "NEWER $w ($n hunks) $f"; git checkout -q --$w -- $f && git add $f || { [ $w = theirs ] && git checkout -q origin/wip/$b -- $f || echo "OPEN $f"; };;
  esac
done
python3 $S/dead.py; git add src/main.bend
# nothing that belongs to others
for f in $(git diff --cached --name-only HEAD | grep -E "\.md$|^bend$|^src/solver_contract|^src/Book/|DataForm.lean|/Model/" | grep -v "/proofs/"); do echo "UNDO $f"; git checkout -q HEAD -- $f 2>/dev/null || git rm -qf $f; done
# files lost
git ls-tree -r --name-only HEAD src | sort > $S/h; git ls-files src | sort -u > $S/a; comm -23 $S/h $S/a | sed 's/^/LOST /'
echo "$b $h: $(git diff --cached --name-only HEAD | grep -c .) files, $(git diff --cached --name-only HEAD | grep -vc 'handover\|proofs/') outside of proofs"
git diff --cached --name-only HEAD | grep -v 'handover\|proofs/\|main.bend'
if ! git diff --name-only --diff-filter=U | grep -q .; then (echo "UNFINISHED Join wip/$b $h"; cat $S/msg) | git commit -qF - ; else echo NOT COMMITTED; fi
