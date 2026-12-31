# book.sh [COMMIT]: from the root: the whole book of a commit (HEAD), judged by our own solver in a worktree of its own, so that this tree may change. 12 GB
R=$PWD; C=$(git rev-parse ${1:-HEAD}); W=$R/.cache/bookw
[ -d $W ] || git worktree add --detach $W $C >/dev/null 2>&1; cd $W && git checkout -q -f --detach $C || exit 1
mkdir -p .cache; ln -sfn $R/node_modules node_modules; [ -e bend/bend2 ] || { rmdir bend 2>/dev/null; cp -r $R/bend bend; }
rm -f .cache/w.*; echo "book of $(git rev-parse HEAD) in $W, changed files: $(git status --short src tools bin | wc -l)"
UNCHECKED=1 bun tools/compile.ts src/main.bend .cache/w.bendtt && FRESH=1 THREADS=${THREADS:-2} bun src/Solver/scripts/host.ts bin/solver.wasm .cache/w.bendtt .cache/w.bytes .cache/w.log
echo "exit $?"
