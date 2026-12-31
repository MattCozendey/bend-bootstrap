# our own solver over single files: pw-own.sh TREE FILE.. ; TREE is a worktree in bb-merge, FILE a path from its root
T=$1; shift; W=/var/tmp/bbmerge-own-$T; R=REPOS; mkdir -p $W/bend
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"
set -e
if [ ! -e $W/bend/bend2/bend.ts ]; then git --git-dir=$R/bend-bootstrap/.git archive merge/$T | tar -x -C $W; git -C $R/bend-bootstrap/bend archive 6dda2093ab084e21529e1906b3d0e55b8b5ebe50 | tar -x -C $W/bend; fi
for d in src tools bin; do rsync -a --delete $R/bb-merge/$T/$d/ $W/$d/; done; cp $R/bb-merge/$T/package.json $W/
cd $W; bun run check "$@" 2>&1 | cut -c1-900
