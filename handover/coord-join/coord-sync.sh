# puts the worktree coord-join into a copy inside WSL; the submodule comes from its pin
set -e
W=/var/tmp/bbmerge-coord; R=REPOS; mkdir -p $W/bend
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"
if [ ! -e $W/bend/bend2/bend.ts ]; then git --git-dir=$R/bend-bootstrap/.git archive 2a20bd7a | tar -x -C $W; git -C $R/bend-bootstrap/bend archive 6dda2093ab084e21529e1906b3d0e55b8b5ebe50 | tar -x -C $W/bend; fi
[ -e $W/node_modules ] || ln -sfn $R/bend-bootstrap/node_modules $W/node_modules
rsync -a --delete $R/bb-merge/coord-join/src/ $W/src/
rsync -a $R/bb-merge/coord-join/bin/ $W/bin/; rsync -a $R/bb-merge/coord-join/tools/ $W/tools/
cd $W
