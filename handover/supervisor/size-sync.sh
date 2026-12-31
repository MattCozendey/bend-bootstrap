# puts the worktree bb-merge/size into a copy inside WSL; the submodule comes from its pin
set -e
W=/var/tmp/bbmerge-size; R=REPOS; mkdir -p $W/bend
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"
if [ ! -e $W/bend/bend2/bend.ts ]; then git --git-dir=$R/bend-bootstrap/.git archive bbe18796 | tar -x -C $W; git -C $R/bend-bootstrap/bend archive 6dda2093ab084e21529e1906b3d0e55b8b5ebe50 | tar -x -C $W/bend; fi
if [ -z "${NOSYNC:-}" ]; then rsync -a --delete $R/bb-merge/size/src/ $W/src/; fi
cd ${WDIR:-$W}
