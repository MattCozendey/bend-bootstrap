# track pair-spirv: puts its worktree into a copy inside WSL; the submodule comes from its pin
set -e
W=/var/tmp/bbmerge-pspv; R=${REPOS:?folder that holds bend-bootstrap and bb-merge, as WSL sees it}; mkdir -p $W/bend
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"
P=$(git --git-dir=$R/bend-bootstrap/.git ls-tree merge/pair-spirv bend | awk '{print $3}')
if [ ! -e $W/bend/bend2/bend.ts ]; then git --git-dir=$R/bend-bootstrap/.git archive merge/pair-spirv -- . ':!src/Compiler/bench/real.ts' | tar -x -C $W; git -C $R/bend-bootstrap/bend archive "$P" | tar -x -C $W/bend; fi
rsync -a --delete --exclude=/Compiler/bench/real.ts $R/bb-merge/pair-spirv/src/ $W/src/
cd $W
