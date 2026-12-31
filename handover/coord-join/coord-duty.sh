# checks raw_fall.bend over the open worktree 3b-parts with raw.bend and follows.bend of coord-join
set -e
W=/var/tmp/bbmerge-coord-duty; R=REPOS; M=$R/bend-bootstrap/.cache/merge; mkdir -p $W/bend
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"
if [ ! -e $W/bend/bend2/bend.ts ]; then git --git-dir=$R/bend-bootstrap/.git archive e0eb8194 | tar -x -C $W; git -C $R/bend-bootstrap/bend archive 6dda2093ab084e21529e1906b3d0e55b8b5ebe50 | tar -x -C $W/bend; ln -sfn $R/bend-bootstrap/node_modules $W/node_modules; fi
rsync -a --delete $R/bb-merge/3b-parts/src/ $W/src/
cp $R/bb-merge/coord-join/src/Targets/Pair/Model/{raw,follows}.bend $M/coord-scratch/raw_fall.bend $W/src/Targets/Pair/Model/
cd $W; export CHK_DIR=/tmp/bend-chk-coord; set +e
for f in raw_loop raw_fall; do echo "== $f"; bash tools/bend-synth/chk.sh src/Targets/Pair/Model/$f.bend 2>&1 | grep -vE '^CHECK|^\$ ' | cut -c1-900; done
