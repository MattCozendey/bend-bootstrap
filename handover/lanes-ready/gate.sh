# gate.sh COMMIT: makes gate/win from a commit of lanes-ready, with the submodule at its pin
set -e
R=REPO; G=SCRATCH/lr/gate
rm -rf $G/win; mkdir -p $G/win/bend $G/win/.cache; git -C $R archive "$1" -- src tools bin frozen package.json tsconfig.json bun.lock ':!src/Compiler/bench/real.ts' | tar -x -C $G/win
git -C $R/bend archive "$(git -C $R ls-tree "$1" bend | awk '{print $3}')" | tar -x -C $G/win/bend
cd $G/win; bun install --frozen-lockfile 2>&1 | tail -1
