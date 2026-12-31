# usage: t4-whole.sh COMMIT..: emits the whole book of each commit from a clean archive and asks our solver for every def. A diagnosis, no verdict
M=REPOS/bend-bootstrap/.cache/merge; R=REPOS/bend-bootstrap
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"; export LEAN_PATH=/var/tmp/bbmerge-0-ms1UghDv/.lake/build/lib/lean
for c in "$@"; do
  T=$(mktemp -d /var/tmp/bbmerge-4a-whole-XXXXXXXX); H=$(git --git-dir="$R/.git" rev-parse --short "$c")
  git --git-dir="$R/.git" archive "$c" -- src tools bin frozen lakefile.lean lean-toolchain lake-manifest.json package.json tsconfig.json bun.lock ':!src/Compiler/bench/real.ts' | tar -x -C "$T"
  ln -s "$R/bend" "$T/bend"; mkdir -p "$T/.cache/merge"; cd "$T"; echo "== $H in $T"
  UNCHECKED=1 bun tools/compile.ts src/main.bend .cache/merge/whole.bendtt || { echo "== $H EMISSION FAILED"; continue; }
  wc -c .cache/merge/whole.bendtt
  FRESH=1 THREADS=1 bun src/Solver/scripts/host.ts bin/solver.wasm .cache/merge/whole.bendtt .cache/merge/solver.bytes .cache/merge/solver.log > .cache/merge/host.txt 2>&1; e=$?
  grep -v 'defs answered' .cache/merge/host.txt | cut -c1-300; echo "== $H solver exit $e"
done
