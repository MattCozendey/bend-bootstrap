# usage: t4-wasm.sh COMMIT..: the official WASM tests on the compiled model of each commit, vector scripts only, three times each
M=REPOS/bend-bootstrap/.cache/merge; R=REPOS/bend-bootstrap
export PATH="$HOME/.elan/bin:$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"; export THREADS=${THREADS:-1}
for c in "$@"; do
  T=/var/tmp/bbmerge-4a-wasm-$c; mkdir -p "$T"; cd "$T"
  git --git-dir="$R/.git" archive "$c" -- src tools bin frozen lakefile.lean lean-toolchain lake-manifest.json package.json tsconfig.json bun.lock ':!src/Compiler/bench/real.ts' | tar -x -C "$T"
  [ -e bend ] || ln -s "$R/bend" bend; [ -e .lake ] || cp -a "$(cat $M/t4-path)/.lake" .lake; mkdir -p .cache/merge; cp $M/t4-wasm.ts .cache/merge/
  echo "== $c"; /usr/bin/time -f "elapsed %e s, peak process %M KiB" bun .cache/merge/t4-wasm.ts "$T/.cache/merge/work" 2>&1 | tail -15; tail -12 "$T/.cache/merge/work/compiled3.log" | cut -c1-300; sha256sum .cache/merge/work/kept/runner.wasm
done
