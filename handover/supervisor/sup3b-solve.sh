# sup3b-solve.sh ROOT...: the book of only what main of M/sup3b-ROOT.bend needs, and our solver asked for each def of it
set -e
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
for r in "$@"; do
  cp $M/sup3b-$r.bend src/$r.bend
  REACH=1 bun tools/compile.ts src/$r.bend .cache/merge/$r.bendtt
  ls -l .cache/merge/$r.bendtt
  THREADS=1 FRESH=1 bun src/Solver/scripts/host.ts bin/solver.wasm .cache/merge/$r.bendtt .cache/merge/$r.bytes .cache/merge/$r.log
  echo "defs asked: $(grep '^Q ' .cache/merge/$r.log | tr ' ' '\n' | grep -vc '^Q$')"; grep '^Q ' .cache/merge/$r.log | tr ' ' '\n' | grep -E '^main|law|fork' || true
done
