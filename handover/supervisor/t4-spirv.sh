# usage: t4-spirv.sh COMMIT TEST..: the tests of the SPIR-V model (program random official validator) of a commit
M=REPOS/bend-bootstrap/.cache/merge; R=REPOS/bend-bootstrap
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH:$(dirname $(ls $HOME/spv-pins/cm/bin/cmake $HOME/spv-pins/cm/*/bin/cmake 2>/dev/null | head -1))"
c=$1; shift; T=/var/tmp/bbmerge-4a-spirv-$c; W=/var/tmp/bbmerge-4a-khronos; mkdir -p "$T" "$W"; cd "$T"; cmake --version | head -1
git --git-dir="$R/.git" archive "$c" -- src tools bin package.json tsconfig.json bun.lock ':!src/Compiler/bench/real.ts' | tar -x -C "$T"; [ -e bend ] || ln -s "$R/bend" bend
bun install --frozen-lockfile 2>&1 | tail -1
for t in "$@"; do echo "== $c $t"; /usr/bin/time -f "elapsed %e s, peak process %M KiB" bun src/Targets/Spirv/Model/tests/$t.ts "$W" 2>&1 | tail -25 | cut -c1-300; echo "exit ${PIPESTATUS[0]}"; done
