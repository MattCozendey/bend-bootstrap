# usage: t4-solver-gen.sh: src/ of worktree 4a in the scratch folder, then src/Solver/Generated from the two .bendtt files (src/Solver/generate.ts),
# copied back to the worktree; then the Solver library is built
M=REPOS/bend-bootstrap/.cache/merge; W=REPOS/bb-merge/4a
cd "$(cat $M/t4-path)" || exit 1; export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.elan/bin:$HOME/.bun/bin:$PATH"
for d in src tools bin; do rsync -a --checksum --delete $W/$d/ $d/; done; cp $W/lakefile.lean $W/package.json $W/lake-manifest.json .; mkdir -p work
time bun -e 'import { getPart } from "./src/Front/lower.ts"; import { run } from "./src/Shared/shared.ts"; import { join } from "node:path"; const P = process.cwd();
  for (const [f, o] of [["src/Solver/Program/spec.bend", "spec.bendtt"], ["src/Solver/Program/proofs/main.bend", "program.bendtt"]]) run(getPart(join(P, f), join(P, "work", o)));' || exit 2
ls -la work/spec.bendtt work/program.bendtt
time bun src/Solver/generate.ts work/spec.bendtt work/program.bendtt || exit 3
cp src/Solver/Generated/*.lean $W/src/Solver/Generated/; git -C $W status --short 2>/dev/null | head
