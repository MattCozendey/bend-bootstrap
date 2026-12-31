# makes programs of scratch/ with seed.wasm (no solver: a trial, no proof): module.sh FILE...
set -eu
wt=WORKTREE_WSL
bash $wt/.cache/merge/sync.sh; cd "$(cat $wt/.cache/merge/path)"
rsync -rc "$wt/tools/" tools/; rsync -rc "$wt/bin/" bin/
mkdir -p $wt/.cache/merge/out made
cat > made/make.ts <<'TS'
import { runModule } from "../src/Shared/shared.ts";
runModule("bin/seed.wasm", `made/${process.argv[2]}.book`, `made/${process.argv[2]}.wasm`);
TS
for f in "$@"; do
  UNCHECKED=1 REACH=1 bun tools/compile.ts scratch/$f.bend made/$f.book
  bun made/make.ts $f; cp made/$f.wasm $wt/.cache/merge/out/; ls -la made/$f.wasm
done
