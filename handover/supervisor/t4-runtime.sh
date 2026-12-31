# usage: t4-runtime.sh: the module that holds only the runtime (Status.module), as main's compiler (44b0df73) and as ours write it
M=REPOS/bend-bootstrap/.cache/merge; export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"
go() { # folder, file prefix of the build, name
  cd "$1" || exit 1; mkdir -p work/rt
  cat > src/zz_rt.bend <<B
import Base
import ./Compiler/Native/impl.bend as Nt
import ./Compiler/Build/impl.bend as Bd
import ./$2/Build/impl.bend as Bui

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match i:
    case _:
      Bui.Status.module(Bui.Own.runtime(Bd.Own{}), Nt.Status.none())
B
  cat > work/rt/go.ts <<'T'
import { writeBooks } from "WRITE";
import { runModule } from "../../src/Shared/shared.ts";
import { join } from "node:path"; import { writeFileSync } from "node:fs";
const w = join(process.cwd(), "work/rt"); writeBooks([join(process.cwd(), "src/zz_rt.bend")], w); writeFileSync(join(w, "empty"), "");
runModule(join(process.cwd(), "bin/seed.wasm"), join(w, "zz_rt.book"), join(w, "zz_rt.wasm")); runModule(join(w, "zz_rt.wasm"), join(w, "empty"), join(w, "runtime.wasm"));
T
  f=$(grep -rln 'export const writeBooks' src tools --include=*.ts | head -1); sed -i "s#WRITE#../../$f#" work/rt/go.ts
  /usr/bin/time -f "$3 %e s peak %M KiB" bun work/rt/go.ts; rm -f src/zz_rt.bend; ls -la work/rt/runtime.wasm; sha256sum work/rt/runtime.wasm; cp work/rt/runtime.wasm $M/t4-rt/$3.wasm
}
go /var/tmp/bbmerge-4a-spirv-44b0df73 Compiler/Wasm main; go "$(cat $M/t4-path)" Targets/Wasm ours
cmp $M/t4-rt/main.wasm $M/t4-rt/ours.wasm && echo SAME BYTES
