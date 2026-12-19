// selfhost.ts WORK: AGENTS.md 3.8.7. It lowers src/main.bend with `bend -o` into WORK, and runs
// src/Joining/scripts/SelfHost.lean on that book, which checks it, prunes and writes it, and
// interprets our compiler on it, fresh (3.10.2). On success, the binary that the interpreter
// writes becomes src/main.wasm.
//
//   bun src/selfhost.ts WORK

// imports

import { copyFileSync, mkdirSync } from "node:fs";
import { join, resolve } from "node:path";
import { getArgs, getBend, getLake, REPO, run } from "./Shared/shared.ts";
import { assemble } from "../tools/fast-compiler/assemble.ts";

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
mkdirSync(work, { recursive: true });

run(getBend(join(REPO, "src/main.bend"), join(work, "main.bendtt")));
run(
  getLake(["lean", "src/Joining/scripts/SelfHost.lean", "--", "-j", "1", "--tstack=4194304"], {
    BOOK: join(work, "main.bendtt"),
    OUTPUT: join(work, "main.wasm"),
  }),
);

// Keep the interpreter product and the linked compiler distinguishable.
run(getBend(join(REPO, "src/entry.bend"), join(work, "entry.bendtt")));
run(getLake(["lean", "src/Shared/scripts/Verdict.lean", "--", "-j", "1", "--tstack=4194304"], {
  BOOK: join(work, "entry.bendtt"), FRESH: "1", SHARD: "0/1",
}));
for (const stage of ["main", "entry"]) {
  run(getLake(["lean", "src/Book/scripts/Write.lean", "--", "-j", "1", "--tstack=4194304"], {
    BOOK: join(work, stage + ".bendtt"), OUTPUT: join(work, stage + ".book"),
  }));
}
assemble(work);
for (const name of ["main.wasm", "fast.wasm"]) {
  copyFileSync(join(work, name), join(REPO, "src", name));
}
