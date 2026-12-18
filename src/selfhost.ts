// selfhost.ts WORK: AGENTS.md 3.8.7. It lowers src/main.bend with `bend -o` into WORK, and runs
// src/Joining/scripts/SelfHost.lean on that book, which checks it, prunes and writes it, and
// interprets our compiler on it, fresh (3.10.2). On success, the binary that the interpreter
// writes becomes src/main.wasm.
//
//   bun src/selfhost.ts WORK

// imports

import { mkdirSync } from "node:fs";
import { join, resolve } from "node:path";
import { getArgs, getBend, getLake, REPO, run } from "./Shared/shared.ts";

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
mkdirSync(work, { recursive: true });

run(getBend(join(REPO, "src/main.bend"), join(work, "main.bendtt")));
run(
  getLake(["lean", "src/Joining/scripts/SelfHost.lean", "--", "-j", "1", "--tstack=4194304"], {
    BOOK: join(work, "main.bendtt"),
    OUTPUT: join(REPO, "src/main.wasm"),
  }),
);
