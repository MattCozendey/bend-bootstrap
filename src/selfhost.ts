// selfhost.ts WORK: README 2.5, from the proofs to the native ELF64 binary, in one run.
// src/verdict.ts checks the proofs of src/main.bend, and leaves its book in WORK; nothing checks
// them a second time. On that book, src/Joining/scripts/Trusted.lean checks that it holds what
// the theorems are about, also of the program of src/server.bend, and src/Book/scripts/Write.lean
// writes its pruned book. Then src/main.elf, the last trusted native binary, compiles that, and
// the result compiles it again, so that our compiler's own optimizations apply to it. On success,
// it becomes src/main.elf.
//
//   [FRESH=1] bun src/selfhost.ts WORK
//
// FRESH=1 is verdict.ts's: without it, the proofs that its cache says checked are skipped, which
// is quick, and no verdict. A binary to commit needs it.

// imports

import { chmodSync, copyFileSync, mkdirSync, readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { getArgs, getBend, getFileHash, getLake, HOST, MAIN, REPO, run } from "./Shared/shared.ts";

// functions

// prints why there is no new binary, and stops the script
const stop = (why: string): never => {
  console.error(why);
  process.exit(1);
};

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
const at = (file: string) => join(work, file);
mkdirSync(work, { recursive: true });

run({ cmd: [process.execPath, join(REPO, "src/verdict.ts"), work] });
const hash = getFileHash(at("main.bendtt"));
run(getBend(join(REPO, "src/server.bend"), at("server.bendtt")));
run(
  getLake(["lean", "src/Joining/scripts/Trusted.lean"], {
    BOOK: at("main.bendtt"),
    SERVER: at("server.bendtt"),
  }),
);
run(
  getLake(["lean", "src/Book/scripts/Write.lean"], {
    BOOK: at("main.bendtt"),
    OUTPUT: at("main.book"),
  }),
);

// the native ELF64 binary that a compiler module writes for the pruned book
const getBinary = (module: string, name: string): string => {
  const start = performance.now();
  const output = at(`${name}.elf`);
  const { exitCode } = Bun.spawnSync([process.execPath, HOST, module, at("main.book"), output], {
    stdout: "ignore",
    stderr: "inherit",
  });
  if (exitCode !== 0) stop(`native: ${module} has no result`);
  chmodSync(output, 0o755);
  console.log(`${name}: ${readFileSync(output).length} bytes, ${Math.round(performance.now() - start)} ms`);
  return output;
};

const first = getBinary(MAIN, "first");
const next = getBinary(first, "second");
if (getFileHash(at("main.bendtt")) !== hash) stop("the book changed during the run");
const kept = getFileHash(next) === getFileHash(MAIN);
copyFileSync(next, MAIN);
chmodSync(MAIN, 0o755);
console.log(
  `src/main.elf: ${readFileSync(MAIN).length} bytes${kept ? ", as before" : ""}, from the book ${hash}`,
);
