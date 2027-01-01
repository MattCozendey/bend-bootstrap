// selfhost.ts WORK: README 2.5, from the proofs to the binary, in one run. tools/verdict.ts checks
// the proofs of src/main.bend, and leaves its book in WORK; nothing checks them a second time. On
// that book, src/Joining/scripts/Trusted.lean checks that it holds what the theorems are about,
// also of the programs of src/server.bend and src/front.bend, and src/Book/scripts/Write.lean writes its pruned book. Then bin/seed.wasm, the last trusted
// binary, compiles that, and the result compiles it again, so that our compiler's own
// optimizations apply to it. By next_binary (src/Joining/SelfHost.lean), this gives the binary
// that the interpreter would write. Each of the two compiles runs in two engines, bun's
// JavaScriptCore and node's V8, which must write the same bytes. On success, they become
// bin/seed.wasm, and the solver of the book bin/solver.wasm (src/Solver/scripts/accepted.ts).
//
//   [KERNEL=1 [FIRST=1]] [FRESH=1] [BEND=1] bun tools/selfhost.ts WORK
//
// BEND=1 is src/Front/lower.ts's: `bend -o` makes the books, and not our own parser.
// KERNEL=1, FIRST=1 and FRESH=1 are verdict.ts's: who judges the proofs, whether the kernel stops at the first failure, and
// whether it is a verdict or only a forecast. A binary to commit needs FRESH=1.

// imports

import { copyFileSync, mkdirSync, readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { getMain, getPart } from "../src/Front/lower.ts";
import { writeBin } from "../src/Solver/scripts/accepted.ts";
import { getArgs, getFileHash, getLake, HOST, REPO, run, SEED } from "../src/Shared/shared.ts";

// constants

const ENGINES = [
  ["bun", process.execPath],
  ["node", "node"],
] as const;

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

const { book } = getMain(work);
run({ cmd: [process.execPath, join(REPO, "tools/verdict.ts"), work] });
const hash = getFileHash(book);
run(getPart(join(REPO, "src/server.bend"), at("server.bendtt")));
run(getPart(join(REPO, "src/front.bend"), at("front.bendtt")));
run(
  getLake(["lean", "src/Joining/scripts/Trusted.lean", "--", "--tstack=4194304"], {
    BOOK: book,
    SERVER: at("server.bendtt"),
    FRONT: at("front.bendtt"),
  }),
);
run(
  getLake(["lean", "src/Book/scripts/Write.lean"], {
    BOOK: book,
    OUTPUT: at("main.book"),
  }),
);

// the file of what a module writes for the pruned book, in each engine at once
// It has no def %steps, so the compiler does not ask the solver; a checked compile needs that def, and a book not pruned: with the defs that types name.
const getBinary = async (module: string, name: string): Promise<string> => {
  const start = performance.now();
  const outputs = await Promise.all(
    ENGINES.map(async ([engine, cmd]) => {
      const output = at(`${name}.${engine}.wasm`);
      const child = Bun.spawn([cmd, HOST, module, at("main.book"), output], { stdout: "ignore", stderr: "inherit" });
      if ((await child.exited) !== 0) stop(`${engine}: ${module} has no result`);
      return output;
    }),
  );
  if (new Set(outputs.map(getFileHash)).size > 1) stop(`the engines differ: ${outputs.join(", ")}`);
  console.log(`${name}: the same bytes in each engine, ${Math.round(performance.now() - start)} ms`);
  return outputs[0] ?? stop("no engine");
};
const next = await getBinary(await getBinary(SEED, "first"), "second");
if (getFileHash(book) !== hash) stop("the book changed during the run");
const kept = getFileHash(next) === getFileHash(SEED);
copyFileSync(next, SEED);
writeBin(hash);
console.log(
  `bin/seed.wasm: ${readFileSync(SEED).length} bytes${kept ? ", as before" : ""}, from the book ${hash}`,
);
