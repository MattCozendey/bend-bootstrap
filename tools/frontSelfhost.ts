// frontSelfhost.ts WORK: makes bin/front.wasm. `bend -o` writes the book of src/front.bend, and bin/seed.wasm compiles that book
// without the defs that never run. This is the module that trusted_front (src/Solver/Front.lean) is about.
//
// Then it compiles its own source (src/front.bend, all of its imports, and Base), and what this gives compiles the same source
// again: the two must be the same bytes, or our parser and `bend -o` make compilers that differ. The first one has other bytes:
// our parser writes some types of a term that `bend -o` leaves out.
//
// Each compile runs in two engines, bun's JavaScriptCore and node's V8, which must write the same bytes.
//
//   bun tools/frontSelfhost.ts WORK

// imports

import { copyFileSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { FRONT } from "../src/Front/host.ts";
import { getSources } from "../src/Front/sources.ts";
import { getArgs, getBend, getFileHash, getLake, HOST, REPO, run, SEED } from "../src/Shared/shared.ts";

// constants

const SOURCE = join(REPO, "src/front.bend");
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
writeFileSync(at("front.sources"), getSources("M", SOURCE));

run(getBend(SOURCE, at("front.bendtt")));
run(getLake(["lean", "src/Book/scripts/Write.lean"], { BOOK: at("front.bendtt"), OUTPUT: at("front.book") }));

// what a compiler writes for the input, in each engine. One after the other: each may take 3 GB
const getBinary = (module: string, input: string, name: string): string => {
  const start = performance.now();
  const outputs = ENGINES.map(([engine, cmd]) => {
    const output = at(`${name}.${engine}.wasm`);
    run({ cmd: [cmd, HOST, module, input, output], stdout: "ignore" });
    return output;
  });
  if (new Set(outputs.map(getFileHash)).size > 1) stop(`the engines differ: ${outputs.join(", ")}`);
  const [output = stop("no engine")] = outputs;
  if (!WebAssembly.validate(readFileSync(output))) stop(readFileSync(output, "utf8").slice(0, 1000));
  console.log(`${name}: the same bytes in each engine, ${Math.round(performance.now() - start)} ms`);
  return output;
};

const front = getBinary(SEED, at("front.book"), "front");
const first = getBinary(front, at("front.sources"), "first");
const second = getBinary(first, at("front.sources"), "second");
if (getFileHash(first) !== getFileHash(second)) stop("the compiler does not write itself again");
copyFileSync(front, FRONT);
console.log(`${FRONT}: ${readFileSync(FRONT).length} bytes, ${getFileHash(FRONT)}`);
