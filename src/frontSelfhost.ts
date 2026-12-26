// frontSelfhost.ts WORK: src/front.wasm compiles its own source (src/front.bend, all of its imports, and Base),
// and what this gives compiles the same source again. Each compile runs in two engines, bun's JavaScriptCore and
// node's V8. All must write the same bytes, which become src/front.wasm. `bend -o` has no part in it.
//
//   [SEED=1] bun src/frontSelfhost.ts WORK
//
// SEED=1 begins without src/front.wasm: `bend -o` writes the book of src/front.bend, and src/main.wasm compiles it.

// imports

import { copyFileSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { FRONT } from "./Front/host.ts";
import { getSources } from "./Front/sources.ts";
import { getArgs, getBend, getFileHash, HOST, MAIN, REPO, run, runModule } from "./Shared/shared.ts";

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

// the first compiler: the one that is there, or one that is made the old way
const getFirst = (): string => {
  if (process.env.SEED !== "1") return FRONT;
  run(getBend(SOURCE, at("seed.bendtt")));
  run({ cmd: [process.execPath, join(REPO, "src/Solver/scripts/book.ts"), at("seed.bendtt"), at("seed.book")] });
  runModule(MAIN, at("seed.book"), at("seed.wasm"));
  return at("seed.wasm");
};

// what a compiler writes for the source, in each engine. One after the other: each may take 3 GB
const getBinary = (module: string, name: string): string => {
  const start = performance.now();
  const outputs = ENGINES.map(([engine, cmd]) => {
    const output = at(`${name}.${engine}.wasm`);
    run({ cmd: [cmd, HOST, module, at("front.sources"), output], stdout: "ignore" });
    return output;
  });
  if (new Set(outputs.map(getFileHash)).size > 1) stop(`the engines differ: ${outputs.join(", ")}`);
  const [output = stop("no engine")] = outputs;
  if (!WebAssembly.validate(readFileSync(output))) stop(readFileSync(output, "utf8").slice(0, 1000));
  console.log(`${name}: the same bytes in each engine, ${Math.round(performance.now() - start)} ms`);
  return output;
};

const first = getBinary(getFirst(), "first");
const second = getBinary(first, "second");
if (getFileHash(first) !== getFileHash(second)) stop("the compiler does not write itself again: run it once more on what it wrote");
copyFileSync(second, FRONT);
console.log(`src/front.wasm: ${readFileSync(FRONT).length} bytes, ${getFileHash(FRONT)}`);
