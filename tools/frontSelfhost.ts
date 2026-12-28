// frontSelfhost.ts WORK: makes bin/front.wasm and bin/server.wasm. The parser of the old bin/front.wasm writes the book of src/front.bend,
// and bin/seed.wasm compiles that book without the defs that never run. This is the module that trusted_front (src/Solver/Front.lean) is
// about. bin/server.wasm, the on-demand server, is made the same way from src/demand.bend, with the new bin/front.wasm.
//
// Then it compiles its own source (src/front.bend, all of its imports, and Base), and what this gives compiles the same source
// again: the two must be the same bytes, or the two parsers make compilers that differ. The first one has other bytes:
// for a module, our parser also writes the types that the source has and the kernel does not need.
//
// Each compile runs in two engines, bun's JavaScriptCore and node's V8, which must write the same bytes.
//
//   [BEND=1] bun tools/frontSelfhost.ts WORK
//
// BEND=1 is src/Front/lower.ts's: then `bend -o` writes the book, and the old bin/front.wasm has no part in the new one. The bytes
// must be the same.

// imports

import { copyFileSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { FRONT } from "../src/Front/host.ts";
import { getSources } from "../src/Front/sources.ts";
import { getPart } from "../src/Front/lower.ts";
import { getArgs, getFileHash, getLake, HOST, REPO, run, SEED } from "../src/Shared/shared.ts";

// constants

const SOURCE = join(REPO, "src/front.bend");
const SERVER_SOURCE = join(REPO, "src/demand.bend");
const SERVER = join(REPO, "bin/server.wasm");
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

// bin/seed.wasm's module for the program of source, whose book the parser of bin/front.wasm writes
const getModule = (source: string, name: string): string => {
  run(getPart(source, at(`${name}.bendtt`)));
  run(getLake(["lean", "src/Book/scripts/Write.lean"], { BOOK: at(`${name}.bendtt`), OUTPUT: at(`${name}.book`) }));
  return getBinary(SEED, at(`${name}.book`), name);
};

// keeps the module as the committed binary
const writeBinary = (module: string, binary: string): void => {
  copyFileSync(module, binary);
  console.log(`${binary}: ${readFileSync(binary).length} bytes, ${getFileHash(binary)}`);
};

const front = getModule(SOURCE, "front");
const first = getBinary(front, at("front.sources"), "first");
const second = getBinary(first, at("front.sources"), "second");
if (getFileHash(first) !== getFileHash(second)) stop("the compiler does not write itself again");
writeBinary(front, FRONT);
writeBinary(getModule(SERVER_SOURCE, "server"), SERVER);
