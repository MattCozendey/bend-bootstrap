// build.ts: the module of a book by a compiler module, such as the compiler with the swaps of `fast`
// (measure/fastdefs/compiler.bend on the branch of src/Compiler/Fast).
//
//   bun measure/specswap/build.ts COMPILER.wasm BOOK OUT.wasm

// imports

import { readFileSync, writeFileSync } from "node:fs";
import { getResult } from "../../src/Front/host.ts";

// side effects

const [compiler = "", book = "", out = ""] = process.argv.slice(2);
const result = getResult(new WebAssembly.Module(readFileSync(compiler)), readFileSync(book));
if ("refused" in result) throw Error(result.refused);
writeFileSync(out, result.bytes);
