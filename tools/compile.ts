// compile.ts FILE.bend OUT: compiles a Bend program from its source with bin/front.wasm, our own compiler with its
// own parser. OUT is the WASM module of the program, or, when its name ends in .book, the bytes of the
// program's book, which are those of `bend -o` and src/Solver/scripts/book.ts. When the program is refused, it
// says why, writes nothing, and exits with 1.

// imports

import { readFileSync, writeFileSync } from "node:fs";
import { FRONT, tryOutcome } from "../src/Front/host.ts";
import { getArgs } from "../src/Shared/shared.ts";

// side effects

const [file, out] = getArgs("FILE.bend", "OUT");
const outcome = tryOutcome(new WebAssembly.Module(readFileSync(FRONT)), out.endsWith(".book") ? "B" : "M", file);
if ("refused" in outcome) {
  console.error(`Error: ${outcome.refused}`);
  process.exit(1);
}
writeFileSync(out, outcome.bytes);
