// compile.ts FILE.bend OUT: compiles a Bend program from its source with bin/front.wasm, our own compiler with its
// own parser. OUT is the WASM module of the program, or its book: as the text that the kernel reads, like the one of
// `bend -o`, when the name ends in .bendtt, and as the bytes of that text (src/Solver/scripts/book.ts) when it ends in
// .book. When the program is refused, it says why, writes nothing, and exits with 1.

// imports

import { readFileSync, writeFileSync } from "node:fs";
import { FRONT, tryOutcome } from "../src/Front/host.ts";
import { getLongBook, readShortBook } from "../src/Front/short.ts";
import { getArgs } from "../src/Shared/shared.ts";
import { getDefText } from "../src/Solver/scripts/show.ts";

// side effects

const [file, out] = getArgs("FILE.bend", "OUT");
const [isBytes, isText] = [out.endsWith(".book"), out.endsWith(".bendtt")];
const outcome = tryOutcome(new WebAssembly.Module(readFileSync(FRONT)), isBytes || isText ? "B" : "M", file);
if ("refused" in outcome) {
  console.error(`Error: ${outcome.refused}`);
  process.exit(1);
}
if (isText) writeFileSync(out, Buffer.concat(Array.from(readShortBook(outcome.bytes), (def) => Buffer.from(`${getDefText(def)}\n\n`)).reverse()));
else writeFileSync(out, isBytes ? getLongBook(outcome.bytes) : outcome.bytes);
