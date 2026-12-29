// compile.ts FILE.bend OUT: compiles a Bend program from its source with bin/front.wasm, our own compiler with its
// own parser. OUT is the WASM module of the program, or its SPIR-V program when the name ends in .spirv, or its book:
// as the text that the kernel reads, like the one of `bend -o`, when the name ends in .bendtt, and as the bytes of that
// text (src/Solver/scripts/book.ts) when it ends in .book, and as its compact bytes (src/Front/Short/compact.bend), which
// the solver's sessions read, when it ends in .compact. When the program is refused, it says why, writes nothing, and exits with 1.
//
// UNCHECKED=1: the book goes out with no answer of our solver, for a judge that checks each def (tools/verdict.ts), and without
// the types that the source wrote and the kernel does not need, as in a book of `bend -o`. A module always waits for the solver.
//
// REACH=1: the book of only the defs that main needs (command R of src/front.bend), with no answer of our solver, as for UNCHECKED=1.

// imports

import { readFileSync, writeFileSync } from "node:fs";
import { FRONT, tryOutcome } from "../src/Front/host.ts";
import { getLongBook, readShortBook } from "../src/Front/short.ts";
import { getArgs } from "../src/Shared/shared.ts";
import { getDefText } from "../src/Solver/scripts/show.ts";

// side effects

const [file, out] = getArgs("FILE.bend", "OUT");
const [isBytes, isText, isCompact, isSpirv] = [
  out.endsWith(".book"),
  out.endsWith(".bendtt"),
  out.endsWith(".compact"),
  out.endsWith(".spirv"),
];
const command =
  process.env.REACH === "1" && (isBytes || isText)
    ? "R"
    : isCompact
      ? "C"
      : isBytes || isText
        ? process.env.UNCHECKED === "1"
          ? "U"
          : "B"
        : isSpirv
          ? "S"
          : "M";
const outcome = tryOutcome(new WebAssembly.Module(readFileSync(FRONT)), command, file);
if ("refused" in outcome) {
  console.error(`Error: ${outcome.refused}`);
  process.exit(1);
}
// the parser has up to 4 GB that nothing needs from here on. While it is there, the engine lets the garbage of the text grow as large
Bun.gc(true);
if (isText) writeFileSync(out, Buffer.concat(Array.from(readShortBook(outcome.bytes), (def) => Buffer.from(`${getDefText(def)}\n\n`)).reverse()));
else writeFileSync(out, isBytes ? getLongBook(outcome.bytes) : outcome.bytes);
