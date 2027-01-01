// compile.ts FILE.bend OUT: compiles a Bend program from its source with bin/front.wasm, our own compiler with its
// own parser. OUT is the WASM module of the program, or its SPIR-V program when the name ends in .spirv, or its book:
// as the text that the kernel reads, like the one of `bend -o`, when the name ends in .bendtt, and as the bytes of that
// text (src/Solver/scripts/book.ts) when it ends in .book, and as its compact bytes (src/Front/Short/compact.bend), which
// the solver's sessions read, when it ends in .compact. When the name ends in .pair, it is the ordinary WASM module and then the
// programs of a pair (src/pair.bend), each after its size, or the module alone when the program has no pair, or its pair needs too much memory. Then
// bin/seed.wasm makes the module, from the bytes that src/pair.bend takes, as trusted_pair asks (src/Solver/Pair.lean). When the program is refused, it says why, writes nothing, and exits with 1.
//
// UNCHECKED=1: the book goes out with no answer of our solver, for a judge that checks each def (tools/verdict.ts), and without
// the types that the source wrote and the kernel does not need, as in a book of `bend -o`. A module always waits for the solver.
//
// REACH=1: the book of only the defs that main needs (command R of src/front.bend), with no answer of our solver, as for UNCHECKED=1.

// imports

import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readdirSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { FRONT, getResult, type Outcome, tryOutcome } from "../src/Front/host.ts";
import { getLongBook, readShortBook } from "../src/Front/short.ts";
import { getSources } from "../src/Front/sources.ts";
import { getArgs, REPO, SEED } from "../src/Shared/shared.ts";
import { getDefText } from "../src/Solver/scripts/show.ts";

// constants

// what makes the programs of a pair, and where its module is, by the hash of what made it. The first use makes it
const PAIR = join(REPO, "src/pair.bend");
const PAIRS = join(REPO, ".cache/pair");

// functions

// the bytes of an outcome. When the program is refused, it says why, and stops the script
const getBytes = (outcome: Outcome): Uint8Array => {
  if ("bytes" in outcome) return outcome.bytes;
  console.error(`Error: ${outcome.refused}`);
  return process.exit(1);
};

// side effects

const [file, out] = getArgs("FILE.bend", "OUT");
const [isBytes, isText, isCompact, isSpirv, isPair] = [
  out.endsWith(".book"),
  out.endsWith(".bendtt"),
  out.endsWith(".compact"),
  out.endsWith(".spirv"),
  out.endsWith(".pair"),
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
const front = new WebAssembly.Module(readFileSync(FRONT));
const bytes = getBytes(tryOutcome(front, command, file));
// the parser has up to 4 GB that nothing needs from here on. While it is there, the engine lets the garbage of the text grow as large
Bun.gc(true);
if (isText) writeFileSync(out, Buffer.concat(Array.from(readShortBook(bytes), (def) => Buffer.from(`${getDefText(def)}\n\n`)).reverse()));
else if (isPair) {
  // the solver has found each def of this book, for the module that bin/front.wasm made. That one goes nowhere
  const seed = new WebAssembly.Module(readFileSync(SEED));
  const book = getLongBook(getBytes(tryOutcome(front, "R", file, true)));
  const hash = [getSources("R", PAIR), readFileSync(FRONT), readFileSync(SEED)].reduce((all, part) => all.update(part), createHash("sha256")).digest("hex");
  const module = join(PAIRS, `${hash}.wasm`);
  if (!existsSync(module)) {
    mkdirSync(PAIRS, { recursive: true });
    const old = readdirSync(PAIRS);
    // it comes to its place when it is whole, since another run may read it
    const made = join(PAIRS, `${process.pid}`);
    writeFileSync(made, getBytes(getResult(seed, getLongBook(getBytes(tryOutcome(front, "R", PAIR))))));
    renameSync(made, module);
    old.filter((name) => name.endsWith(".wasm")).forEach((name) => rmSync(join(PAIRS, name), { force: true }));
  }
  const ordinary = getBytes(getResult(seed, book));
  const pair = getResult(new WebAssembly.Module(readFileSync(module)), book);
  const size = Buffer.alloc(4);
  size.writeUInt32LE(ordinary.length);
  writeFileSync(out, Buffer.concat([size, ordinary, ...("bytes" in pair ? [pair.bytes] : [])]));
} else writeFileSync(out, isBytes ? getLongBook(bytes) : bytes);
