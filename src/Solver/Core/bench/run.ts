// The check of a book by the core (core.bend) in a module of our backend, to compare it with the kernel
// and with the TypeScript trial (tools/solver-dev/scratchpad/core).
//
//   bun run.ts <core.wasm> <book.bendtt> [parts, 1]
//
// A part is a worker with a store of its own, which reads the whole book and checks each parts-th
// block of the defs. src/Solver/Store/bench/trial.ts says how to make the module, here from core.bend.
// The env: SHOW=n how many defs that do not hold to name, 25; ONLY=name one def.

// imports

import { readFileSync } from "node:fs";
import { getSession, getTurn } from "../../../Session/host.ts";

// types

type Bytes = Uint8Array<ArrayBuffer>;

type Task = { readonly wasm: string; readonly book: string; readonly part: number; readonly parts: number; readonly only?: string };

// bad: the defs that do not hold, with their bytes. ms: the times of the parse and of the check
type Result = {
  readonly defs: number;
  readonly found: number;
  readonly bad: readonly (readonly [string, string])[];
  readonly parse: number;
  readonly check: number;
  readonly steps: number;
  readonly most: number;
  readonly mib: number;
};

// constants

// the bytes of a turn: each one takes 16 bytes of the module's memory
const PIECE = 1 << 22;
// how many defs a command checks
const BLOCK = 64;
const NEWLINE = 10;
const SPACE = 32;
const MIB = 2 ** 20;

// functions

const getCommand = (letter: string, numbers: readonly number[]): Bytes => {
  const command = new Uint8Array(1 + 4 * numbers.length);
  command[0] = letter.charCodeAt(0);
  numbers.forEach((n, i) => new DataView(command.buffer).setUint32(1 + 4 * i, n));
  return command;
};

// the first def that begins at the byte from or after it: no line in a def begins with a letter
const getStart = (text: Uint8Array, from: number): number => {
  if (from >= text.length) return text.length;
  const line = text.indexOf(NEWLINE, from);
  if (line < 0) return text.length;
  const next = text[line + 1];
  return next === undefined || (next !== NEWLINE && next !== SPACE) ? line + 1 : getStart(text, line + 1);
};

// the text in pieces of whole defs
const getPieces = (text: Uint8Array): readonly Uint8Array[] =>
  Array.from({ length: Math.ceil(text.length / PIECE) }, (_, i) => [i === 0 ? 0 : getStart(text, i * PIECE - 1), getStart(text, (i + 1) * PIECE - 1)] as const)
    .filter(([from, to]) => from < to)
    .map(([from, to]) => text.subarray(from, to));

const getNames = (text: Buffer): readonly string[] =>
  Array.from(text.toString("latin1").matchAll(/^(?:opaque )?([\w.]+) : /gm), ([, name]) => name ?? "");

const getResult = ({ wasm, book, part, parts, only }: Task): Result => {
  const text = readFileSync(book);
  const session = getSession(new WebAssembly.Module(readFileSync(wasm)));
  // 2^22 terms and 2^18 names are enough for the book of main.bend
  const large = text.length > PIECE * 4;
  const start = performance.now();
  getTurn(session, getCommand("I", large ? [22, 21, 18] : [21, 19, 17]));
  const replies = getPieces(text).map((piece) => Buffer.from(getTurn(session, Buffer.concat([Buffer.from("T"), piece]))));
  const defs = replies.at(-1)?.readUInt32BE(1) ?? 0;
  if (replies.at(-1)?.[0] !== "O".charCodeAt(0)) throw Error(`the text is bad after ${defs} defs`);
  const parsed = performance.now();
  const names = getNames(text);
  const blocks = (
    only === undefined
      ? Array.from({ length: Math.ceil(defs / BLOCK) }, (_, i) => [i * BLOCK, Math.min(BLOCK, defs - i * BLOCK)] as const).filter((_, i) => i % parts === part)
      : [[names.indexOf(only), 1] as const]
  ).map(([from, count]) => {
    const reply = Buffer.from(getTurn(session, getCommand("C", [from, count])));
    return { from, steps: reply.readUInt32BE(0), most: reply.readUInt32BE(4), marks: reply.subarray(8).toString("latin1") };
  });
  const end = performance.now();
  const marks = blocks.flatMap(({ from, marks }) => Array.from(marks, (mark, i) => [names[from + i] ?? "", mark] as const));
  const bad = marks.filter(([, mark]) => mark !== "1");
  return {
    defs,
    found: marks.length - bad.length,
    bad,
    parse: parsed - start,
    check: end - parsed,
    steps: blocks.reduce((sum, { steps }) => sum + steps, 0),
    most: Math.max(...blocks.map(({ most }) => most)),
    mib: (session.memory.buffer.byteLength + session.flat.buffer.byteLength) / MIB,
  };
};

// side effects

if (Bun.isMainThread) {
  const [wasm, book, parts = "1"] = process.argv.slice(2);
  if (wasm === undefined || book === undefined) throw Error("bun run.ts <core.wasm> <book.bendtt> [parts]");
  const start = performance.now();
  const only = process.env["ONLY"];
  const tasks = Array.from({ length: Number(parts) }, (_, part): Task => ({ wasm, book, part, parts: Number(parts), ...(only === undefined ? {} : { only }) }));
  const results = await Promise.all(
    tasks.map((task) => tasks.length === 1
      ? getResult(task)
      : new Promise<Result>((resolve, reject) => {
          const worker = new Worker(import.meta.path);
          worker.onmessage = ({ data }: MessageEvent<Result>) => {
            worker.terminate();
            resolve(data);
          };
          worker.onerror = ({ message }) => reject(Error(message));
          worker.postMessage(task);
        })),
  );
  const bad = results.flatMap((result) => result.bad);
  const found = results.reduce((sum, result) => sum + result.found, 0);
  console.log(`${results[0]?.defs ?? 0} defs: found ${found}, bad ${bad.length}, ${(performance.now() - start).toFixed(0)} ms in all`);
  results.forEach(({ parse, check, steps, most, mib }) =>
    console.log(`parse ${parse.toFixed(0)} ms, check ${check.toFixed(0)} ms, ${steps} steps, most ${most} terms, ${mib.toFixed(0)} MiB`));
  bad.slice(0, Number(process.env["SHOW"] ?? 25)).forEach(([name, mark]) => console.log("BAD", name, mark));
} else {
  self.onmessage = ({ data }: MessageEvent<Task>) => {
    self.postMessage(getResult(data));
  };
}
