// The check of a book by the core (core.bend) in a module of our backend, to compare it with the kernel
// and with the TypeScript trial (tools/solver-dev/scratchpad/core).
//
//   bun run.ts <core.wasm> <book.bendtt> [parts, 1]
//
// A part is a worker with a store of its own, which takes the next block of defs until none is left. The
// book is read once: each worker starts from a snapshot of that session. src/Solver/Store/bench/trial.ts
// says how to make the module, here from core.bend.
// The env: SHOW=n how many defs that do not hold to name, 25; ONLY=name one def.

// imports

import { readFileSync } from "node:fs";
import { isMainThread, parentPort, Worker, workerData } from "node:worker_threads";
import { type Session, getSession, getSnapshot, getTurn } from "../../../Session/host.ts";

// types

type Bytes = Uint8Array<ArrayBuffer>;

// some defs from the place from on
type Block = readonly [from: number, count: number];

// next: which block is next, for all workers
type Task = { readonly wasm: string; readonly snapshot: SharedArrayBuffer; readonly next: SharedArrayBuffer; readonly blocks: readonly Block[] };

// marks: the place of each def, and its byte. start and check: the times of the start and of the check, in ms
type Result = {
  readonly marks: readonly (readonly [number, string])[];
  readonly start: number;
  readonly check: number;
  readonly steps: number;
  readonly most: number;
  readonly reads: number;
  readonly mib: number;
};

// constants

// the bytes of a turn: each one takes 16 bytes of the module's memory
const PIECE = 1 << 22;
// how many defs a command checks
const BLOCK = 16;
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

// the session that has the book, and how many defs that has
const getRead = (module: WebAssembly.Module, text: Uint8Array): readonly [Session, number] => {
  const session = getSession(module);
  // 2^22 terms and 2^18 names are enough for the book of main.bend
  getTurn(session, getCommand("I", text.length > PIECE * 4 ? [23, 22, 18] : [21, 19, 17]));
  const reply = getPieces(text)
    .map((piece) => Buffer.from(getTurn(session, Buffer.concat([Buffer.from("T"), piece]))))
    .at(-1);
  if (reply?.[0] !== "O".charCodeAt(0)) throw Error(`the text is bad after ${reply?.readUInt32BE(1) ?? 0} defs`);
  return [session, reply.readUInt32BE(1)];
};

// takes blocks until none is left
const getResult = (session: Session, blocks: readonly Block[], next: Int32Array, start: number): Result => {
  const before = performance.now();
  const replies: { readonly from: number; readonly reply: Buffer }[] = [];
  for (let block = blocks[Atomics.add(next, 0, 1)]; block !== undefined; block = blocks[Atomics.add(next, 0, 1)])
    replies.push({ from: block[0], reply: Buffer.from(getTurn(session, getCommand("C", block))) });
  return {
    marks: replies.flatMap(({ from, reply }) => Array.from(reply.subarray(12).toString("latin1"), (mark, i) => [from + i, mark] as const)),
    start,
    check: performance.now() - before,
    steps: replies.reduce((sum, { reply }) => sum + reply.readUInt32BE(0), 0),
    most: replies.reduce((most, { reply }) => Math.max(most, reply.readUInt32BE(4)), 0),
    reads: replies.reduce((sum, { reply }) => sum + reply.readUInt32BE(8), 0),
    mib: (session.memory.buffer.byteLength + session.flat.buffer.byteLength) / MIB,
  };
};

const getShared = (session: Session): SharedArrayBuffer => {
  const snapshot = getSnapshot(session);
  const shared = new SharedArrayBuffer(snapshot.length);
  new Uint8Array(shared).set(snapshot);
  return shared;
};

const getWorked = (task: Task): Promise<Result> =>
  new Promise((resolve, reject) => {
    const worker = new Worker(import.meta.path, { workerData: task });
    worker.once("message", resolve);
    worker.once("error", reject);
  });

// side effects

if (isMainThread) {
  const [wasm, book, parts = "1"] = process.argv.slice(2);
  if (wasm === undefined || book === undefined) throw Error("bun run.ts <core.wasm> <book.bendtt> [parts]");
  const start = performance.now();
  const text = readFileSync(book);
  const [session, defs] = getRead(new WebAssembly.Module(readFileSync(wasm)), text);
  const read = performance.now() - start;
  const names = getNames(text);
  const { ONLY: only, SHOW: show = "25" } = process.env;
  const blocks: readonly Block[] = only === undefined
    ? Array.from({ length: Math.ceil(defs / BLOCK) }, (_, i) => [i * BLOCK, Math.min(BLOCK, defs - i * BLOCK)] as const)
    : [[names.indexOf(only), 1]];
  const next = new SharedArrayBuffer(4);
  const results = parts === "1"
    ? [getResult(session, blocks, new Int32Array(next), 0)]
    : await Promise.all(((snapshot) => Array.from({ length: Number(parts) }, () => getWorked({ wasm, snapshot, next, blocks })))(getShared(session)));
  const marks = results.flatMap((result) => result.marks);
  const bad = marks.filter(([, mark]) => mark !== "1");
  console.log(`${defs} defs: found ${marks.length - bad.length}, bad ${bad.length}, ${(performance.now() - start).toFixed(0)} ms in all, parse ${read.toFixed(0)} ms`);
  results.forEach(({ start, check, steps, most, reads, mib }) =>
    console.log(`start ${start.toFixed(0)} ms, check ${check.toFixed(0)} ms, ${steps} steps, most ${most} terms, ${reads} reads, ${mib.toFixed(0)} MiB`));
  bad.slice(0, Number(show)).forEach(([place, mark]) => console.log("BAD", names[place], mark));
} else {
  const { wasm, snapshot, next, blocks }: Task = workerData;
  const start = performance.now();
  const session = getSession(new WebAssembly.Module(readFileSync(wasm)), new Uint8Array(snapshot));
  parentPort?.postMessage(getResult(session, blocks, new Int32Array(next), performance.now() - start));
}
