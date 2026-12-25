// The check of a book by the core (serve.bend) in a module of our backend, to compare it with the kernel
// and with the TypeScript trial (tools/solver-dev/scratchpad/core).
//
//   bun run.ts <core.wasm> <book> [parts, 1]
//
// The book is the bytes that src/Solver/scripts/book.ts writes.
//
// A part is a worker with a store of its own, which takes the next block of defs until none is left. The
// book is read once: each worker starts from a snapshot of that session. src/Solver/Store/bench/trial.ts
// says how to make the module, here from serve.bend.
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
const PIECE = 1 << 21;
// how many defs a command checks
const BLOCK = 16;
// the tags of the tokens that getNames reads, and how many parts each tag from 0 to 32 pops
const NIL = 5;
const BYTE = 6;
const DEF = 13;
const POPS = [0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 5, 1, 1, 2, 3, 1, 2, 3, 2, 3, 3, 3, 1, 1, 1, 3, 0, 3, 0, 3];
const MIB = 2 ** 20;

// functions

const getCommand = (letter: string, numbers: readonly number[]): Bytes => {
  const command = new Uint8Array(1 + 4 * numbers.length);
  command[0] = letter.charCodeAt(0);
  numbers.forEach((n, i) => new DataView(command.buffer).setUint32(1 + 4 * i, n));
  return command;
};

// the names of the defs in the order of the book. The tokens are those of Bk.Book.read (src/Book/impl.bend):
// two bytes each, in postfix order, the last def first. A def pops its type, body and flag after its name
const getNames = (book: Uint8Array): readonly string[] => {
  // each part of the stack that is a name, with its bytes, the last one first
  const stack: (readonly number[] | undefined)[] = [];
  const defs: string[] = [];
  // a name is read in one go, from its end to its start: only the names of the stack are kept
  for (let i = 0; i < book.length; i += 2) {
    const tag = book[i] ?? 0;
    const size = stack.length - (POPS[tag] ?? 0);
    if (tag === DEF) defs.push(String.fromCharCode(...(stack[size + 1] ?? [])));
    if (tag !== NIL) {
      stack.length = size;
      stack.push(undefined);
      continue;
    }
    const bytes: number[] = [];
    while (book[i + 2] === BYTE) bytes.push(book[(i += 2) + 1] ?? 0);
    stack.push(bytes.reverse());
  }
  return defs.reverse();
};

// the session that has the book, and how many defs that has
const getRead = (module: WebAssembly.Module, book: Uint8Array): readonly [Session, number] => {
  const session = getSession(module);
  // 2^22 terms, 2^18 names and 2^21 bytes of names are enough for the book of main.bend
  getTurn(session, getCommand("I", book.length > PIECE * 8 ? [22, 21, 18, 21] : [21, 19, 17, 19]));
  const reply = Array.from({ length: Math.ceil(book.length / PIECE) }, (_, i) =>
    Buffer.from(getTurn(session, Buffer.concat([Buffer.from("B"), book.subarray(i * PIECE, (i + 1) * PIECE)])))).at(-1);
  if (reply?.[0] !== "O".charCodeAt(0)) throw Error(`the bytes are bad after ${reply?.readUInt32BE(1) ?? 0} defs`);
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
  if (wasm === undefined || book === undefined) throw Error("bun run.ts <core.wasm> <book> [parts]");
  const start = performance.now();
  const bytes = readFileSync(book);
  const [session, defs] = getRead(new WebAssembly.Module(readFileSync(wasm)), bytes);
  const read = performance.now() - start;
  const names = getNames(bytes);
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
