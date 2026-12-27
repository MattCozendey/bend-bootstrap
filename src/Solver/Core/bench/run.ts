// The check of a book by the solver's program (src/Solver/Program/main.bend) in a module of our backend, to compare its time
// and its memory with those of the kernel. The verdict of a book comes from src/Solver/scripts/judge.ts.
//
//   bun run.ts <solver.wasm> <book> [parts, 1]
//
// The book is the bytes that src/Solver/scripts/book.ts writes. search.ts says how to make the module.
//
// A part is a worker with a session of its own, which asks for a run of the defs in one batch. The book is read once: each
// worker starts from a snapshot of that session.
// The shares are closed under what their defs rest on (src/Solver/scripts/shares.ts); with CUT=1 they are runs of the book of one
// count each, as before.
// The env: SHOW=n how many defs that are not found to name, 25; ONLY=name one def.

// imports

import { readFileSync } from "node:fs";
import { isMainThread, parentPort, Worker, workerData } from "node:worker_threads";
import { type Session, getSession, getTurn } from "../../../Session/host.ts";
import { EFFORT, getAnswers, getReaches, getSharedSnapshot, sendBook } from "../../scripts/ask.ts";
import { getCompact } from "../../scripts/compact.ts";
import { type Name, type Reaches, readRefs } from "../../scripts/protocol.ts";
import { getShares } from "../../scripts/shares.ts";
import { getDefs, getLetter } from "./book.ts";

// types

type Task = { readonly wasm: string; readonly book: string; readonly snapshot: SharedArrayBuffer; readonly names: readonly Name[]; readonly share: readonly Name[] };

// lost: the defs that are not found, each with its letter. start and check: the times of the start and of the check, in ms
type Result = { readonly lost: readonly (readonly [Name, string])[]; readonly start: number; readonly check: number; readonly fuel: number; readonly mib: number };

// constants

const MIB = 2 ** 20;
const PAGE = "P".charCodeAt(0);

// functions

// names: those of the book. share: the ones to ask for
const getResult = (session: Session, names: readonly Name[], share: readonly Name[], reaches: Reaches, start: number): Result => {
  const before = performance.now();
  let fuel = 0;
  const rows = getAnswers(
    (command) => {
      const reply = getTurn(session, command);
      // a page has its fuel after the letter, and the reply, when there is one, what is left of it
      if (command[0] === PAGE && reply.length > 0) fuel += Buffer.from(command).readUInt32BE(1) - Buffer.from(reply).readUInt32BE(1);
      return reply;
    },
    { defs: names.map((name) => ({ name })), holes: [] },
    share,
    reaches,
    EFFORT,
  );
  return {
    lost: share.flatMap((name, i) => (rows[i]?.verdict === "found" ? [] : [[name, getLetter(rows[i], name)] as const])),
    start,
    check: performance.now() - before,
    fuel,
    mib: (session.memory.buffer.byteLength + session.flat.buffer.byteLength) / MIB,
  };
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
  if (wasm === undefined || book === undefined) throw Error("bun run.ts <solver.wasm> <book> [parts]");
  const start = performance.now();
  const bytes = readFileSync(book);
  const compact = getCompact(bytes);
  const session = getSession(new WebAssembly.Module(readFileSync(wasm)));
  sendBook((command) => getTurn(session, command), (at, size) => compact.subarray(at, at + size), []);
  const read = performance.now() - start;
  const names = getDefs(bytes).map(({ name }) => name);
  const { ONLY: only, SHOW: show = "25", CUT: cut } = process.env;
  const asked = only === undefined ? names : [only];
  const count = Number(parts);
  const place = (i: number): number => Math.floor((i * asked.length) / count);
  const planned = performance.now();
  const shares = cut === "1" || only !== undefined ? Array.from({ length: count }, (_, i) => asked.slice(place(i), place(i + 1))) : getShares(readRefs([bytes]), count).shares;
  console.log(`${shares.length} shares of ${shares.map((share) => share.length).join(", ")} defs, in ${(performance.now() - planned).toFixed(0)} ms`);
  const results = shares.length === 1
    ? [getResult(session, names, asked, getReaches(() => readRefs([bytes])), 0)]
    : await Promise.all(((snapshot) => shares.map((share) => getWorked({ wasm, book, snapshot, names, share })))(getSharedSnapshot(session)));
  const lost = results.flatMap((result) => result.lost);
  console.log(`${names.length} defs: found ${asked.length - lost.length}, not found ${lost.length}, ${(performance.now() - start).toFixed(0)} ms in all, read ${read.toFixed(0)} ms`);
  results.forEach(({ start, check, fuel, mib }) => console.log(`start ${start.toFixed(0)} ms, check ${check.toFixed(0)} ms, ${fuel} units of fuel, ${mib.toFixed(0)} MiB`));
  lost.slice(0, Number(show)).forEach(([name, letter]) => console.log("NOT FOUND", name, letter));
} else {
  const { wasm, book, snapshot, names, share }: Task = workerData;
  const start = performance.now();
  const session = getSession(new WebAssembly.Module(readFileSync(wasm)), new Uint8Array(snapshot));
  parentPort?.postMessage(getResult(session, names, share, getReaches(() => readRefs([readFileSync(book)])), performance.now() - start));
}
