// The host of the solver's program src/Solver/Program/main.bend: asks it for each def of a book, and writes down what each
// session was sent and what it replied. judge.ts starts it, and Judge.lean says yes or no from that log.
//
//   [THREADS=n] [FRESH=1] [RUNS=1] bun src/Solver/scripts/host.ts <solver.wasm> <BOOK.bendtt> <book bytes> <log>
//
// It writes the compact bytes of the book itself (bytes.ts, compact.ts), and sends them while it still does.
//
// Each thread asks for a share of the defs, in one batch of a session that holds the whole book. A def is found by itself, so
// any split is right. Today's solver checks all that its share rests on, so the shares are closed under it (getShares of
// shares.ts), and there are as few of them as the most costly def allows. RUNS=1: runs of the book of equal cost, one for
// each thread that memory allows (getRuns), for a solver that checks the share alone.
// The sessions go on from a snapshot of the one that read the book (src/Session/host.ts); with FRESH=1 there is no
// snapshot, and each reads the book itself, from its first bytes on. A thread gets its share when it is about to ask: the
// shares need the whole book, and a session reads it meanwhile. When a session ends by an error, its share is asked again in two halves. Each def
// that is not found shows, with the reason.
//
// What it says goes to stderr. Each thread writes a log of its own, <log>.0 and so on, a line for each command that was
// answered, and at the end all are joined to <log>:
//
//   I                        a session begins
//   B place size             the piece of the book that was sent, in the file of its compact bytes
//   O fuel                   the book is whole, and has no holes
//   Q name name ...          a batch, with one question for each of these defs
//   P fuel a w c k reply     a page, with its five numbers, and its reply in hex
//
// A session from a snapshot begins with the lines of the session that read the book.

// imports

import { appendFileSync, closeSync, openSync, readFileSync, readSync, statSync, writeFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { isMainThread, MessageChannel, type MessagePort, parentPort, receiveMessageOnPort, Worker, workerData } from "node:worker_threads";
import { type Session, getSession, getTurn } from "../../Session/host.ts";
import { getArgs } from "../../Shared/shared.ts";
import { EFFORT, getAnswers, getReaches, getSharedSnapshot, sendBook, type Turn } from "./ask.ts";
import { getWritten, writeBook, type Writing } from "./bytes.ts";
import { getRefusal, type Instance, type Name, type Reaches, readRefs, type Row } from "./protocol.ts";
import { getRuns, getShares, type Shares } from "./shares.ts";
import { getHintText } from "./show.ts";

// types

// the shares for at most count threads, once the bytes of the book are whole
type Planning = Source & { readonly count: number };

// a snapshot of a session that read the book, and the lines of its log
type Copy = { readonly snapshot: SharedArrayBuffer; readonly lines: string };

// where the bytes of the book are, and how many of them (bytes.ts)
type Source = { readonly bytes: string; readonly written: SharedArrayBuffer };

// names: those of the whole book. share: the ones that the thread asks for, none when it has no share
type Given = { readonly names: readonly Name[]; readonly share: readonly Name[] };

// copy: none with FRESH=1. The Given comes on the port, once the flag is 1
type Task = Source & {
  readonly wasm: string;
  readonly log: string;
  readonly copy: Copy | undefined;
  readonly port: MessagePort;
  readonly flag: Int32Array;
};

// the defs of a batch that are not found, with the reason of each one
type Answer = { readonly asked: number; readonly lost: readonly (readonly [Name, string])[] };

// constants

const STATUS_MS = 30_000;
const MIB = 2 ** 20;
// about what a session takes, and for each byte of the book besides: 664 MiB for a book of 17 MB, 1,066 for one of 47 MB, and
// four sessions of the book of src/main.bend (160 MB of text) took 8.3 GB at most in all, about 2 GB each
const [MIB_OF_SESSION, ROOM_OF_BYTE] = [500, 6];
const MEMORY_SHARE = 0.8;
const RUNS = process.env.RUNS === "1";
// the bytes of a book for each byte of its text: 1.9 for the book of src/Solver, 1.7 for a book of 15 MB
const TEXT_BYTES = 2;

// functions

// a turn of the session that writes its line of the log. getNames: those of the batch that it gets
const getLogged = (session: Session, getNames: () => readonly Name[], write: (line: string) => void): Turn => {
  let sent = 0;
  return (command) => {
    const reply = getTurn(session, command);
    const { buffer, byteOffset, length } = command;
    const view = new DataView(buffer, byteOffset, length);
    const getNumbers = (count: number): string => Array.from({ length: count }, (_, i) => view.getUint32(1 + 4 * i)).join(" ");
    const letter = String.fromCharCode(command[0] ?? 0);
    if (letter === "I") write("I\n");
    else if (letter === "B") {
      write(`B ${sent} ${length - 1}\n`);
      sent += length - 1;
    } else if (letter === "O") write(`O ${getNumbers(1)}\n`);
    else if (letter === "Q") write(`Q ${getNames().join(" ")}\n`);
    else if (letter === "P") write(`P ${getNumbers(5)} ${Buffer.from(reply).toString("hex")}\n`);
    else throw Error(`the log has no line for the command ${letter}`);
    return reply;
  };
};

const sendWhole = (turn: Turn, { bytes, written }: Source): void => {
  // there is a file from its first bytes on
  getWritten(written, 1);
  const file = openSync(bytes, "r");
  sendBook(
    turn,
    (at, size) => {
      const piece = new Uint8Array(Math.min(size, getWritten(written, at + size) - at));
      if (piece.length > 0 && readSync(file, piece, 0, piece.length, at) !== piece.length) throw Error(`no ${piece.length} bytes at ${at} of ${bytes}`);
      return piece;
    },
    [],
  );
  closeSync(file);
};

// the session goes with the end of the call, so that its memory is free for the threads
const getCopy = (module: WebAssembly.Module, source: Source): Copy => {
  const lines: string[] = [];
  const session = getSession(module);
  sendWhole(getLogged(session, () => [], (line) => lines.push(line)), source);
  return { snapshot: getSharedSnapshot(session), lines: lines.join("") };
};

const getReason = (row: Row<{ readonly name: Name }> | undefined, name: Name, reaches: Reaches): string => {
  const refusal = row && getRefusal(row, name, reaches);
  const hint = refusal ?? row?.hints[0];
  if (hint === undefined) return "no answer";
  const text = getHintText(hint, () => {
    throw Error("a book with no holes has no partial result");
  });
  return refusal === undefined ? `no answer, but a hint: ${text}` : text;
};

// the file of the bytes that write gives, beside the file of the compact bytes that the sessions get
const getPlain = (bytes: string): string => `${bytes}.plain`;

// the bytes of the whole file. A piece has whole tokens
function* getPieces(path: string): Generator<Uint8Array> {
  const file = openSync(path, "r");
  const piece = new Uint8Array(2 * MIB);
  for (let size = readSync(file, piece); size > 0; size = readSync(file, piece)) yield piece.subarray(0, size);
  closeSync(file);
}

// what the host gives the thread: it waits for it
const getGiven = (port: MessagePort, flag: Int32Array): Given => {
  Atomics.wait(flag, 0, 0);
  const given = receiveMessageOnPort(port)?.message as Given | undefined;
  port.close();
  if (given === undefined) throw Error("the host gave no share");
  return given;
};

// the thread: a session for its share, and for each half of a share whose session ended by an error. The first session of
// FRESH=1 reads the book before the share comes; one from the snapshot needs no time for that
const answerShare = ({ wasm, log, copy, port, flag, ...source }: Task, tell: (answer: Answer) => void): void => {
  const module = new WebAssembly.Module(readFileSync(wasm));
  let given: Given | undefined;
  const reaches = getReaches(() => readRefs(getPieces(getPlain(source.bytes))));
  const answer = (part: readonly Name[] | undefined): Answer => {
    let batch = part ?? (copy === undefined ? [] : (given = getGiven(port, flag)).share);
    if (batch.length === 0 && copy !== undefined) return { asked: 0, lost: [] };
    const session = getSession(module, copy && new Uint8Array(copy.snapshot));
    const turn = getLogged(session, () => batch, (line) => appendFileSync(log, line));
    const reading = performance.now();
    if (copy === undefined) sendWhole(turn, source);
    if (copy === undefined) console.error(`a session read the book in ${((performance.now() - reading) / 1000).toFixed(1)} s`);
    else appendFileSync(log, copy.lines);
    if (given === undefined) batch = (given = getGiven(port, flag)).share;
    const instance: Instance<{ readonly name: Name }> = { defs: given.names.map((name) => ({ name })), holes: [] };
    if (batch.length === 0) return { asked: 0, lost: [] };
    const rows = getAnswers(turn, instance, batch, reaches, EFFORT);
    return { asked: batch.length, lost: batch.flatMap((name, i) => (rows[i]?.verdict === "found" ? [] : [[name, getReason(rows[i], name, reaches)] as const])) };
  };
  // part: undefined for the share that the host gives
  const answerAll = (part: readonly Name[] | undefined): void => {
    try {
      tell(answer(part));
    } catch (error) {
      if (given === undefined) throw error;
      const batch = part ?? given.share;
      const half = Math.ceil(batch.length / 2);
      if (batch.length > 1) {
        console.error(`a session for ${batch.length} defs ended, so they are asked in two halves: ${error}`);
        answerAll(batch.slice(0, half));
        answerAll(batch.slice(half));
      } else tell({ asked: 1, lost: batch.map((name) => [name, String(error)]) });
    }
  };
  answerAll(undefined);
};

// side effects

if (!isMainThread) {
  if ("book" in workerData) writeBook(workerData as Writing);
  else if ("count" in workerData) {
    const { bytes, written, count } = workerData as Planning;
    getWritten(written, Number.POSITIVE_INFINITY);
    parentPort?.postMessage((RUNS ? getRuns : getShares)(readRefs(getPieces(getPlain(bytes))), count));
  } else answerShare(workerData as Task, (answer) => parentPort?.postMessage(answer));
} else {
  const [wasm, book, bytes, target] = getArgs("<solver.wasm>", "<BOOK.bendtt>", "<book bytes>", "<log>");
  const isFresh = process.env.FRESH === "1";
  const since = performance.now();
  const say = (text: string): void => console.error(`[${((performance.now() - since) / 1000).toFixed(0)} s] ${text}`);
  const written = new SharedArrayBuffer(8);
  const list = `${bytes}.names`;
  new Worker(import.meta.path, { workerData: { book, bytes, plain: getPlain(bytes), names: list, written } satisfies Writing });
  const wanted = Math.max(1, Math.trunc(Number(process.env.THREADS)) || availableParallelism());
  const planned = new Promise<Shares>((done) => new Worker(import.meta.path, { workerData: { bytes, written, count: wanted } satisfies Planning }).once("message", done));
  const copy = isFresh ? undefined : getCopy(new WebAssembly.Module(readFileSync(wasm)), { bytes, written });
  Bun.gc(true);
  say(isFresh ? "each session reads the book" : "the book is read, for all sessions (FRESH=1: for each one)");
  // with FRESH=1 the sessions begin before the bytes are whole: the text of the book has about half as many
  const size = isFresh ? TEXT_BYTES * statSync(book).size : getWritten(written, Number.POSITIVE_INFINITY);
  // in a part of the memory that is there
  const most = Math.max(1, Math.floor((MEMORY_SHARE * process.availableMemory()) / (MIB_OF_SESSION * MIB + ROOM_OF_BYTE * size)));
  const count = Math.min(wanted, most);
  let [asked, lost] = [0, 0];
  const logs = Array.from({ length: count }, (_, i) => `${target}.${i}`);
  logs.forEach((log) => writeFileSync(log, ""));
  const threads = logs.map((log) => {
    const { port1, port2 } = new MessageChannel();
    const flag = new Int32Array(new SharedArrayBuffer(4));
    const worker = new Worker(import.meta.path, { workerData: { wasm, log, bytes, written, copy, port: port2, flag } satisfies Task, transferList: [port2] });
    worker.on("message", (answer: Answer) => {
      asked += answer.asked;
      lost += answer.lost.length;
      answer.lost.forEach(([name, why]) => console.error(`NOT FOUND ${name}: ${why}`));
    });
    const ended = new Promise<void>((done, fail) => {
      worker.once("error", fail);
      worker.once("exit", () => done());
    });
    const give = (given: Given): void => {
      port1.postMessage(given);
      Atomics.store(flag, 0, 1);
      Atomics.notify(flag, 0);
    };
    return { log, worker, ended, give };
  });
  const plan = await planned;
  const all = plan.shares.length <= count ? plan : (RUNS ? getRuns : getShares)(readRefs(getPieces(getPlain(bytes))), count);
  // ONLY=name: only the share of that def, to time its session
  const only = process.env.ONLY;
  const kept0 = all.shares.flatMap((share, i) => (only === undefined || share.includes(only) ? [i] : []));
  const [shares, costs] = [kept0.map((i) => all.shares[i] ?? []), kept0.map((i) => all.costs[i] ?? 0)];
  const names = readFileSync(list, "utf8").split("\n").slice(0, -1);
  say(`${names.length} defs to check in ${shares.length} threads, with shares of ${shares.map((share) => share.length).join(", ")} defs, whose work is ${costs.map((cost) => `${(cost / MIB).toFixed(0)}`).join(", ")} MiB`);
  // a thread with no share stops: with FRESH=1 it would read the book for nothing
  const kept = threads.filter((thread, i) => {
    if (i < shares.length) thread.give({ names, share: shares[i] ?? [] });
    else void thread.worker.terminate();
    return i < shares.length;
  });
  const timer = setInterval(() => say(`${asked}/${names.length} defs answered`), STATUS_MS);
  await Promise.all(threads.map(({ ended }) => ended));
  clearInterval(timer);
  writeFileSync(target, kept.map(({ log }) => readFileSync(log, "utf8")).join(""));
  say(`the solver finds ${names.length - lost} of ${names.length} defs, with ${kept.length} threads`);
}
