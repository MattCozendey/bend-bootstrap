// The host of the solver's program src/Solver/Program/main.bend: asks it for each def of a book, and writes down what each
// session was sent and what it replied. judge.ts starts it, and Judge.lean says yes or no from that log.
//
//   [THREADS=n] [FRESH=1] bun src/Solver/scripts/host.ts <solver.wasm> <BOOK.bendtt> <book bytes> <log>
//
// It writes the bytes of the book itself (bytes.ts), and sends them while it still does.
//
// Each thread asks for a share of the defs, in one batch of a session that holds the whole book. A session checks all that its
// share rests on, so the shares are closed under it (shares.ts), and there are as few of them as the most costly def allows.
// The sessions go on from a snapshot of the one that read the book (src/Session/host.ts); with FRESH=1 there is no
// snapshot, and each reads the book itself. When a session ends by an error, its share is asked again in two halves. Each def
// that is not found shows, with the reason.
//
// What it says goes to stderr. Each thread writes a log of its own, <log>.0 and so on, a line for each command that was
// answered, and at the end all are joined to <log>:
//
//   I                        a session begins
//   B place size             the piece of the book that was sent, in the file of its bytes
//   O fuel                   the book is whole, and has no holes
//   Q name name ...          a batch, with one question for each of these defs
//   P fuel a w c k reply     a page, with its five numbers, and its reply in hex
//
// A session from a snapshot begins with the lines of the session that read the book.

// imports

import { appendFileSync, closeSync, openSync, readFileSync, readSync, writeFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { isMainThread, parentPort, Worker, workerData } from "node:worker_threads";
import { type Session, getSession, getTurn } from "../../Session/host.ts";
import { getArgs } from "../../Shared/shared.ts";
import { EFFORT, getAnswers, getReaches, getSharedSnapshot, sendBook, type Turn } from "./ask.ts";
import { getWritten, writeBook, type Writing } from "./bytes.ts";
import { getRefusal, type Instance, type Name, type Reaches, readRefs, type Row } from "./protocol.ts";
import { getShares, type Shares } from "./shares.ts";
import { getHintText } from "./show.ts";

// types

// the shares for at most count threads, once the bytes of the book are whole
type Planning = Source & { readonly count: number };

// a snapshot of a session that read the book, and the lines of its log
type Copy = { readonly snapshot: SharedArrayBuffer; readonly lines: string };

// where the bytes of the book are, and how many of them (bytes.ts)
type Source = { readonly bytes: string; readonly written: SharedArrayBuffer };

// names: those of the whole book. share: the ones that the thread asks for. copy: none with FRESH=1
type Task = Source & {
  readonly wasm: string;
  readonly log: string;
  readonly copy: Copy | undefined;
  readonly names: readonly Name[];
  readonly share: readonly Name[];
};

// the defs of a batch that are not found, with the reason of each one
type Answer = { readonly asked: number; readonly lost: readonly (readonly [Name, string])[] };

// constants

const STATUS_MS = 30_000;
const MIB = 2 ** 20;
// about what a session takes, and for each byte of the book besides: 664 MiB for a book of 17 MB, 1,066 for one of 47 MB
const [MIB_OF_SESSION, ROOM_OF_BYTE] = [500, 12];
const MEMORY_SHARE = 0.8;

// functions

// a turn of the session that writes its line of the log. names: those of the batch that it gets
const getLogged = (session: Session, names: readonly Name[], write: (line: string) => void): Turn => {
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
    else if (letter === "Q") write(`Q ${names.join(" ")}\n`);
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
  sendWhole(getLogged(session, [], (line) => lines.push(line)), source);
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

// the bytes of the whole file. A piece has whole tokens
function* getPieces(path: string): Generator<Uint8Array> {
  const file = openSync(path, "r");
  const piece = new Uint8Array(2 * MIB);
  for (let size = readSync(file, piece); size > 0; size = readSync(file, piece)) yield piece.subarray(0, size);
  closeSync(file);
}

// the thread: a session for its share, and for each half of a share whose session ended by an error
const answerShare = ({ wasm, log, copy, names, share, ...source }: Task, tell: (answer: Answer) => void): void => {
  const module = new WebAssembly.Module(readFileSync(wasm));
  const instance: Instance<{ readonly name: Name }> = { defs: names.map((name) => ({ name })), holes: [] };
  const reaches = getReaches(() => readRefs(getPieces(source.bytes)));
  const answer = (batch: readonly Name[]): Answer => {
    const session = getSession(module, copy && new Uint8Array(copy.snapshot));
    const turn = getLogged(session, batch, (line) => appendFileSync(log, line));
    if (copy === undefined) sendWhole(turn, source);
    else appendFileSync(log, copy.lines);
    const rows = getAnswers(turn, instance, batch, reaches, EFFORT);
    return { asked: batch.length, lost: batch.flatMap((name, i) => (rows[i]?.verdict === "found" ? [] : [[name, getReason(rows[i], name, reaches)] as const])) };
  };
  const left = [share];
  for (let batch = left.pop(); batch !== undefined; batch = left.pop()) {
    try {
      tell(answer(batch));
    } catch (error) {
      const half = Math.ceil(batch.length / 2);
      if (batch.length > 1) {
        console.error(`a session for ${batch.length} defs ended, so they are asked in two halves: ${error}`);
        left.push(batch.slice(half), batch.slice(0, half));
      } else tell({ asked: 1, lost: batch.map((name) => [name, String(error)]) });
    }
  }
};

// side effects

if (!isMainThread) {
  if ("book" in workerData) writeBook(workerData as Writing);
  else if ("count" in workerData) {
    const { bytes, written, count } = workerData as Planning;
    getWritten(written, Number.POSITIVE_INFINITY);
    parentPort?.postMessage(getShares(readRefs(getPieces(bytes)), count));
  } else answerShare(workerData as Task, (answer) => parentPort?.postMessage(answer));
} else {
  const [wasm, book, bytes, target] = getArgs("<solver.wasm>", "<BOOK.bendtt>", "<book bytes>", "<log>");
  const isFresh = process.env.FRESH === "1";
  const since = performance.now();
  const say = (text: string): void => console.error(`[${((performance.now() - since) / 1000).toFixed(0)} s] ${text}`);
  const written = new SharedArrayBuffer(8);
  const list = `${bytes}.names`;
  new Worker(import.meta.path, { workerData: { book, bytes, names: list, written } satisfies Writing });
  const wanted = Math.max(1, Math.trunc(Number(process.env.THREADS)) || availableParallelism());
  const planned = new Promise<Shares>((done) => new Worker(import.meta.path, { workerData: { bytes, written, count: wanted } satisfies Planning }).once("message", done));
  const copy = isFresh ? undefined : getCopy(new WebAssembly.Module(readFileSync(wasm)), { bytes, written });
  Bun.gc(true);
  say(isFresh ? "each session reads the book" : "the book is read, for all sessions (FRESH=1: for each one)");
  const size = getWritten(written, Number.POSITIVE_INFINITY);
  const names = readFileSync(list, "utf8").split("\n").slice(0, -1);
  // in a part of the memory that is there
  const most = Math.max(1, Math.floor((MEMORY_SHARE * process.availableMemory()) / (MIB_OF_SESSION * MIB + ROOM_OF_BYTE * size)));
  const plan = await planned;
  const { shares, costs } = plan.shares.length <= most ? plan : getShares(readRefs(getPieces(bytes)), most);
  const threads = shares.length;
  say(`${names.length} defs to check in ${threads} threads, with shares of ${shares.map((share) => share.length).join(", ")} defs that rest on ${costs.map((cost) => `${(cost / MIB).toFixed(0)}`).join(", ")} MiB`);
  let [asked, lost] = [0, 0];
  const timer = setInterval(() => say(`${asked}/${names.length} defs answered`), STATUS_MS);
  const logs = Array.from({ length: threads }, (_, i) => `${target}.${i}`);
  logs.forEach((log) => writeFileSync(log, ""));
  await Promise.all(
    logs.map(
      (log, i) =>
        new Promise<void>((done, fail) => {
          const worker = new Worker(import.meta.path, { workerData: { wasm, log, bytes, written, copy, names, share: shares[i] ?? [] } satisfies Task });
          worker.on("message", (answer: Answer) => {
            asked += answer.asked;
            lost += answer.lost.length;
            answer.lost.forEach(([name, why]) => console.error(`NOT FOUND ${name}: ${why}`));
          });
          worker.once("error", fail);
          worker.once("exit", () => done());
        }),
    ),
  );
  clearInterval(timer);
  writeFileSync(target, logs.map((log) => readFileSync(log, "utf8")).join(""));
  say(`the solver finds ${names.length - lost} of ${names.length} defs, with ${threads} threads`);
}
