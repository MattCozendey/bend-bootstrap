// The host of the solver's program src/Solver/Core/serve.bend: asks it for each def of a book, and writes down
// what each session was sent and what it replied. Judge.lean starts it, and says yes or no from that log.
//
//   [THREADS=n] [STRICT=1] bun src/Solver/scripts/host.ts <serve.wasm> <book bytes> <names> <log>
//
// Each session holds the whole book and checks a share of the defs, the next free BLOCK of them at a time.
// The threads after the first one go on from a snapshot of the session that read the book
// (src/Session/host.ts); with STRICT=1 there is no snapshot, and each thread reads the book itself. Each def
// that has no 1 shows, with the reason. A def that ran out of steps is asked again, in a store of twice the
// size, up to the largest one. So is the whole book, when a session that read it answers no def at all: then its
// store does not hold the book, although the replies to B may say that it does.
//
// What it says goes to stderr, since stdout is that of Judge.lean. Each thread writes a log of its own, <log>.0
// and so on, a line for each request in the order in which they go out, and at the end all are joined to <log>:
//
//   I a b c d            a session begins: the four numbers
//   B place size         the piece of the book that was sent, in the file of its bytes
//   C start count reply  the reply in hex. A question that ended its session by an error has no line
//
// A session from a snapshot begins with the lines of the session that read the book.

// imports

import { appendFileSync, closeSync, openSync, readFileSync, readSync, writeFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { isMainThread, parentPort, Worker, workerData } from "node:worker_threads";
import { type Session, getSession, getSnapshot, getTurn } from "../../Session/host.ts";
import { getArgs } from "../../Shared/shared.ts";

// types

type Bytes = Uint8Array<ArrayBuffer>;

// count defs from the index from on
type Block = { readonly from: number; readonly count: number };

// a session that was sent the book. isRead: its store holds the book, so it answers
type Loaded = { readonly session: Session; readonly isRead: boolean };

// a snapshot of such a session, and the lines of its log
type Copy = { readonly snapshot: SharedArrayBuffer; readonly lines: string; readonly isRead: boolean };

// next: which block is next, for all threads. copy: none in the strict way
type Task = {
  readonly wasm: string;
  readonly log: string;
  readonly bytes: string;
  readonly defs: number;
  readonly rooms: Rooms;
  readonly copy: Copy | undefined;
  readonly next: SharedArrayBuffer;
  readonly blocks: readonly Block[];
};

// how large a store is, as exponents of 2: the numbers of I
type Rooms = { readonly rows: number; readonly names: number; readonly ends: number };

// marks: a letter for each def of the block, or why the session ended. A block of no def says that the store of the
// thread does not hold the book
type Answer = Block & { readonly marks: string; readonly error?: string };

// constants

// the bytes of a turn, an even number, so whole tokens: each one takes 16 bytes of the module's memory, and may take
// a step, of which a turn has as many as the store has room for terms. So a piece has at most half as many bytes
// as the store has terms
const MOST_PIECE = 19;
// how many defs a command checks
const BLOCK = 16;
// how many defs a session that read the book is asked for first, to see whether it answers
const PROBES = 4;
const STATUS_MS = 30_000;
const MIB = 2 ** 20;
// the store has 2^LEAST to 2^MOST terms, and one for each BYTES_OF_TERM bytes of the book: our own has one
// term in 89 bytes, and the check of a def takes as many steps as there is room for more terms
const [LEAST, MOST] = [16, 24];
const BYTES_OF_TERM = 64;
// the store has a row for each different end of a name. Those of the defs are most of them, 96 % in our own book
const ROWS_OF_END = 1.1;
// about what a session takes: 1,105 MiB with 2^23 terms, 665 with 2^22, 201 with 2^18
const [MIB_OF_SESSION, BYTES_OF_ROW] = [160, 120];
const MEMORY_SHARE = 0.8;
// what a reply to C has before its letters
const HEAD = 12;
const FOUND = "1";
const OPEN = "?";
// what each letter of a def says (src/Solver/Core/impl.bend)
const REASONS: Record<string, string> = {
  T: "its type is no type",
  V: "its body has not the type",
  L: "the live check does not hold",
  N: "an earlier def has its name",
  [OPEN]: "no answer: out of steps",
};

// functions

// the least power of 2 that is n or more, by its exponent
const getExponent = (n: number): number => Math.ceil(Math.log2(n));

// how many different ends the names have together: in the order of their letters from the last one on, what a
// name shares with any name before it, it shares with the one just before it
const getEnds = (names: readonly string[]): number => {
  const sorted = names.map((name) => Buffer.from(name).reverse().toString("latin1")).sort();
  let ends = 0;
  sorted.forEach((name, i) => {
    const before = sorted[i - 1] ?? "";
    let shared = 0;
    while (shared < name.length && name[shared] === before[shared]) shared++;
    ends += name.length - shared;
  });
  return ends;
};

const getCommand = (letter: string, numbers: readonly number[]): Bytes => {
  const command = new Uint8Array(1 + 4 * numbers.length);
  command[0] = letter.charCodeAt(0);
  numbers.forEach((n, i) => new DataView(command.buffer).setUint32(1 + 4 * i, n));
  return command;
};

// the letters of these defs
const getAnswer = (session: Session, { from, count }: Block, write: (line: string) => void): string => {
  const reply = Buffer.from(getTurn(session, getCommand("C", [from, count])));
  write(`C ${from} ${count} ${reply.toString("hex")}\n`);
  return reply.toString("latin1", HEAD, HEAD + count);
};

// sends the whole book, of so many defs, to a new session with such a store. write takes each line of the log
const getLoaded = (module: WebAssembly.Module, bytes: string, count: number, { rows, names, ends }: Rooms, write: (line: string) => void): Loaded => {
  const session = getSession(module);
  const numbers = [rows, rows - 1, names, ends];
  write(`I ${numbers.join(" ")}\n`);
  getTurn(session, getCommand("I", numbers));
  const file = openSync(bytes, "r");
  const piece = 2 ** Math.min(MOST_PIECE, rows - 1);
  const command = Buffer.alloc(1 + piece, "B");
  let isRead = false;
  for (let at = 0, size = readSync(file, command, 1, piece, null); size > 0; size = readSync(file, command, 1, piece, null)) {
    write(`B ${at} ${size}\n`);
    isRead = getTurn(session, command.subarray(0, 1 + size))[0] === "O".charCodeAt(0);
    at += size;
  }
  closeSync(file);
  const probes = Array.from({ length: Math.min(PROBES, count) }, (_, i) => Math.floor(((i + 1) * count) / PROBES) - 1).filter((place) => place >= 0);
  return { session, isRead: isRead && probes.some((place) => getAnswer(session, { from: place, count: 1 }, write) !== OPEN) };
};

// the session goes with the end of the call, so that its memory is free for the threads
const getCopy = (module: WebAssembly.Module, bytes: string, count: number, rooms: Rooms): Copy => {
  const lines: string[] = [];
  const { session, isRead } = getLoaded(module, bytes, count, rooms, (line) => lines.push(line));
  const taken = getSnapshot(session);
  const snapshot = new SharedArrayBuffer(taken.length);
  new Uint8Array(snapshot).set(taken);
  return { snapshot, lines: lines.join(""), isRead };
};

// the thread: takes blocks until none is left. After a session that ended, it begins one again
const answerBlocks = ({ wasm, log, bytes, defs, rooms, copy, next, blocks }: Task, tell: (answer: Answer) => void): void => {
  const module = new WebAssembly.Module(readFileSync(wasm));
  const write = (line: string): void => appendFileSync(log, line);
  const getNew = (): Loaded => {
    if (copy === undefined) return getLoaded(module, bytes, defs, rooms, write);
    write(copy.lines);
    return { session: getSession(module, new Uint8Array(copy.snapshot)), isRead: copy.isRead };
  };
  const turns = new Int32Array(next);
  let { session, isRead } = getNew();
  if (!isRead) return tell({ from: 0, count: 0, marks: "" });
  for (let block = blocks[Atomics.add(turns, 0, 1)]; block !== undefined; block = blocks[Atomics.add(turns, 0, 1)]) {
    try {
      tell({ ...block, marks: getAnswer(session, block, write) });
    } catch (error) {
      tell({ ...block, marks: "", error: String(error) });
      ({ session } = getNew());
    }
  }
};

// runs the threads until no block is left. first: the number of the first one's log
const runThreads = async (task: Task, first: number, threads: number, tell: (answer: Answer) => void): Promise<void> => {
  await Promise.all(
    Array.from(
      { length: threads },
      (_, i) =>
        new Promise<void>((done, fail) => {
          const worker = new Worker(import.meta.path, { workerData: { ...task, log: `${task.log}.${first + i}` } });
          worker.on("message", tell);
          worker.once("error", fail);
          worker.once("exit", () => done());
        }),
    ),
  );
};

// side effects

if (!isMainThread) answerBlocks(workerData as Task, (answer) => parentPort?.postMessage(answer));
else {
  const [wasm, bytes, list, target] = getArgs("<serve.wasm>", "<book bytes>", "<names>", "<log>");
  const isStrict = process.env.STRICT === "1";
  const threads = Math.max(1, Math.trunc(Number(process.env.THREADS)) || availableParallelism());
  const since = performance.now();
  const say = (text: string): void => console.error(`[${((performance.now() - since) / 1000).toFixed(0)} s] ${text}`);
  const names = readFileSync(list, "utf8").split("\n").slice(0, -1);
  const ends = getEnds(names);
  const size = Bun.file(bytes).size;
  const module = new WebAssembly.Module(readFileSync(wasm));
  const marks = names.map(() => OPEN);
  const errors = new Map<number, string>();
  let logs = 0;

  const first = Math.min(MOST, Math.max(LEAST, getExponent(size / BYTES_OF_TERM)));

  // asks for the defs at these places, in stores of 2^rows terms, and then again for those with no answer, with each
  // number of the store larger by one
  const ask = async (places: readonly number[], rows: number): Promise<void> => {
    const blocks =
      places.length === names.length
        ? Array.from({ length: Math.ceil(places.length / BLOCK) }, (_, i) => ({
            from: i * BLOCK,
            count: Math.min(BLOCK, places.length - i * BLOCK),
          }))
        : places.map((from) => ({ from, count: 1 }));
    // in a part of the memory that is there, with one more place for the copy that all threads share
    const mib = MIB_OF_SESSION + (BYTES_OF_ROW * 2 ** rows) / MIB;
    const room = Math.floor((MEMORY_SHARE * process.availableMemory()) / MIB / mib) - (isStrict ? 0 : 1);
    const count = Math.min(threads, blocks.length, Math.max(1, room));
    const rooms = {
      rows,
      names: Math.max(rows - 4, getExponent(2 * names.length) + rows - first),
      ends: Math.min(MOST, Math.max(rows - 1, getExponent(ROWS_OF_END * ends) + rows - first)),
    };
    say(
      `${places.length} defs to check in stores of 2^${rows} terms and 2^${rooms.ends} ends of names: ${count} threads, ` +
        (isStrict ? "each one reads the book" : "all from one reading of the book (STRICT=1: each one reads it)"),
    );
    const copy = isStrict ? undefined : getCopy(module, bytes, names.length, rooms);
    // the session that read the book and its first snapshot go now, and not when the threads need the room
    Bun.gc(true);
    if (copy?.isRead) say(`the book is read; ${(process.availableMemory() / MIB).toFixed(0)} MiB of memory are free`);
    let isHeld = copy?.isRead !== false;
    if (isHeld) {
      let asked = 0;
      const timer = setInterval(() => say(`${asked}/${places.length} defs asked`), STATUS_MS);
      await runThreads({ wasm, log: target, bytes, defs: names.length, rooms, copy, next: new SharedArrayBuffer(4), blocks }, logs, count, (answer) => {
        isHeld &&= answer.count > 0;
        asked += answer.count;
        for (let i = 0; i < answer.count; i++) {
          const place = answer.from + i;
          const mark = answer.marks[i] ?? OPEN;
          marks[place] = mark;
          if (answer.error === undefined) errors.delete(place);
          else errors.set(place, answer.error);
          if (mark !== FOUND && mark !== OPEN) console.error(`NOT FOUND ${names[place]}: ${REASONS[mark] ?? `the letter ${mark}`}`);
        }
      });
      clearInterval(timer);
      logs += count;
    }
    const open = places.filter((place) => marks[place] === OPEN);
    if (open.length === 0) return;
    say(isHeld ? `${open.length} defs without an answer` : `a store of 2^${rows} terms does not hold the book`);
    if (rows === MOST) return;
    say("again with larger stores");
    await ask(open, rows + 1);
  };

  await ask(
    names.map((_, place) => place),
    first,
  );
  const isAnswered = marks.some((mark) => mark !== OPEN);
  marks.forEach((mark, place) => {
    if (mark === OPEN && isAnswered) console.error(`NOT FOUND ${names[place]}: ${errors.get(place) ?? REASONS[OPEN]}`);
  });
  writeFileSync(target, Array.from({ length: logs }, (_, i) => readFileSync(`${target}.${i}`, "utf8")).join(""));
  say(`the solver finds ${marks.filter((mark) => mark === FOUND).length} of ${names.length} defs, with ${logs} threads in all`);
}
