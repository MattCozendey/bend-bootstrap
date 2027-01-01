// edits.ts: how long a small edit takes in a session of the compile server (src/server.bend), from
// the command that brings it until the host has the new module. For each program, a server takes
// the program's book and compiles it. Then the script changes one def after the other, and changes
// each back: the def gives another value in one of its cases. It prints the median, the mean, the
// 95th percentile and the worst of the times of these edits, of how many bytes the server sends for
// each, and of how many sides of defs it makes again. At the end it saves the session, and another
// one goes on from there with one edit more.
//
// The host's module must be the one of a fresh compile: after the first compile, after the last
// change, when all changes are back, and in the restored session. The laws of
// src/Session/Server/spec.bend say so of the server; here it is seen from outside, with this host
// and this engine. What is not is a FAIL, and the script exits with 1.
//
// For each program it also writes .cache/bench/<program>.trace.json, which chrome://tracing and
// ui.perfetto.dev show: a span for each compile, with its time, what the server sent, and what it
// made (the reply to W); and the size of the server's memory.
//
//   bun|node edits.ts [--programs defs_1000,compile,defs_10000] [--edits N] [COMPILER.wasm]
//
// --programs takes the names of programs.ts, and --edits an even number. COMPILER.wasm is
// bin/seed.wasm by default. It compiles the server and the compiler of the fresh compiles
// (src/Compiler/tests/compile.bend): so both of them are those of this tree.

// imports

import { readFileSync, writeFileSync } from "node:fs";
import { basename, join } from "node:path";
import { parseArgs } from "node:util";
import {
  compile,
  getMade,
  getModule,
  getSession,
  getSnapshot,
  getTurn,
  type Made,
  type Pieces,
  type Session,
} from "../../Session/host.ts";
import { getPieces } from "../../Targets/Wasm/host.ts";
import {
  getCount,
  getLoad,
  getMachine,
  getProgram,
  getWork,
  stop,
  writePrograms,
} from "./programs.ts";

// types

type Bytes = Uint8Array<ArrayBuffer>;

// a command to the server and the compile after it: when they start and how long they take, in ms;
// how many bytes the server sends, what it made, and the size of its memory
type Run = {
  readonly what: string;
  readonly start: number;
  readonly ms: number;
  readonly size: number;
  readonly made: readonly Made[];
  readonly memory: number;
};

// the pieces that the host has now, and the runs before
type State = { readonly pieces: Pieces; readonly runs: readonly Run[] };

// constants

const HERE = import.meta.dirname;
const BASELINE = join(HERE, "../../../bin/seed.wasm");
const SERVER = join(HERE, "../../server.bend");

// A book is a list of tokens of two bytes, a tag and an argument (src/Book/impl.bend, Reader). A
// token takes so many items from a stack, by its tag, and puts one there.
const TAKES = [
  0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 2, 4, 1, 1, 2, 3, 1, 2, 3, 2, 3, 3, 3, 1, 1, 1, 3, 0, 3, 0, 3,
];
// the tag of a name's byte, the one that ends a def, and those of the terms whose last part is what
// they give: Lam, Prj, Mat
const BYTE = 6;
const DEF = 13;
const OPEN = [21, 25, 28];
// the tokens of a book that come before its last def, and those after its first one
const [NO_DEFS, WITH_DEF] = [Uint8Array.of(11, 0), Uint8Array.of(12, 0)];
// what makes the pair of True{} and the term x out of x: the quantity Q1 and the label, and then
// the pair
const TRUE = Uint8Array.of(
  1,
  0,
  5,
  0,
  ...[..."eurT"].flatMap((c) => [BYTE, c.charCodeAt(0)]),
  27,
  0,
);
const PAIR = Uint8Array.of(24, 0);

const NONE = new Uint8Array();

// the edits before the ones that count, while the engine still compiles the server's code
const WARMUP = 20;
// the def of an edit is so many defs after the one before it: so they come from all of the book
const STEP = 7919;

const FORMAT = new Intl.NumberFormat("en-US", { maximumSignificantDigits: 4 });
const WIDTHS = [-14, -12, 10, 10, 10, 10];

// functions

const isSame = (a: Bytes, b: Bytes): boolean => Buffer.compare(a, b) === 0;

const getJoined = (...parts: readonly Bytes[]): Bytes => new Uint8Array(Buffer.concat(parts));

// where each def of the book starts and ends. The last def comes first
const getDefs = (book: Bytes): readonly (readonly [number, number])[] =>
  Array.from({ length: book.length / 2 }, (_, k) => 2 * k)
    .filter((at) => book[at] === DEF)
    .map((at, k, ends) => [(ends[k - 1] ?? -2) + 4, at + 2]);

// the name of the def, whose tokens come first: its last byte is the first of them
const getName = (def: Bytes): string => {
  const tokens = Array.from({ length: def.length / 2 - 1 }, (_, k) => 2 * k + 2);
  const end = tokens.findIndex((at) => def[at] !== BYTE);
  const bytes = tokens.slice(0, end).map((at) => def[at + 1] ?? 0);
  return Buffer.from(bytes.toReversed()).toString();
};

// the def, but one of its cases gives the pair of True{} and what it gave. The body of a def ends
// two tokens before the end
const getChanged = (def: Bytes): Bytes => {
  const tags = Array.from({ length: def.length / 2 - 2 }, (_, k) => def[2 * k] ?? 0);
  const end = tags.findLastIndex((tag) => !OPEN.includes(tag)) + 1;
  const { start } = tags
    .slice(0, end)
    .reduceRight(
      ({ start, items }, tag, k) =>
        items === 0 ? { start, items } : { start: k, items: items - 1 + (TAKES[tag] ?? 0) },
      { start: end, items: 1 },
    );
  const term = def.subarray(2 * start, 2 * end);
  return getJoined(def.subarray(0, 2 * start), TRUE, term, PAIR, def.subarray(2 * end));
};

// the program that the compiler makes of a book of .cache/bench
const getBuilt = (compiler: WebAssembly.Module, book: string): WebAssembly.Module =>
  new WebAssembly.Module(getTurn(getSession(compiler), readFileSync(getWork(book))));

const printLine = (...texts: readonly string[]): void =>
  console.log(
    texts
      .map((text, k) => {
        const width = WIDTHS[k] ?? 0;
        return width < 0 ? text.padEnd(-width) : text.padStart(width);
      })
      .join(" "),
  );

const printStats = (program: string, what: string, values: readonly number[]): void => {
  const sorted = values.toSorted((a, b) => a - b);
  const mean = values.reduce((sum, x) => sum + x, 0) / values.length;
  const [median, most, worst] = [0.5, 0.95, 1].map((p) => sorted[Math.ceil(p * sorted.length) - 1]);
  printLine(program, what, ...[median, mean, most, worst].map((x) => FORMAT.format(x ?? NaN)));
};

// side effects

const { values, positionals } = parseArgs({
  allowPositionals: true,
  options: {
    programs: { type: "string", default: "defs_1000,compile,defs_10000" },
    edits: { type: "string", default: "200" },
  },
});
const count = getCount(values.edits);
if (count % 2 === 1) stop("each def is changed and changed back: the number of edits must be even");
const programs = values.programs.split(",").map((name) => ({ name, file: getProgram(name) }));
console.log(getMachine());
writePrograms([SERVER, getProgram("compile"), ...programs.map(({ file }) => file)], false);

const main = new WebAssembly.Module(readFileSync(positionals[0] ?? BASELINE));
const [server, compiler] = [getBuilt(main, "server.book"), getBuilt(main, "compile.book")];
printLine("program", "of", "median", "mean", "p95", "worst");
const fails = programs.flatMap(({ name, file }) => {
  const book = readFileSync(getWork(`${basename(file, ".bend")}.book`));
  const defs = getDefs(book);
  const getRun = (
    session: Session,
    { pieces: before, runs }: State,
    what: string,
    command: string,
    data: Bytes,
  ): State => {
    const start = performance.now();
    getTurn(session, getJoined(Buffer.from(command), data));
    const { pieces, size } = compile(session, before);
    getModule(pieces);
    const ms = performance.now() - start;
    const memory = session.memory.buffer.byteLength;
    return { pieces, runs: [...runs, { what, start, ms, size, made: getMade(session), memory }] };
  };
  const getEdit = (session: Session, state: State, def: Bytes): State =>
    getRun(session, state, getName(def), "U", getJoined(NO_DEFS, def, WITH_DEF));
  // whether the host has the module of the book, but with this def from one place to the other
  const isFresh = (
    { pieces }: State,
    [from, to]: readonly [number, number] = [0, 0],
    def = NONE,
  ): boolean => {
    const now = getJoined(book.subarray(0, from), def, book.subarray(to));
    return isSame(getModule(pieces), getTurn(getSession(compiler), now));
  };

  const session = getSession(server);
  const first = getRun(session, { pieces: getPieces(), runs: [] }, "all defs", "L", book);
  const isFirstFresh = isFresh(first);
  const edits = Array.from({ length: (WARMUP + count) / 2 + 1 }, (_, k) => {
    const place = defs[(k * STEP) % defs.length] ?? stop(`${name} has no defs`);
    const def = book.subarray(...place);
    return { place, def, changed: getChanged(def) };
  });
  const [change, more] = edits.slice(-2) as [(typeof edits)[number], (typeof edits)[number]];
  const there = edits
    .slice(0, -2)
    .flatMap(({ def, changed }) => [changed, def])
    .concat(change.changed)
    .reduce((state, def) => getEdit(session, state, def), first);
  const isThereFresh = isFresh(there, change.place, change.changed);
  const back = getEdit(session, there, change.def);
  const isBackFresh = isFresh(back);
  const saving = performance.now();
  const snapshot = getSnapshot(session);
  const restoring = performance.now();
  const restored = getSession(server, snapshot);
  const end = performance.now();
  const last = getEdit(restored, back, more.changed);
  const isLastFresh = isFresh(last, more.place, more.changed);

  // without the first compile and the edits of the warmup
  const runs = back.runs.slice(1 + WARMUP);
  printStats(
    name,
    "ms",
    runs.map(({ ms }) => ms),
  );
  printStats(
    "",
    "bytes sent",
    runs.map(({ size }) => size),
  );
  printStats(
    "",
    "sides made",
    runs.map(({ made }) => made.length),
  );
  const [saved, loaded] = [restoring - saving, end - restoring].map((ms) => FORMAT.format(ms));
  const [memory, size] = [session.memory.buffer.byteLength, snapshot.length].map((bytes) =>
    FORMAT.format(bytes / 2 ** 20),
  );
  const ms = FORMAT.format(first.runs[0]?.ms ?? NaN);
  printLine("", `${defs.length} defs, the first compile took ${ms} ms, memory ${memory} MiB`);
  printLine("", `saved in ${saved} ms as ${size} MiB, restored in ${loaded} ms`);
  // the times of a trace are in microseconds
  const events = last.runs.flatMap(({ what, start, ms, size, made, memory }) => [
    {
      name: what,
      ph: "X",
      pid: 1,
      tid: 1,
      ts: 1000 * start,
      dur: 1000 * ms,
      args: { "bytes sent": size, made },
    },
    {
      name: "memory",
      ph: "C",
      pid: 1,
      ts: 1000 * (start + ms),
      args: { MiB: memory / 2 ** 20 },
    },
  ]);
  writeFileSync(getWork(`${name}.trace.json`), JSON.stringify({ traceEvents: events }));
  return [
    ["the first compile", isFirstFresh],
    ["the last change", isThereFresh],
    ["all edits", isBackFresh],
    ["a restore", isLastFresh],
  ].flatMap(([when, isRight]) =>
    isRight ? [] : [`${name}: the module after ${when} is another one than a fresh compile gives`],
  );
});
fails.forEach((fail) => console.log(`FAIL ${fail}`));
console.log(`\n${fails.length} failed, ${getLoad()}`);
process.exitCode = fails.length === 0 ? 0 : 1;
