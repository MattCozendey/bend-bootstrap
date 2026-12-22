// bench.ts: the speed of compilers of books (README 2.5), and of the modules that they make. For
// each program, it prints the time of each compiler on the program's book (compile), and of the
// modules that they made of it on random bytes (run): the median of several runs after a warmup,
// with the least and the greatest. The speedup is against the first compiler, src/main.wasm, and
// has a ~ when the two ranges of times overlap. The modules of a program must all give the same
// output, and so must js, a reference: the JS that `bend -o` writes for the program. What does not
// is a FAIL, which leaves its compiler no speedup on that program, and the script exits with 1.
//
//   bun|node bench.ts [--programs rev,inc] [--sizes 1000,10000] [--runs N] [--no-baseline]
//     [--no-js] [[LABEL=]COMPILER.wasm ...]
//
// --programs takes the names of progs/; defs_N, for any N, a generated program of N small defs; and
// compile, our own compiler (src/Compiler/tests/compile.bend), whose module runs on the book of
// rev. The default is all but compile and defs_10000, on which one run of src/main.wasm takes 10 to
// 20 s, and 1 to 2 minutes. Without --runs, there are 5 runs, or less of a slow program, but at
// least 3. A copy, as in copy=src/main.wasm, shows how far the noise of the machine goes. The
// script needs bun, for books.ts, also when node runs it. It leaves the books and the inputs in
// .cache/bench.

// imports

import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { cpus, loadavg } from "node:os";
import { basename, join } from "node:path";
import { isDeepStrictEqual, parseArgs } from "node:util";
import { setFlagsFromString } from "node:v8";
import { runInNewContext } from "node:vm";
import { getDefs } from "./defs.ts";
import { getJsCells } from "./js.ts";
import { type Cell, getCells, IS_BUN, type Rounds, type Runner, warmUp } from "./measure.ts";

// types

// what a module exports to its host (src/Wasm/impl.bend, Host)
type Exports = {
  readonly memory: WebAssembly.Memory;
  readonly alloc: (size: number) => number;
  readonly run: (address: number, size: number) => number;
};

// what each runner took on an input of this many bytes: the program's book, or one of its inputs
type Row = {
  readonly kind: "compile" | "run";
  readonly size: number;
  readonly cells: readonly Cell[];
};

// constants

const HERE = import.meta.dirname;
const WORK = join(HERE, "../../../.cache/bench");
const BASELINE = join(HERE, "../../main.wasm");

// the programs of a default run, with the sizes of their inputs: a run of src/main.wasm's module
// takes about 10 ms on the first, and 100 ms on the second
const SIZES: Record<string, readonly number[]> = {
  rev: [100_000, 1_000_000],
  alias_test: [1_000, 10_000],
  invert_tail: [5_000, 50_000],
  inc: [5_000, 50_000],
  count: [2_000, 20_000],
  deep: [20_000, 200_000],
  partial: [5_000, 50_000],
  sort: [100, 1_000],
  s2_clos10: [20_000, 200_000],
  word: [5, 50],
  tree: [500, 5_000],
  text: [200, 2_000],
  defs_1000: [20],
};

// what alloc gives when the input does not fit, and what each status of run but 0 says
const NO_ROOM = 0xffffffff;
const STATUS: Record<number, string> = { 1: "out of memory", 2: "no result" };

// a collection of garbage, which frees the memory of the instances of earlier runs
const collect: () => void = IS_BUN
  ? () => Bun.gc(true)
  : (setFlagsFromString("--expose-gc"), runInNewContext("gc"));

// the widths of the columns of the table; of a negative one, the text is on the left
const WIDTHS = [-7, -11, 10, -10, 8, -20, 4, 7, 10, 8];
const FORMAT = new Intl.NumberFormat("en-US", {
  minimumSignificantDigits: 3,
  maximumSignificantDigits: 3,
});

// functions

// prints why the script cannot go on, and stops it
const stop = (why: string): never => {
  console.error(why);
  process.exit(1);
};

const getCount = (text: string): number =>
  /^[1-9]\d*$/.test(text) ? Number(text) : stop(`${text} is not a count`);

const getLoad = (): string => `load ${loadavg()[0]?.toFixed(2)}`;

// a run of the module: in an instance of its own, whose making is timed too, so that no work can
// hide there
const getRun = (wasm: Uint8Array<ArrayBuffer>): Runner["run"] => {
  const module = new WebAssembly.Module(wasm);
  return (input) => {
    collect();
    const start = performance.now();
    const { memory, alloc, run } = new WebAssembly.Instance(module, {}).exports as Exports;
    const address = alloc(input.length) >>> 0;
    if (address === NO_ROOM) throw Error(STATUS[1]);
    new Uint8Array(memory.buffer).set(input, address);
    const status = run(address, input.length) >>> 0;
    const ms = performance.now() - start;
    if (status !== 0) throw Error(STATUS[status] ?? `status ${status}`);
    const [from = 0, length] = new Uint32Array(memory.buffer, 0, 2);
    const output = new Uint8Array(memory.buffer, from, length).slice();
    return { output, ms, memory: memory.buffer.byteLength };
  };
};

const isFail = ({ output }: Cell): boolean => typeof output === "string";

const getMedian = (times: readonly number[]): number => {
  const sorted = times.toSorted((a, b) => a - b);
  const half = sorted.length / 2;
  return ((sorted[Math.ceil(half) - 1] ?? NaN) + (sorted[Math.floor(half)] ?? NaN)) / 2;
};

// how many times as fast as the first cell this one is, or NaN when one of them failed: the median
// of the ratios of the rounds, because noise that lasts longer than a round hits both cells. For
// equal modules it was nearer to 1 than the ratio of their medians, or of their least times.
const getSpeedup = (first: Cell, cell: Cell): number =>
  isFail(first) || isFail(cell)
    ? NaN
    : getMedian(
        first.times.slice(0, cell.times.length).map((ms, k) => ms / (cell.times[k] ?? NaN)),
      );

const printLine = (...texts: readonly string[]): void =>
  console.log(
    texts
      .map((text, k) => {
        const width = WIDTHS[k] ?? 0;
        return width < 0 ? text.padEnd(-width) : text.padStart(width);
      })
      .join(" ")
      .trimEnd(),
  );

// prints the geometric mean of the speedups of each runner but the first, on the rows of this kind,
// unless it or the first failed on one of them
const printMeans = (kind: Row["kind"], rows: readonly Row[]): void => {
  const speedups = rows
    .filter((row) => row.kind === kind)
    .flatMap(({ cells: [first, ...others] }) =>
      first === undefined
        ? []
        : others.map((cell) => ({ label: cell.label, log: Math.log(getSpeedup(first, cell)) })),
    );
  Object.entries(Object.groupBy(speedups, ({ label }) => label)).forEach(([label, logs = []]) => {
    const mean = Math.exp(logs.reduce((sum, { log }) => sum + log, 0) / logs.length);
    if (!Number.isNaN(mean))
      printLine(kind, "geo. mean", "", label, "", "", "", "", "", `${FORMAT.format(mean)}x`);
  });
};

// side effects

const { values, positionals } = parseArgs({
  allowPositionals: true,
  options: {
    programs: { type: "string", default: Object.keys(SIZES).join(",") },
    sizes: { type: "string" },
    runs: { type: "string" },
    "no-baseline": { type: "boolean", default: false },
    "no-js": { type: "boolean", default: false },
  },
});
const rounds: Rounds =
  values.runs === undefined
    ? { least: 3, most: 5 }
    : { least: getCount(values.runs), most: getCount(values.runs) };
const at = (file: string) => join(WORK, file);
mkdirSync(WORK, { recursive: true });
console.log(
  `${IS_BUN ? `bun ${process.versions.bun}` : `node ${process.versions.node}`} on ` +
    `${cpus().length} x ${cpus()[0]?.model}, ${getLoad()}`,
);

// this is where a compiler is called: as a program, whose input is the book
const compilers = [...(values["no-baseline"] ? [] : [BASELINE]), ...positionals].map(
  (arg): Runner => {
    const [, label, path = ""] = /^(?:([^=]*)=)?(.*)$/.exec(arg) ?? [];
    const wasm = readFileSync(path);
    const compiler = { label: label ?? basename(path, ".wasm"), run: getRun(wasm) };
    const hash = createHash("sha256").update(wasm).digest("hex").slice(0, 12);
    console.log(`${compiler.label}: ${path}, ${wasm.length} B, sha256 ${hash}`);
    return compiler;
  },
);
if (compilers.length === 0) stop("no compiler");
if (new Set(compilers.map(({ label }) => label)).size < compilers.length)
  stop("2 compilers with one label: give them as LABEL=PATH");

const programs = values.programs.split(",").map((name) => {
  if (name === "compile")
    return { name, file: join(HERE, "../tests/compile.bend"), inputs: [at("rev.book")] };
  const sizes = values.sizes?.split(",").map(getCount) ?? SIZES[name] ?? [100];
  const inputs = sizes.map((size) => {
    const input = at(`random_${size}`);
    // byte i is a hash of i, by the finalizer of MurmurHash3
    const bytes = Uint8Array.from({ length: size }, (_, i) => {
      const a = Math.imul(i ^ (i >>> 16), 0x85ebca6b);
      const b = Math.imul(a ^ (a >>> 13), 0xc2b2ae35);
      return b ^ (b >>> 16);
    });
    writeFileSync(input, bytes);
    return input;
  });
  const defs = /^defs_(.*)$/.exec(name)?.[1];
  const file = defs === undefined ? join(HERE, "progs", `${name}.bend`) : at(`${name}.bend`);
  if (defs !== undefined) writeFileSync(file, getDefs(getCount(defs)));
  return existsSync(file) ? { name, file, inputs } : stop(`no program ${name}`);
});
const { status, stderr } = spawnSync(
  "bun",
  [
    join(HERE, "books.ts"),
    WORK,
    ...new Set([join(HERE, "progs/rev.bend"), ...programs.map(({ file }) => file)]),
  ],
  { env: { ...process.env, JS: values["no-js"] ? "0" : "1" } },
);
if (status !== 0) stop(`books.ts failed:\n${stderr}`);

console.log();
printLine("", "program", "input B", "by", "ms", "[min..max]", "runs", "MiB", "output B", "speedup");
warmUp(compilers, [readFileSync(at("rev.book"))]);
const rows = programs.flatMap(({ name, inputs }) => {
  const book = readFileSync(at(`${name}.book`));
  const modules = getCells(compilers, book, rounds);
  const runners = modules.map(({ label, output }): Runner => {
    try {
      if (typeof output === "string") throw Error("no module");
      return { label, run: getRun(output) };
    } catch (error) {
      return {
        label,
        run: () => {
          throw error;
        },
      };
    }
  });
  const references = values["no-js"] ? [] : getJsCells(at(`${name}.mjs`), rounds, inputs);
  const data = inputs.map((input) => readFileSync(input));
  warmUp(runners, data);
  const ran = data.map((input, k): Row => {
    const cells = [...getCells(runners, input, rounds), ...references.slice(k, k + 1)];
    const right = cells.find((cell) => !isFail(cell));
    return {
      kind: "run",
      size: input.length,
      cells: cells.map((cell) =>
        isFail(cell) || isDeepStrictEqual(cell.output, right?.output)
          ? cell
          : { ...cell, output: `another output than ${right?.label}` },
      ),
    };
  });
  const failed = new Set(
    ran.flatMap(({ cells }) => cells.filter(isFail).map(({ label }) => label)),
  );
  const compiled: Row = {
    kind: "compile",
    size: book.length,
    cells: modules.map((cell) =>
      isFail(cell) || !failed.has(cell.label) ? cell : { ...cell, output: "its module fails" },
    ),
  };
  [compiled, ...ran].forEach(({ kind, size, cells }) =>
    cells.forEach((cell, _, [first = cell]) => {
      const { label, output, times, memory } = cell;
      const head = [kind, name, size.toLocaleString("en-US"), label] as const;
      if (typeof output === "string") return printLine(...head, `FAIL ${output}`);
      const [least, most] = [Math.min(...times), Math.max(...times)];
      const isTied = least <= Math.max(...first.times) && most >= Math.min(...first.times);
      const speedup = getSpeedup(first, cell);
      printLine(
        ...head,
        FORMAT.format(getMedian(times)),
        `[${FORMAT.format(least)}..${FORMAT.format(most)}]`,
        String(times.length),
        memory === 0 ? "" : FORMAT.format(memory / 2 ** 20),
        output.length.toLocaleString("en-US"),
        cell === first || Number.isNaN(speedup)
          ? ""
          : `${isTied ? "~" : ""}${FORMAT.format(speedup)}x`,
      );
    }),
  );
  return [compiled, ...ran];
});
printMeans("compile", rows);
printMeans("run", rows);
const fails = rows.flatMap(({ cells }) => cells.filter(isFail)).length;
console.log(`\n${fails} failed, ${getLoad()}`);
process.exitCode = fails === 0 ? 0 : 1;
