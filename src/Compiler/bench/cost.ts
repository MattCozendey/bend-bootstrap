// cost.ts WORK BASE: no program may cost more than with the compiler of the commit BASE. It compiles each program from its
// source with tools/compile.ts, that of BASE and that of this tree, and counts exactly (counters.ts) what the two modules do:
// their instructions, and the words of 8 bytes that they put in new cells and frames. A program fails when one of these, or
// the bytes of its module, grow by more than TOLERANCE_PERCENT. Each compiler runs in its own tree, since a module also has
// the defs of src/Front/Host in it.
//
// A line that a pull request adds to trades.txt allows more to a program, for a cost that is taken on purpose.
//
// The programs are the open ones of real.ts, but for those with floats, which are not sources: floats.bend has these.
// NEW=commit takes the compiler of that commit, not of this tree.
//
//   [NEW=commit] bun src/Compiler/bench/cost.ts WORK BASE

// imports

import { cpSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { join, resolve } from "node:path";
import { getArgs, REPO } from "../../Shared/shared.ts";
import { getWorker } from "./causes.ts";
import { getRandom, getWork, stop } from "./programs.ts";
import { getOpen, type Real } from "./real.ts";

// types

type Cost = {
  // instructions, words and bytes
  readonly numbers: readonly number[];
  readonly causes: ReadonlyMap<string, number>;
};

// constants

const TOLERANCE_PERCENT = 2;
// how much more is never too much, so that a small number may grow by a little
const SLACK = 64;
const MEASURES = ["instructions", "words", "bytes"];
const TRADES = "src/Compiler/bench/trades.txt";
const TRADE = /^(\S+) (\d+) \S/;
const COMPILER = ["tools/compile.ts", "bin/front.wasm"];
// what the compiler reads
const FILES = [...COMPILER, "src", ":(exclude)src/Targets/Wasm/Model/tests", ":(exclude,glob)src/**/proofs/**", ":(exclude,glob)src/**/*.lean"];
const BASE_FILE = "bend/bend2/base.bend";
// how many programs at a time, each by both compilers
const JOBS = Math.min(3, Math.ceil(availableParallelism() / 2));
const PROGRAMS: readonly Real[] = [
  ...getOpen().filter(({ text }) => !text?.includes("src/Front/Host/float.bend")),
  { name: "floats", file: join(import.meta.dir, "progs/floats.bend"), input: getRandom(200) },
];
const NUMBER = new Intl.NumberFormat("en-US");
const WIDTHS = [14, 32, 9, 24, 9, 22, 9];

// functions

const git = (...args: readonly string[]) => Bun.spawnSync(["git", "-C", REPO, ...args]);

// writes the compiler of a commit to this folder, with the Base of this tree, and gives the folder
const writeTree = (commit: string, folder: string): string => {
  const archive = git("archive", commit, "--", ...FILES);
  if (!archive.success) stop(`${archive.stderr}`);
  rmSync(folder, { recursive: true, force: true });
  mkdirSync(folder, { recursive: true });
  const { success, stderr } = Bun.spawnSync(["tar", "-xf", "-"], { cwd: folder, stdin: archive.stdout });
  if (!success) stop(`${stderr}`);
  cpSync(join(REPO, BASE_FILE), join(folder, BASE_FILE));
  return folder;
};

// what the module of a program takes that the compiler in this folder makes, or why there is none
const getCost = async (tree: string, { name, file, input }: Real, out: string): Promise<Cost | string> => {
  const wasm = join(out, `${name}.wasm`);
  const { exited, stderr } = Bun.spawn([process.execPath, join(tree, "tools/compile.ts"), file, wasm], { stderr: "pipe" });
  const [why, code] = await Promise.all([stderr.text(), exited]);
  if (code !== 0) return why.trim();
  const bytes = new Uint8Array(readFileSync(wasm));
  const { all, saved, made, causes } = getWorker(bytes, (def) => def.name)(input).work;
  return { numbers: [all, saved + made, bytes.length], causes };
};

const isText = (cost: Cost | string): cost is string => typeof cost === "string";

const getPercent = (old: number, now: number): string => (old === now ? "" : `${now < old ? "" : "+"}${(100 * (now / old - 1)).toFixed(1)}%`);

const printLine = (...texts: readonly string[]): void =>
  console.log(texts.map((text, k) => (k === 0 ? text.padEnd(WIDTHS[k] ?? 0) : text.padStart(WIDTHS[k] ?? 0))).join(" ").trimEnd());

const getLines = (text: string): readonly string[] => text.split(/\r?\n/);

// side effects

const [workArg, base] = getArgs("WORK", "BASE");
const work = resolve(workArg);
if (!git("cat-file", "-e", `${base}^{commit}`).success) stop(`no commit ${base}`);
if (COMPILER.some((file) => !git("cat-file", "-e", `${base}:${file}`).success)) {
  console.log(`${base} has no ${COMPILER.join(" and ")}, so there is nothing to compare with`);
  process.exit(0);
}
const oldTrades = getLines(git("show", `${base}:${TRADES}`).stdout.toString());
const trades = new Map(
  getLines(readFileSync(join(REPO, TRADES), "utf8"))
    .filter((line) => !oldTrades.includes(line))
    .flatMap((line) => [TRADE.exec(line)].flatMap((trade) => (trade ? [[trade[1], Number(trade[2])] as const] : []))),
);
const { NEW } = process.env;
const trees = [writeTree(base, join(work, "base")), NEW ? writeTree(NEW, join(work, "new")) : REPO];
const outs = ["base.out", "new.out"].map((name) => join(work, name));
[...outs, getWork("")].forEach((folder) => mkdirSync(folder, { recursive: true }));
PROGRAMS.forEach(({ file, text }) => text !== undefined && writeFileSync(file, text));

const queue = PROGRAMS.values();
const rows = await Promise.all(
  Array.from({ length: JOBS }, () =>
    Array.fromAsync(queue, async (program) => {
      const costs = await Promise.all(trees.map((tree, k) => getCost(tree, program, outs[k] ?? "")));
      return { name: program.name, costs: costs as [Cost | string, Cost | string] };
    }),
  ),
);

printLine("program", ...MEASURES.flatMap((measure) => [measure, ""]));
const failures = rows
  .flat()
  .toSorted((a, b) => a.name.localeCompare(b.name))
  .flatMap(({ name, costs: [old, now] }) => {
    if (isText(now)) return [`${name}: ${now}`];
    if (isText(old)) {
      console.log(`${name}: only the new compiler takes it. The other says: ${old}`);
      return [];
    }
    const pairs = now.numbers.map((n, k) => [old.numbers[k] ?? 0, n] as const);
    printLine(name, ...pairs.flatMap(([a, b]) => [a === b ? NUMBER.format(a) : `${NUMBER.format(a)} > ${NUMBER.format(b)}`, getPercent(a, b)]));
    const allowed = Math.max(TOLERANCE_PERCENT, trades.get(name) ?? 0);
    const worse = MEASURES.filter((_, k) => {
      const [a, b] = pairs[k] ?? [0, 0];
      return b > a * (1 + allowed / 100) + SLACK;
    });
    if (worse.length === 0) return [];
    const [most] = [...now.causes].map(([cause, n]) => [cause, n - (old.causes.get(cause) ?? 0)] as const).toSorted(([, a], [, b]) => b - a);
    return [`${name}: more than ${allowed}% more ${worse.join(" and ")}. ${most?.[0]} has the most new instructions: ${NUMBER.format(most?.[1] ?? 0)}`];
  });
failures.forEach((failure) => console.log(`FAILED ${failure}`));
if (failures.length > 0) console.log(`A cost that is taken on purpose is a new line in ${TRADES}`);
process.exit(failures.length === 0 ? 0 : 1);
