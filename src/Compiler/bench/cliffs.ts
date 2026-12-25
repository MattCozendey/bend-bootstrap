// cliffs.ts: where a small change of a program makes it much slower. Each axis of axes.ts is a row
// of programs that differ in the size of one thing. The script counts the instructions of a round
// of each, and shows where a size costs much more than the one before it. The counts are the same
// on each run and on each machine, but they say nothing of what the engine makes of an
// instruction.
//
//   bun cliffs.ts [--axes arguments,fields] [--no-baseline] [[LABEL=]COMPILER.wasm ...]
//
// The first compiler is src/main.wasm. For each axis and compiler, it prints the instructions of a
// round at each size. A cliff is a step that is dearer than the median step of its axis by more
// than CLIFF of what the size before it costs. Its line has the cause (causes.ts) that grew most.
// The script leaves the books in .cache/bench.

// imports

import { readFileSync, writeFileSync } from "node:fs";
import { parseArgs } from "node:util";
import { MAIN } from "../../Shared/shared.ts";
import { type Axis, getAxes, getAxisText, ROUNDS } from "./axes.ts";
import { writeNewBooks } from "./books.ts";
import { type Def, getCompilers, getWorker, type Work } from "./causes.ts";
import { getWork, stop } from "./programs.ts";

// types

type Bytes = Uint8Array<ArrayBuffer>;

// the output of a loop, and what a round of it does, or why there is none
type Round = { readonly output: Bytes; readonly work: Work } | string;

// constants

const CLIFF = 0.25;
// the loop runs with these many times ROUNDS rounds; what both runs have, such as the start, is
// not in the difference
const [LESS, MORE] = [1, 3] as const;

const FORMAT = new Intl.NumberFormat("en-US", { maximumFractionDigits: 0 });

// functions

const getFile = ({ name }: Axis): string => `axis_${name.replaceAll(" ", "_")}`;

const getMedian = (numbers: readonly number[]): number =>
  numbers.toSorted((a, b) => a - b)[Math.floor(numbers.length / 2)] ?? 0;

// the defs of the loops have a name for each size
const getShort = ({ name }: Def): string => name.replace(/^(.*\W)?L\d+/, "L");

const getRound = (run: ReturnType<typeof getWorker>, loop: number): Round => {
  try {
    const { work: less } = run(Uint8Array.of(loop, LESS));
    const { work: more, output } = run(Uint8Array.of(loop, MORE));
    const getOne = (a: number, b: number): number => (b - a) / ((MORE - LESS) * ROUNDS);
    return {
      output,
      work: {
        all: getOne(less.all, more.all),
        saved: getOne(less.saved, more.saved),
        made: getOne(less.made, more.made),
        causes: new Map(
          Array.from(more.causes, ([cause, n]) => [cause, getOne(less.causes.get(cause) ?? 0, n)]),
        ),
      },
    };
  } catch (error) {
    return String(error);
  }
};

// the lines for the cliffs of an axis
const getCliffs = (sizes: readonly number[], rounds: readonly Round[]): readonly string[] => {
  const steps = rounds.slice(1).flatMap((now, k) => {
    const before = rounds[k];
    return before === undefined || typeof before === "string" || typeof now === "string"
      ? []
      : [{ k, before: before.work, now: now.work, step: now.work.all - before.work.all }];
  });
  const usual = getMedian(steps.map(({ step }) => step));
  const cliffs = steps.filter(({ before, step }) => step - usual > CLIFF * before.all);
  // the steps of a cliff that goes on for some sizes are one
  return cliffs
    .filter(({ k }) => !cliffs.some((other) => other.k === k - 1))
    .map(({ k, before }) => {
      const { k: end, now } = cliffs.find(
        (last) => last.k >= k && !cliffs.some((other) => other.k === last.k + 1),
      ) as (typeof cliffs)[number];
      const [cause, more] = Array.from(
        now.causes,
        ([name, n]) => [name, n - (before.causes.get(name) ?? 0)] as const,
      ).reduce((most, one) => (one[1] > most[1] ? one : most));
      return (
        `    cliff ${sizes[k]} -> ${sizes[end + 1]}: ${FORMAT.format(before.all)} -> ` +
        `${FORMAT.format(now.all)}, most of it ${FORMAT.format(more)} more in "${cause}"`
      );
    });
};

// side effects

const { values, positionals } = parseArgs({
  allowPositionals: true,
  options: {
    axes: {
      type: "string",
      default: getAxes()
        .map(({ name }) => name)
        .join(","),
    },
    "no-baseline": { type: "boolean", default: false },
  },
});
const axes = values.axes
  .split(",")
  .map((name) => getAxes().find((axis) => axis.name === name) ?? stop(`no axis ${name}`));
const compilers = getCompilers([...(values["no-baseline"] ? [] : [MAIN]), ...positionals]);
axes.forEach((axis) =>
  writeFileSync(
    getWork(`${getFile(axis)}.bend`),
    getAxisText(axis, "../../src/Compiler/bench/shared.bend"),
  ),
);
await writeNewBooks(
  axes.map((axis) => getWork(`${getFile(axis)}.bend`)),
  getWork(""),
);
const width = Math.max(...compilers.map(({ label }) => label.length));
const fails = axes.flatMap((axis) => {
  const { name, what, sizes } = axis;
  console.log(`\n${name} (${sizes.join(" ")}): ${what}`);
  const book = readFileSync(getWork(`${getFile(axis)}.book`));
  const all = compilers.map(({ label, run }) => {
    const module = getWorker(run(book), getShort);
    const rounds = sizes.map((_, loop) => getRound(module, loop));
    const costs = rounds.map((one) =>
      typeof one === "string" ? "FAIL" : FORMAT.format(one.work.all),
    );
    console.log(`  ${label.padEnd(width)}  ${costs.join(" ")}`);
    getCliffs(sizes, rounds).forEach((line) => console.log(line));
    return rounds;
  });
  return sizes.flatMap((size, k) => {
    // the bytes of an output as a text, or why there is none
    const outputs = all.map(({ [k]: one }) => (typeof one === "string" ? one : `[${one?.output}]`));
    const isFine = outputs.every((one) => one.startsWith("[") && one === outputs[0]);
    return isFine ? [] : [`${name} ${size}: ${outputs.join(", ")}`];
  });
});
console.log(`\n${fails.length} failed`);
fails.forEach((line) => console.log(line));
process.exitCode = fails.length === 0 ? 0 : 1;
