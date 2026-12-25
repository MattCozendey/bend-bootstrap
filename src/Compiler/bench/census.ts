// census.ts: what the instructions of real programs are for, summed over all of them, so that a
// cause that many programs share comes before one that costs a lot in one. It counts exactly
// (counters.ts), so there is no noise, and a change of 1% shows. It does not say how long an
// instruction takes: bench.ts measures times.
//
//   bun census.ts [--closed] [--rows N] [--no-baseline] [[LABEL=]COMPILER.wasm ...]
//
// The first compiler is src/main.wasm. The first table has the instructions of each program, and
// how many times fewer the module of each other compiler runs, with the geometric mean and the
// worst. The second has the causes (causes.ts), the largest first: its share of the instructions
// of a program, in the mean over all programs, for each compiler, and in how many programs it has
// 1% or more. The shares are all of the instructions of the first compiler, so what a compiler
// saves is missing in its column. A def of a program is not named but goes by what it is, since
// the programs share only the defs of Base and of the runtime. --closed takes the closed programs
// (real.ts), and gives the first table only.

// imports

import { readFileSync, writeFileSync } from "node:fs";
import { basename, join } from "node:path";
import { parseArgs } from "node:util";
import { MAIN, REPO } from "../../Shared/shared.ts";
import { writeNewBooks } from "./books.ts";
import { type Def, getCompilers, getWorker, type Work } from "./causes.ts";
import { getCount, getWork, stop } from "./programs.ts";
import { getClosed, getOpen, type Real } from "./real.ts";

// types

// what a program does by the compiler of each label, or why there is nothing to show
type Row = { readonly name: string; readonly works: readonly (Work | string)[] };

// constants

// from how many instructions on a def is large
const LARGE = 100;
const LEAST = 0.01;
const BASE = new Set(
  Array.from(
    readFileSync(join(REPO, "bend/bend2/base.bend"), "utf8").matchAll(/^def ([\w.]+)\(/gm),
    ([, name]) => name,
  ),
);

const FORMAT = new Intl.NumberFormat("en-US", { maximumFractionDigits: 0 });
const RATIO = new Intl.NumberFormat("en-US", {
  minimumFractionDigits: 2,
  maximumFractionDigits: 2,
});

// functions

const getBook = ({ file }: Real): string => getWork(`${basename(file, ".bend")}.book`);

// a def of Base by its name, and one of the program by what it is
const getKind = ({ name, size, isLoop }: Def): string =>
  name.startsWith("Rt.") || BASE.has(name)
    ? name
    : isLoop
      ? "a loop of the program"
      : size < LARGE
        ? "a small def of the program"
        : "a large def of the program";

const getMean = (numbers: readonly number[]): number =>
  numbers.reduce((sum, n) => sum + n, 0) / numbers.length;

const getShare = (n: number, all: number): string => `${((100 * n) / all).toFixed(1)}%`;

const printTable = (rows: readonly (readonly string[])[]): void => {
  const widths = (rows[0] ?? []).map((_, k) => Math.max(...rows.map((row) => row[k]?.length ?? 0)));
  rows.forEach((row) =>
    console.log(
      row
        .map((text, k) => (k === 0 ? text.padEnd(widths[k] ?? 0) : text.padStart(widths[k] ?? 0)))
        .join("  "),
    ),
  );
};

// side effects

const { values, positionals } = parseArgs({
  allowPositionals: true,
  options: {
    closed: { type: "boolean", default: false },
    rows: { type: "string", default: "30" },
    "no-baseline": { type: "boolean", default: false },
  },
});
const compilers = getCompilers([...(values["no-baseline"] ? [] : [MAIN]), ...positionals]);
if (compilers.length === 0) stop("no compiler");
const programs = values.closed ? getClosed() : getOpen();
programs.forEach(({ file, text }) => {
  if (text !== undefined) writeFileSync(file, text);
});
await writeNewBooks(
  programs.map(({ file }) => file),
  getWork(""),
);

const rows = programs.map((program): Row => {
  const book = readFileSync(getBook(program));
  const all = compilers.map(({ run }) => {
    try {
      return getWorker(run(book), getKind)(program.input);
    } catch (error) {
      return String(error);
    }
  });
  const first = all.find((one) => typeof one !== "string");
  const right = program.expect ?? (typeof first === "string" ? undefined : first?.output);
  return {
    name: program.name,
    works: all.map((one) =>
      typeof one === "string"
        ? `FAIL ${one}`
        : Buffer.compare(one.output, right ?? new Uint8Array(0)) === 0
          ? one.work
          : "FAIL another output",
    ),
  };
});

const fine = rows.flatMap(({ name, works }) => {
  const right = works.filter((work) => typeof work !== "string");
  return right.length === works.length ? [{ name, works: right }] : [];
});
printTable([
  [
    values.closed ? "closed program" : "open program",
    ...compilers.flatMap(({ label }, k) => [
      label,
      "saved words",
      "new words",
      ...(k === 0 ? [] : ["fewer"]),
    ]),
  ],
  ...rows.map(({ name, works }) => [
    name,
    ...works.flatMap((work, k) => {
      if (typeof work === "string") return [work, "", "", ...(k === 0 ? [] : [""])];
      const first = works[0];
      const cells = [FORMAT.format(work.all), FORMAT.format(work.saved), FORMAT.format(work.made)];
      if (k === 0) return cells;
      return [
        ...cells,
        first === undefined || typeof first === "string"
          ? ""
          : `${RATIO.format(first.all / work.all)}x`,
      ];
    }),
  ]),
]);
compilers.slice(1).forEach(({ label }, i) => {
  const ratios = fine.map(({ works }) => (works[0]?.all ?? NaN) / (works[i + 1]?.all ?? NaN));
  const mean = Math.exp(getMean(ratios.map(Math.log)));
  const worst = Math.min(...ratios);
  const name = fine[ratios.indexOf(worst)]?.name;
  console.log(
    `${label} against ${compilers[0]?.label}: ${RATIO.format(mean)}x fewer in the geometric mean, ` +
      `at worst ${RATIO.format(worst)}x (${name})`,
  );
});

if (!values.closed) {
  const causes = new Set(
    fine.flatMap(({ works }) => works.flatMap((work) => Array.from(work.causes.keys()))),
  );
  const shares = Array.from(causes, (cause) => {
    const getAll = (k: number): readonly number[] =>
      fine.map(({ works }) => (works[k]?.causes.get(cause) ?? 0) / (works[0]?.all ?? NaN));
    return {
      cause,
      means: compilers.map((_, k) => getMean(getAll(k))),
      programs: getAll(0).filter((share) => share >= LEAST).length,
    };
  }).toSorted((a, b) => (b.means[0] ?? 0) - (a.means[0] ?? 0));
  console.log();
  printTable([
    ["cause", ...compilers.map(({ label }) => label), `programs of ${fine.length}`],
    ...shares
      .slice(0, getCount(values.rows))
      .map(({ cause, means, programs: n }) => [
        cause,
        ...means.map((mean) => getShare(mean, 1)),
        String(n),
      ]),
  ]);
}
process.exitCode = fine.length === rows.length ? 0 : 1;
