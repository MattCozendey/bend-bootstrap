// census.ts DIR [OLD]: where bend2's time goes when it checks src/main.bend, summed over all proofs.
// It writes three tables to DIR, the most expensive first, each line with the time in ms, how many
// defs were opened, in how many proofs, and a name:
//
//   defs.tsv    by the def that bend2 opened (unfolded), and the proofs where it costs most
//   owners.tsv  by the def of ours that was opened last, so that the time in a def of Base goes to
//               who needed it; whether it is of the program or of a proof; what cost the time, and
//               the proofs where it costs most
//   proofs.tsv  by the proof, and what costs most in it
//
// It shows the first lines of each, and how they were in OLD, the DIR of an earlier census. The
// number of openings is the same on each run; the times are good only on a quiet machine. "Last" is a
// heuristic: bend2 may go on with an outer def after it is done with an inner one. A def that does
// not check stops the census. It is no verdict (src/Shared/progress.ts).
//
//   bun src/Shared/census.ts DIR [OLD]

// imports

import { readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { getBend, REPO } from "./shared.ts";

// types

type Row = {
  readonly ms: number;
  readonly opens: number;
  readonly proofs: number;
  readonly name: string;
  readonly rest: readonly string[];
};

// constants

const TABLES = ["defs", "owners", "proofs"];
const SHOWN = 12;
const WIDTH = 160;

// functions

const getRows = (dir: string, table: string): readonly Row[] =>
  readFileSync(join(dir, `${table}.tsv`), "utf8")
    .split("\n")
    .map((line) => {
      const [ms, opens, proofs, name = "", ...rest] = line.split("\t");
      return { ms: Number(ms), opens: Number(opens), proofs: Number(proofs), name, rest };
    });

const getSum = (rows: readonly Row[]): string =>
  `${(rows.reduce((sum, { ms }) => sum + ms, 0) / 1000).toFixed(1)} s, ` +
  `${(rows.reduce((sum, { opens }) => sum + opens, 0) / 1e6).toFixed(1)} million openings`;

const showTable = (table: string, rows: readonly Row[], old: readonly Row[]): void => {
  const before = new Map(old.map((row) => [row.name, row]));
  console.log(`\n${table}`);
  rows.slice(0, SHOWN).forEach(({ ms, opens, proofs, name, rest }) => {
    const was = before.get(name);
    const then = was === undefined ? "" : ` (was ${was.ms.toFixed(0)} ms, ${was.opens})`;
    const line = `${ms.toFixed(0)} ms, ${opens} opened${proofs === 0 ? "" : `, ${proofs} proofs`}  ${name}${then}  ${rest.join(" <- ")}`;
    console.log(line.slice(0, WIDTH));
  });
};

// side effects

const [dirArg, oldArg] = process.argv.slice(2);
if (dirArg === undefined) {
  console.error("usage: bun src/Shared/census.ts DIR [OLD]");
  process.exit(1);
}
const dir = resolve(dirArg);
const { cmd, ...options } = getBend(
  join(REPO, "src/main.bend"),
  join(dir, "main.bendtt"),
  join(REPO, "src/Shared/progress.ts"),
);
// CENSUS reaches progress.ts inside WSL only through WSLENV, which turns the path into WSL's
const env = { ...options.env, CENSUS: dir, WSLENV: "CENSUS/p" };
const { success, exitCode } = Bun.spawnSync(cmd, { ...options, env, stderr: "inherit" });
if (!success) process.exit(exitCode || 1);
const old = oldArg === undefined ? undefined : resolve(oldArg);
const proofs = getRows(dir, "proofs");
const program = getRows(dir, "owners").filter(({ rest }) => rest[0] === "program");
console.log(`${proofs.length} defs checked in ${getSum(proofs)}`);
console.log(`of it for defs of the program: ${getSum(program)}`);
if (old !== undefined) console.log(`was ${getSum(getRows(old, "proofs"))}`);
TABLES.forEach((table) =>
  showTable(table, getRows(dir, table), old === undefined ? [] : getRows(old, table)),
);
