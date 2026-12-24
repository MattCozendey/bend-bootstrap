// Asks of each def of a book that it is proven, with several sessions at once, each on its own
// core: each session keeps the whole book and asks one part of the defs (the command A of
// src/supersolver.bend). Prints the time from the start to the last answer.
//
//   bun src/Solver/scripts/shards.ts MODULE BOOK DEFS SESSIONS

// Imports
import { join } from "node:path";

// Constants
const [MODULE_PATH = "", BOOK_PATH = "", DEFS = "0", SESSIONS = "1"] = process.argv.slice(2);
const DRIVE = join(import.meta.dir, "drive.ts");

// Functions
// the first index and the number of defs of the part k of n parts of count defs
const getPart = (count: number, n: number, k: number): readonly [number, number] => {
  const size = Math.ceil(count / n);
  return [k * size, Math.max(0, Math.min(size, count - k * size))];
};

// the reply of the last step of a run of drive.ts: the text after the second tab of its last line
const getReply = (output: string): string => output.trim().split("\n").at(-1)?.split("\t")[2] ?? "";

const getAnswers = async (from: number, count: number): Promise<string> => {
  const run = Bun.spawn(["bun", DRIVE, MODULE_PATH, `B:${BOOK_PATH}`, `A:${from}:${count}`], { stdout: "pipe" });
  return getReply(await new Response(run.stdout).text());
};

// Side effects
const start = performance.now();
const parts = Array.from({ length: Number(SESSIONS) }, (_, k) => getPart(Number(DEFS), Number(SESSIONS), k));
const replies = await Promise.all(parts.map(([from, count]) => getAnswers(from, count)));
const ms = (performance.now() - start).toFixed(0);
console.log(`${SESSIONS} sessions, ${DEFS} defs: ${ms} ms\t${replies.join(" | ")}`);
