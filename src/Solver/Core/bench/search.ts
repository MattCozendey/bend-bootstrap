// Hides the proof of a law of a book and lets the search (search.bend) find it again, one law at a time. Then the
// core judges the bodies that were found.
//
//   bun search.ts <search.wasm> <core.wasm> <book> <names> <fuel> <shard> <stride> [out]
//
// The book is the bytes that src/Solver/scripts/book.ts writes. names has the laws, one on each line: the search
// gets each stride-th one, from the line shard on. fuel is how many steps one search may take, with those of its own
// checks. out gets a line for each law. src/Solver/Store/bench/trial.ts says how to make a module: search.wasm is of
// search.bend and core.wasm of core.bend.
//
// The env: LIMITS="register=value,.." sets limits of search_kit.bend.

// imports

import { readFileSync, writeFileSync } from "node:fs";
import { getSession, getTurn } from "../../../Session/host.ts";
import { getCommand, getDefs, getJudged, sendBook } from "./book.ts";

// types

// says: F found, U the fuel ended, D there is nothing more to try, C the fuel ended in the check of a body. bad: the
// proposals that the core refused, and why the first one was: 1 its type, 2 the live check
type Row = {
  readonly name: string;
  readonly place: number;
  readonly says: string;
  readonly why: number;
  readonly bad: number;
  readonly depth: number;
  readonly steps: number;
  readonly ms: number;
  readonly body: Uint8Array;
};

// constants

// the letter of the core for a def that it accepts
const ACCEPTED = "1";

// functions

// the value below which the part p of the values is
const getPart = (values: readonly number[], p: number): string =>
  ([...values].sort((a, b) => a - b)[Math.floor(values.length * p)] ?? 0).toFixed(2);

// side effects

const [wasm, core, file, list, fuel = "30000", shard = "0", stride = "5", out] = process.argv.slice(2);
if (wasm === undefined || core === undefined || file === undefined || list === undefined) throw Error("bun search.ts <search.wasm> <core.wasm> <book> <names> <fuel> <shard> <stride> [out]");
const book = readFileSync(file);
const defs = getDefs(book);
const session = getSession(new WebAssembly.Module(readFileSync(wasm)));
getTurn(session, getCommand("I", [22, 21, 18, 21]));
sendBook(session, book);
const places = new Map(defs.map(({ name }, i) => [name, i]));
const names = readFileSync(list, "utf8").split("\n").filter((name, i) => name !== "" && i % Number(stride) === Number(shard));
const start = performance.now();
getTurn(session, getCommand("S", [0, 1]));
(process.env.LIMITS ?? "").split(",").filter((x) => x !== "").forEach((x) => getTurn(session, getCommand("P", x.split("=").map(Number))));
console.log(`${names.length} laws, ${(performance.now() - start).toFixed(0)} ms for the index`);
const rows = names.map((name): Row => {
  const place = places.get(name);
  if (place === undefined) throw Error(`no def ${name}`);
  const before = performance.now();
  const reply = Buffer.from(getTurn(session, getCommand("S", [place, Number(fuel)])));
  const ms = performance.now() - before;
  return { name, place, says: "UFDC"[reply[0] ?? 0] ?? "?", why: reply[1] ?? 0, bad: reply.readUInt32BE(2), depth: reply.readUInt32BE(6), steps: Number(fuel) - reply.readUInt32BE(10), ms, body: reply.subarray(14) };
});
const letters = getJudged(new WebAssembly.Module(readFileSync(core)), book, defs, new Map(rows.filter(({ says }) => says === "F" || says === "C").map(({ place, body }) => [place, body])));
const found = rows.filter(({ place }) => letters.get(place) === ACCEPTED);
const rest = rows.filter(({ place }) => letters.get(place) !== ACCEPTED);
const getTimes = (some: readonly Row[]): string => `half ${getPart(some.map(({ ms }) => ms), 0.5)}, 90% ${getPart(some.map(({ ms }) => ms), 0.9)}`;
console.log(`fuel ${fuel}: ${found.length} of ${rows.length} accepted by the core (${(100 * found.length / rows.length).toFixed(1)}%), ${letters.size - found.length} given and refused; accepted in ms: ${getTimes(found)}; the rest: ${getTimes(rest)}`);
console.log(`the rest: ${rest.filter(({ says }) => says === "U").length} the fuel ended, ${rest.filter(({ says }) => says === "D").length} nothing more to try; refused inside ${rows.reduce((sum, { bad }) => sum + bad, 0)}`);
rest.filter(({ place }) => letters.has(place)).slice(0, 5).forEach(({ name, place, says }) => console.log(`the core says ${letters.get(place)} to the body (${says}) of ${name}`));
if (out !== undefined) writeFileSync(out, rows.map(({ name, place, says, why, bad, depth, steps, ms }) => `${says}${letters.get(place) ?? "-"} ${why} ${bad} ${depth} ${steps} ${ms.toFixed(2)} ${name}\n`).join(""));
