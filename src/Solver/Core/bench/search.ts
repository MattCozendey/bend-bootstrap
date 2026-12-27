// Makes a law of a book a hole and lets the proposer (search.bend) find a body for it, one law at a time. Then the
// solver's program judges the bodies that were found.
//
//   bun search.ts <search.wasm> <solver.wasm> <book> <names> <steps> <shard> <stride> [out]
//
// The book is the bytes that src/Solver/scripts/book.ts writes. names has the laws, one on each line: the proposer gets
// each stride-th one, from the line shard on. steps is what one search may take, with its own checks; tN is the turn N of
// Propose. out gets a line for each law. search.wasm is the module of search.bend, and
// solver.wasm that of src/Solver/Program/main.bend.
//
// To make the module of a file, from the root of the repository (in WSL on Windows; W is a folder outside it):
//
//   bun bend/bend2/main.ts FILE.bend -o W/x.bendtt
//   sh -c 'ulimit -s 1953125; BUN_JSC_maxPerThreadStackUsage=2000000000 exec bun src/Solver/scripts/book.ts "$@"' -- W/x.bendtt W/x.book
//   bun src/Compiler/tests/host.ts bin/seed.wasm W/x.book W/x.wasm
//
// The env: LIMITS="register=value,.." sets limits of search_kit.bend.

// imports

import { readFileSync, writeFileSync } from "node:fs";
import { getSession, getTurn } from "../../../Session/host.ts";
import { getNumbersCommand } from "../../scripts/protocol.ts";
import { ACCEPTED, getDefs, getDefTokens, getJudged, sendBook } from "./book.ts";

// types

// says: F found, U the steps ended, D there is nothing more to try, C the steps ended in the check of a body, B the book
// does not fit, N it is no law, L the body is too large. bad: the proposals that its own check refused, and why the first
// one was: 1 its type, 2 the live check. edit: the time to make the hole
type Row = {
  readonly name: string;
  readonly place: number;
  readonly says: string;
  readonly why: number;
  readonly bad: number;
  readonly depth: number;
  readonly steps: number;
  readonly ms: number;
  readonly edit: number;
  readonly body: Uint8Array;
};

// constants

// a register that no limit has
const UNUSED = 63;

// functions

// the value below which the part p of the values is
const getPart = (values: readonly number[], p: number): string =>
  ([...values].sort((a, b) => a - b)[Math.floor(values.length * p)] ?? 0).toFixed(2);

// side effects

const [wasm, solver, file, list, steps = "30000", shard = "0", stride = "5", out] = process.argv.slice(2);
if (wasm === undefined || solver === undefined || file === undefined || list === undefined) throw Error("bun search.ts <search.wasm> <solver.wasm> <book> <names> <steps> <shard> <stride> [out]");
const book = readFileSync(file);
const defs = getDefs(book);
const tokens = getDefTokens(book);
// a command about the def of the place, with its tokens after the numbers
const getDefCommand = (letter: string, place: number, x: number): Uint8Array => Buffer.concat([getNumbersCommand(letter, [place, x]), tokens[place] ?? new Uint8Array()]);
const session = getSession(new WebAssembly.Module(readFileSync(wasm)));
sendBook(session, book);
const places = new Map(defs.map(({ name }, i) => [name, i]));
const names = readFileSync(list, "utf8").split("\n").filter((name, i) => name !== "" && i % Number(stride) === Number(shard));
const start = performance.now();
[`${UNUSED}=0`, ...(process.env.LIMITS ?? "").split(",").filter((x) => x !== "")].forEach((x) => getTurn(session, getNumbersCommand("P", x.split("=").map(Number))));
console.log(`${names.length} laws, ${(performance.now() - start).toFixed(0)} ms for the kept value of ${defs.length} defs, memory ${(session.memory.buffer.byteLength / 2 ** 20).toFixed(0)} MiB, flat ${(session.flat.buffer.byteLength / 2 ** 20).toFixed(0)} MiB`);
const turn = steps.startsWith("t") ? Number(steps.slice(1)) : undefined;
const rows = names.map((name): Row => {
  const place = places.get(name);
  if (place === undefined) throw Error(`no def ${name}`);
  const before = performance.now();
  getTurn(session, getDefCommand("H", place, 0));
  const hidden = performance.now();
  const reply = Buffer.from(getTurn(session, turn === undefined ? getDefCommand("Q", place, Number(steps)) : getDefCommand("T", place, turn)));
  const ms = performance.now() - hidden;
  getTurn(session, getDefCommand("S", place, 0));
  const row = { name, place, ms, edit: hidden - before };
  if (turn !== undefined) return { ...row, says: reply.length > 0 ? "F" : "U", why: 0, bad: 0, depth: 0, steps: 0, body: reply };
  const says = "UFDCBN"[reply[0] ?? 0] ?? "?";
  const body = reply.subarray(14);
  return { ...row, says: body.length === 0 && (says === "F" || says === "C") ? "L" : says, why: reply[1] ?? 0, bad: reply.readUInt32BE(2), depth: reply.readUInt32BE(6), steps: Number(steps) - reply.readUInt32BE(10), body };
});
const letters = getJudged(new WebAssembly.Module(readFileSync(solver)), book, defs, new Map(rows.filter(({ body }) => body.length > 0).map(({ place, body }) => [place, body])));
const found = rows.filter(({ place }) => letters.get(place) === ACCEPTED);
const rest = rows.filter(({ place }) => letters.get(place) !== ACCEPTED);
const getTimes = (some: readonly Row[]): string => `half ${getPart(some.map(({ ms }) => ms), 0.5)}, 90% ${getPart(some.map(({ ms }) => ms), 0.9)}`;
console.log(`steps ${steps}: ${found.length} of ${rows.length} accepted by the solver (${(100 * found.length / rows.length).toFixed(1)}%), ${letters.size - found.length} given and refused; accepted in ms: ${getTimes(found)}; the rest: ${getTimes(rest)}`);
console.log(`the rest: ${[...new Set(rest.map(({ says }) => says))].sort().map((x) => `${x} ${rest.filter(({ says }) => says === x).length}`).join(", ")}; refused inside ${rows.reduce((sum, { bad }) => sum + bad, 0)}; an edit in ms: half ${getPart(rows.map(({ edit }) => edit), 0.5)}, 90% ${getPart(rows.map(({ edit }) => edit), 0.9)}, most ${getPart(rows.map(({ edit }) => edit), 0.999)}`);
rest.filter(({ place }) => letters.has(place)).slice(0, 5).forEach(({ name, place, says }) => console.log(`the solver says ${letters.get(place)} to the body (${says}) of ${name}`));
if (out !== undefined) writeFileSync(out, rows.map(({ name, place, says, why, bad, depth, steps, ms }) => `${says}${letters.get(place) ?? "-"} ${why} ${bad} ${depth} ${steps} ${ms.toFixed(2)} ${name}\n`).join(""));
