// Hides the proof of a law of a book and lets the search (search.bend) find it again, one law at a time.
//
//   bun search.ts <search.wasm> <book> <names> <fuel> <shard> <stride> [out]
//
// The book is the bytes that src/Solver/scripts/book.ts writes. names has the laws, one on each line: the search
// gets each stride-th one, from the line shard on. fuel is how many steps one search may take. out gets a line for
// each law. src/Solver/Store/bench/trial.ts says how to make the module, here from search.bend.

// imports

import { readFileSync, writeFileSync } from "node:fs";
import { getSession, getTurn } from "../../../Session/host.ts";

// types

// says: F found, U the fuel ended, D there is nothing more to try. bad: the proposals that the core refused, and
// why the first one was: 1 its type, 2 the live check
type Row = { readonly name: string; readonly says: string; readonly why: number; readonly bad: number; readonly depth: number; readonly steps: number; readonly ms: number };

// constants

const PIECE = 1 << 21;
const NIL = 5;
const BYTE = 6;
const DEF = 13;
const POPS = [0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 5, 1, 1, 2, 3, 1, 2, 3, 2, 3, 3, 3, 1, 1, 1, 3, 0, 3, 0, 3];

// functions

const getCommand = (letter: string, numbers: readonly number[]): Uint8Array<ArrayBuffer> => {
  const command = new Uint8Array(1 + 4 * numbers.length);
  command[0] = letter.charCodeAt(0);
  numbers.forEach((n, i) => new DataView(command.buffer).setUint32(1 + 4 * i, n));
  return command;
};

// the names of the defs in the order of the book, as in run.ts
const getNames = (book: Uint8Array): readonly string[] => {
  const stack: (readonly number[] | undefined)[] = [];
  const defs: string[] = [];
  for (let i = 0; i < book.length; i += 2) {
    const tag = book[i] ?? 0;
    const size = stack.length - (POPS[tag] ?? 0);
    if (tag === DEF) defs.push(String.fromCharCode(...(stack[size + 1] ?? [])));
    if (tag !== NIL) {
      stack.length = size;
      stack.push(undefined);
      continue;
    }
    const bytes: number[] = [];
    while (book[i + 2] === BYTE) bytes.push(book[(i += 2) + 1] ?? 0);
    stack.push(bytes.reverse());
  }
  return defs.reverse();
};

// the value below which the part p of the values is
const getPart = (values: readonly number[], p: number): string =>
  ([...values].sort((a, b) => a - b)[Math.floor(values.length * p)] ?? 0).toFixed(2);

// side effects

const [wasm, file, list, fuel = "30000", shard = "0", stride = "5", out] = process.argv.slice(2);
if (wasm === undefined || file === undefined || list === undefined) throw Error("bun search.ts <search.wasm> <book> <names> <fuel> <shard> <stride> [out]");
const book = readFileSync(file);
const session = getSession(new WebAssembly.Module(readFileSync(wasm)));
getTurn(session, getCommand("I", [22, 21, 18, 21]));
Array.from({ length: Math.ceil(book.length / PIECE) }, (_, i) => getTurn(session, Buffer.concat([Buffer.from("B"), book.subarray(i * PIECE, (i + 1) * PIECE)])));
const places = new Map(getNames(book).map((name, i) => [name, i]));
const names = readFileSync(list, "utf8").split("\n").filter((name, i) => name !== "" && i % Number(stride) === Number(shard));
const start = performance.now();
getTurn(session, getCommand("S", [0, 1]));
// LIMITS="register=value,.." sets limits of search_kit.bend
(process.env.LIMITS ?? "").split(",").filter((x) => x !== "").forEach((x) => getTurn(session, getCommand("P", x.split("=").map(Number))));
console.log(`${names.length} laws, ${(performance.now() - start).toFixed(0)} ms for the index`);
const rows = names.map((name): Row => {
  const place = places.get(name);
  if (place === undefined) throw Error(`no def ${name}`);
  const before = performance.now();
  const reply = Buffer.from(getTurn(session, getCommand("S", [place, Number(fuel)])));
  const ms = performance.now() - before;
  return { name, says: "UFD"[reply[0] ?? 0] ?? "?", why: reply[1] ?? 0, bad: reply.readUInt32BE(2), depth: reply.readUInt32BE(6), steps: Number(fuel) - reply.readUInt32BE(10), ms };
});
const found = rows.filter((row) => row.says === "F");
const rest = rows.filter((row) => row.says !== "F");
console.log(`fuel ${fuel}: ${found.length} of ${rows.length} found, ${rest.filter((row) => row.says === "D").length} at an end; found in ms: half ${getPart(found.map((row) => row.ms), 0.5)}, 90% ${getPart(found.map((row) => row.ms), 0.9)}; not found: half ${getPart(rest.map((row) => row.ms), 0.5)}, 90% ${getPart(rest.map((row) => row.ms), 0.9)}`);
console.log(`refused proposals ${rows.reduce((sum, row) => sum + row.bad, 0)} in ${rows.filter((row) => row.bad > 0).length} searches (type ${rows.filter((row) => row.why === 1).length}, live ${rows.filter((row) => row.why === 2).length}), of these ${rest.filter((row) => row.bad > 0).length} not found`);
if (out !== undefined) writeFileSync(out, rows.map((row) => `${row.says} ${row.why} ${row.bad} ${row.depth} ${row.steps} ${row.ms.toFixed(2)} ${row.name}\n`).join(""));
