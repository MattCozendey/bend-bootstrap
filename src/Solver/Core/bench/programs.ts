// Hides programs of a book with the proofs of their laws, and lets the proposer (search.bend) find both from the types.
// The core judges each program with its proofs in one book.
//
//   bun programs.ts <search.wasm> <core.wasm> <book> <groups> <steps> <proof> <shard> <stride> [out]
//
// The modules and the book are as in search.ts. A line of groups has the name of a program and of its laws, in the
// order of the book: each stride-th line is tried, from the line shard on. steps is what one search for a program may
// take, and proof what one law may. out gets a line for each program.

// imports

import { readFileSync, writeFileSync } from "node:fs";
import { getSession, getTurn } from "../../../Session/host.ts";
import { getCommand, getDefs, getJudged, sendBook } from "./book.ts";

// types

// same: the body is that of the book. shown: the laws of the last program that have a proof. seen: the programs whose
// cases hold. moves, bad: of the last search
type Row = { readonly names: readonly string[]; readonly says: string; readonly same: boolean; readonly shown: number; readonly seen: number; readonly size: number; readonly moves: number; readonly bad: number; readonly ms: number; readonly bodies: readonly Buffer[]; readonly letters: string };

// constants

const ACCEPTED = "1";
const HEAD = 26;
const UNUSED = 63;

// functions

// the bodies of a reply, each after its number of bytes
const getBodies = (reply: Buffer): readonly Buffer[] => {
  const bodies: Buffer[] = [];
  for (let i = HEAD; i < reply.length; i += 4 + reply.readUInt32BE(i)) bodies.push(reply.subarray(i + 4, i + 4 + reply.readUInt32BE(i)));
  return bodies;
};

// side effects

const [wasm, core, file, list, steps = "30000", proof = "30000", shard = "0", stride = "1", out] = process.argv.slice(2);
if (wasm === undefined || core === undefined || file === undefined || list === undefined) throw Error("bun programs.ts <search.wasm> <core.wasm> <book> <groups> <steps> <proof> <shard> <stride> [out]");
const book = readFileSync(file);
const defs = getDefs(book);
const session = getSession(new WebAssembly.Module(readFileSync(wasm)));
const judge = new WebAssembly.Module(readFileSync(core));
sendBook(session, book);
const places = new Map(defs.map(({ name }, i) => [name, i]));
getTurn(session, getCommand("P", [UNUSED, 0]));
const rows = readFileSync(list, "utf8").split("\n").filter((line, i) => line !== "" && i % Number(stride) === Number(shard)).map((line): Row => {
  const names = line.split(" ");
  const group = names.map((name) => places.get(name) ?? -1);
  if (group.includes(-1)) throw Error(`no def ${names[group.indexOf(-1)]}`);
  group.forEach((place) => getTurn(session, getCommand("H", [place, 0])));
  const start = performance.now();
  const reply = Buffer.from(getTurn(session, getCommand("G", [group[0] ?? 0, Number(steps), Number(proof), ...group.slice(1)])));
  const ms = performance.now() - start;
  group.forEach((place) => getTurn(session, getCommand("S", [place, 0])));
  const bodies = [...getBodies(reply)].reverse();
  const letters = bodies.length === group.length ? getJudged(judge, book, defs, new Map(group.map((place, i) => [place, bodies[i] ?? Buffer.alloc(0)]))) : new Map<number, string>();
  const own = defs[group[0] ?? 0];
  return {
    names, bodies, ms, says: "UFDCBN"[reply[0] ?? 0] ?? "?", bad: reply.readUInt32BE(2), size: reply.readUInt32BE(6), moves: reply.readUInt32BE(10),
    shown: reply.readUInt32BE(18), seen: reply.readUInt32BE(22), letters: group.map((place) => letters.get(place) ?? "").join(""),
    same: own !== undefined && bodies[0] !== undefined && book.subarray(own.from, own.to).equals(bodies[0]),
  };
});
const isFilled = ({ letters }: Row): boolean => letters !== "" && [...letters].every((x) => x === ACCEPTED);
const filled = rows.filter(isFilled);
console.log(`${rows.length} programs: ${filled.filter(({ same }) => same).length} filled with the body of the book, ${filled.filter(({ same }) => !same).length} with another body, ${rows.length - filled.length} not filled; ${rows.filter((row) => !isFilled(row) && row.seen > 0).length} of these have a body whose cases hold`);
const lines = rows.map((row) => `${isFilled(row) ? (row.same ? "S" : "O") : row.says === "F" ? "p" : "-"} ${row.says} size ${row.size} moves ${row.moves} seen ${row.seen} bad ${row.bad} laws ${row.shown}/${row.names.length - 1} ${row.letters} ${row.ms.toFixed(1)} ms ${row.names[0]} ${row.bodies[0]?.toString("hex") ?? ""}`);
if (out === undefined) lines.forEach((line) => console.log(line));
else writeFileSync(out, `${lines.join("\n")}\n`);
