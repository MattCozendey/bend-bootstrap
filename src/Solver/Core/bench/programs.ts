// Hides programs of a book with the proofs of their laws, and lets the proposer (search.bend) find both from the types.
// The solver's program judges each program with its proofs in one book.
//
//   bun programs.ts <search.wasm> <solver.wasm> <book> <groups> <steps> <proof> <shard> <stride> [out]
//
// The modules and the book are as in search.ts. A line of groups has the name of a program and of its laws, in the
// order of the book: each stride-th line is tried, from the line shard on. steps is what one search for a program may
// take, and proof what one law may. out gets a line for each program.

// imports

import { appendFileSync, readFileSync, writeFileSync } from "node:fs";
import { getSession, getTurn } from "../../../Session/host.ts";
import { getNumbersCommand } from "../../scripts/protocol.ts";
import { ACCEPTED, getDefs, getJudged, sendBook } from "./book.ts";

// types

// held: how many small cases the last program that was found holds. same: a letter of SAME. shown: the laws of the last program that have a proof. seen: the programs whose
// cases hold. moves, bad: of the last search
type Row = { readonly held: number; readonly names: readonly string[]; readonly says: string; readonly same: string; readonly shown: number; readonly seen: number; readonly size: number; readonly moves: number; readonly bad: number; readonly ms: number; readonly bodies: readonly Buffer[]; readonly letters: string };

// constants

const HEAD = 27;
// how a program stands to that of the book: ? not known, = they convert, ~ they agree on all samples, o they differ
const SAME = "?=~o";
const UNUSED = 63;

// functions

// the bodies of a reply, each after its number of bytes
const getBodies = (reply: Buffer): readonly Buffer[] => {
  const bodies: Buffer[] = [];
  for (let i = HEAD; i < reply.length; i += 4 + reply.readUInt32BE(i)) bodies.push(reply.subarray(i + 4, i + 4 + reply.readUInt32BE(i)));
  return bodies;
};

const isFilled = ({ letters }: Row): boolean => letters !== "" && [...letters].every((x) => x === ACCEPTED);

const getLine = (row: Row): string => `${isFilled(row) ? "F" : row.says === "F" ? "p" : "-"}${row.bodies.length > 0 ? row.same : " "} ${row.says} size ${row.size} moves ${row.moves} seen ${row.seen} cases ${row.held} bad ${row.bad} laws ${row.shown}/${row.names.length - 1} ${row.letters} ${row.ms.toFixed(1)} ms ${row.names[0]} ${row.bodies[0]?.toString("hex") ?? ""}`;

// side effects

const [wasm, solver, file, list, steps = "30000", proof = "30000", shard = "0", stride = "1", out] = process.argv.slice(2);
if (wasm === undefined || solver === undefined || file === undefined || list === undefined) throw Error("bun programs.ts <search.wasm> <solver.wasm> <book> <groups> <steps> <proof> <shard> <stride> [out]");
const book = readFileSync(file);
const defs = getDefs(book);
const session = getSession(new WebAssembly.Module(readFileSync(wasm)));
const judge = new WebAssembly.Module(readFileSync(solver));
sendBook(session, book);
const places = new Map(defs.map(({ name }, i) => [name, i]));
getTurn(session, getNumbersCommand("P", [UNUSED, 0]));
if (out !== undefined) writeFileSync(out, "");
const rows = readFileSync(list, "utf8").split("\n").filter((line, i) => line !== "" && i % Number(stride) === Number(shard)).map((line): Row => {
  const names = line.split(" ");
  const group = names.map((name) => places.get(name) ?? -1);
  if (group.includes(-1)) throw Error(`no def ${names[group.indexOf(-1)]}`);
  group.forEach((place) => getTurn(session, getNumbersCommand("H", [place, 0])));
  const start = performance.now();
  const said = Buffer.from(getTurn(session, getNumbersCommand("G", [group[0] ?? 0, Number(steps), Number(proof), ...group.slice(1)])));
  const ms = performance.now() - start;
  const reply = said.subarray(4);
  group.forEach((place) => getTurn(session, getNumbersCommand("S", [place, 0])));
  const bodies = [...getBodies(reply)].reverse();
  const letters = bodies.length === group.length ? getJudged(judge, book, defs, new Map(group.map((place, i) => [place, bodies[i] ?? Buffer.alloc(0)]))) : new Map<number, string>();
  const row = {
    held: said.readUInt32BE(0), names, bodies, ms, says: "UFDCBN"[reply[1] ?? 0] ?? "?", bad: reply.readUInt32BE(3), size: reply.readUInt32BE(7), moves: reply.readUInt32BE(11),
    shown: reply.readUInt32BE(19), seen: reply.readUInt32BE(23), letters: group.map((place) => letters.get(place) ?? "").join(""),
    same: SAME[reply[0] ?? 0] ?? "?",
  };
  if (out === undefined) console.log(getLine(row));
  else appendFileSync(out, `${getLine(row)}\n`);
  return row;
});
const filled = rows.filter(isFilled);
const getCount = (some: readonly Row[], letters: string): number => some.filter(({ same }) => letters.includes(same)).length;
console.log(`${rows.length} programs: ${filled.length} filled: ${getCount(filled, "=")} convert with that of the book, ${getCount(filled, "~")} agree with it on all samples, ${getCount(filled, "o")} differ, ${getCount(filled, "?")} not known; ${rows.length - filled.length} not filled: ${rows.filter((row) => !isFilled(row) && row.seen > 0).length} of these had a body whose cases hold, ${rows.filter((row) => !isFilled(row) && row.seen > 0 && row.held === 0).length} of them with no case at all`);
