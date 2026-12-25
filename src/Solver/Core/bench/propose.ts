// Calls Propose (../propose.bend) on plain data, as the solver does, for some laws of a book whose proofs are hidden,
// and lets the core judge the bodies. Each call builds a store of its own: the turn 0 shows what that costs.
//
//   bun propose.ts <propose.wasm> <core.wasm> <book> <names> <turn> <shard> <stride>
//
// The arguments are those of search.ts, with a turn for the fuel.

// imports

import { readFileSync } from "node:fs";
import { getSession, getTurn } from "../../../Session/host.ts";
import { getCommand, getDefs, getJudged, sendBook } from "./book.ts";

// side effects

const [wasm, core, file, list, turn = "5", shard = "0", stride = "100"] = process.argv.slice(2);
if (wasm === undefined || core === undefined || file === undefined || list === undefined) throw Error("bun propose.ts <propose.wasm> <core.wasm> <book> <names> <turn> <shard> <stride>");
const book = readFileSync(file);
const defs = getDefs(book);
const places = new Map(defs.map(({ name }, i) => [name, i]));
const session = getSession(new WebAssembly.Module(readFileSync(wasm)));
sendBook(session, book);
const rows = readFileSync(list, "utf8").split("\n").filter((name, i) => name !== "" && i % Number(stride) === Number(shard)).map((name) => {
  const place = places.get(name);
  if (place === undefined) throw Error(`no def ${name}`);
  const before = performance.now();
  const body = Buffer.from(getTurn(session, getCommand("T", [place, Number(turn)])));
  return { name, place, body, ms: performance.now() - before };
});
const letters = getJudged(new WebAssembly.Module(readFileSync(core)), book, defs, new Map(rows.filter(({ body }) => body.length > 0).map(({ place, body }) => [place, body])));
rows.forEach(({ name, place, ms }) => console.log(`${letters.get(place) ?? "-"} ${ms.toFixed(0)} ms, ${place} defs before it: ${name}`));
