// The cost of an edit in a session of the solver's program that has judged the whole book. A session reads the book and
// asks for each def; its snapshot is the start of each copy. In a copy, an edit puts a def again in its place (the same
// bytes), and then come the questions of the defs that rest on it (its cone), or of all defs; and then the same edit and
// questions once more.
//
//   [WARM=1] [KINDS=cone,all,page,one] [CONE=n] [BATCH=n] bun edits.ts <solver.wasm> <book> [NAME...]
//
// The snapshot stays in memory. WARM=1: before the snapshot, an edit of a leaf, so that the index of users is there for each
// copy. KINDS: what is asked after an edit: cone or all in batches of BATCH questions (default 1024; a page looks at each
// question of its batch that is left), all as one batch with one page for all answers and one pass (page), or one question
// that names all defs (one). Without names it takes a leaf (a def that nothing names), the def with the cone nearest to
// MEDIAN_CONE, and the one with the largest cone of at most CONE (default 3000) defs. BROKEN=1: in each copy, the def of the
// median cone gets a body with no type first, and all defs are asked, so that the book has failing defs before the edit.

// imports

import { readFileSync } from "node:fs";
import { getSession, getSnapshot, getTurn } from "../../../Session/host.ts";
import { EFFORT, getAnswers, getReaches, sendBook, type Turn } from "../../scripts/ask.ts";
import { type Def, getAsk, getEdit, getPage, getProven, type Name, readBook, readRefs, readReply } from "../../scripts/protocol.ts";

// constants

const [DEF, NIL, BYTE, NO_DEFS] = [13, 5, 6, 11];
// how many parts each tag from 0 to 32 pops (book.ts)
const POPS = [0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 5, 1, 1, 2, 3, 1, 2, 3, 2, 3, 3, 3, 1, 1, 1, 3, 0, 3, 0, 3];
const LIMIT_CONE = Number(process.env.CONE ?? 3000);
// the median size of a cone in our book
const MEDIAN_CONE = 146;
const BATCH = Number(process.env.BATCH ?? 1024);
const MOST = 2 ** 32 - 1;

// functions

// each def with the place of its bytes: from the first byte of its name to the end of its token for the list of defs
const getPlaces = (book: Uint8Array): ReadonlyMap<Name, readonly [number, number]> => {
  const stack: { readonly end: number; readonly name?: readonly number[] }[] = [];
  const places = new Map<Name, readonly [number, number]>();
  for (let i = 0; i < book.length; i += 2) {
    const tag = book[i] ?? 0;
    const size = stack.length - (POPS[tag] ?? 0);
    if (tag === DEF) places.set(String.fromCharCode(...(stack[size + 1]?.name ?? [])), [stack[size]?.end ?? 0, i + 4]);
    if (tag !== NIL) {
      stack.length = size;
      stack.push({ end: i + 2 });
      continue;
    }
    const bytes: number[] = [];
    while (book[i + 2] === BYTE) bytes.push(book[(i += 2) + 1] ?? 0);
    stack.push({ end: i + 2, name: bytes.reverse() });
  }
  return places;
};

const time = <T>(what: string, go: () => T): T => {
  const from = performance.now();
  const value = go();
  console.log(`${what}: ${(performance.now() - from).toFixed(0)} ms`);
  return value;
};

// side effects

const [wasm, file, ...asked] = process.argv.slice(2);
if (wasm === undefined || file === undefined) throw Error("bun edits.ts <solver.wasm> <book> [NAME...]");
const book = readFileSync(file);
const module = new WebAssembly.Module(readFileSync(wasm));
const places = getPlaces(book);
const names = [...places.keys()].reverse();
const refs = readRefs([book]);
const users = new Map<Name, Name[]>();
for (const [name, rs] of refs) for (const r of rs) (users.get(r) ?? users.set(r, []).get(r))?.push(name);
const getCone = (name: Name): readonly Name[] => {
  const rest = new Set([name]);
  for (const one of rest) users.get(one)?.forEach((user) => rest.add(user));
  return [...rest];
};
const getDef = (name: Name): Def => {
  const [from, to] = places.get(name) ?? [0, 0];
  const [def] = readBook(Buffer.concat([Uint8Array.of(NO_DEFS, 0), book.subarray(from, to)]));
  if (def === undefined) throw Error(`no def ${name}`);
  return def;
};
const reaches = getReaches(() => refs);
const instance = { defs: names.map((name) => ({ name })), holes: [] };
// one batch, one page for all its answers, one pass
const getPaged = (turn: Turn, batch: readonly Name[]): number => {
  turn(getAsk(batch.map(getProven)));
  return readReply(turn(getPage(MOST, { answers: batch.length, witnesses: 1, cores: 0, keys: 0 })), instance).rows.filter((row) => row.verdict === "found").length;
};
// one question: each def of the batch is proven. Its answer is found only when all of them are
const getOne = (turn: Turn, batch: readonly Name[]): number => {
  turn(getAsk([{ asked: batch.flatMap((name) => getProven(name).asked), rest: "ignore" }]));
  const [row] = readReply(turn(getPage(MOST, { answers: 1, witnesses: 1, cores: 0, keys: 0 })), instance).rows;
  return row?.verdict === "found" ? batch.length : 0;
};
const getFound = (turn: Turn, batch: readonly Name[]): number =>
  Array.from({ length: Math.ceil(batch.length / BATCH) }, (_, i) => batch.slice(i * BATCH, (i + 1) * BATCH))
    .reduce((sum, part) => sum + getAnswers(turn, instance, part, reaches, EFFORT).filter((row) => row.verdict === "found").length, 0);
const leaf = names.find((name) => !users.has(name) && name !== "main") ?? "";
const targets = asked.length > 0
  ? asked
  : (() => {
      const sizes = names.filter((name) => users.has(name)).map((name) => [name, getCone(name).length] as const).filter(([, n]) => n <= LIMIT_CONE);
      const hub = sizes.reduce((best, one) => (one[1] > best[1] ? one : best))[0];
      const median = sizes.reduce((best, one) => (Math.abs(one[1] - MEDIAN_CONE) < Math.abs(best[1] - MEDIAN_CONE) ? one : best))[0];
      return [leaf, median, hub];
    })();
const broken = names.filter((name) => users.has(name)).map((name) => [name, getCone(name).length] as const)
  .reduce((best, one) => (Math.abs(one[1] - MEDIAN_CONE) < Math.abs(best[1] - MEDIAN_CONE) ? one : best))[0];
console.log(`${names.length} defs, ${book.length} bytes; targets ${targets.map((t) => `${t} (cone ${getCone(t).length})`).join(", ")}`);
const snapshot = (() => {
  const session = getSession(module);
  const turn: Turn = (c) => getTurn(session, c);
  time("read", () => sendBook(turn, (at, size) => book.subarray(at, at + size), []));
  console.log(`found ${time("ask all, first", () => getFound(turn, names))} of ${names.length}`);
  if (process.env.WARM === "1") {
    time("warm edit", () => turn(getEdit({ kind: "put", def: getDef(leaf), isHole: false })));
    getFound(turn, [leaf]);
  }
  return time("snapshot", () => getSnapshot(session));
})();
console.log(`snapshot ${(snapshot.length / 2 ** 20).toFixed(0)} MiB`);
const index = new Map(names.map((name, i) => [name, i]));
for (const target of targets) {
  const cone = getCone(target).toSorted((a, b) => (index.get(a) ?? 0) - (index.get(b) ?? 0));
  const edit = getEdit({ kind: "put", def: getDef(target), isHole: false });
  for (const kind of (process.env.KINDS ?? "cone,all").split(",")) {
    const copy = time(`${target}: restore`, () => getSession(module, snapshot));
    const turn: Turn = (c) => getTurn(copy, c);
    const batch = kind === "cone" ? cone : names;
    if (process.env.BROKEN === "1") {
      time(`${target}: break ${broken}`, () => turn(getEdit({ kind: "put", def: { ...getDef(broken), body: ["Efq"] }, isHole: false })));
      console.log(`${target}: found ${time(`${target}: ask all after the break`, () => getPaged(turn, names))} of ${names.length}`);
    }
    for (const round of ["first", "second"]) {
      time(`${target}: ${round} edit (${edit.length} bytes)`, () => turn(edit));
      const ask = kind === "page" ? getPaged : kind === "one" ? getOne : getFound;
      console.log(`${target}: found ${time(`${target}: ${round} ask ${kind} (${batch.length})`, () => ask(turn, batch))} of ${batch.length}`);
    }
  }
}
