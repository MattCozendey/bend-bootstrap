// Asks our solver (bin/solver.wasm) whether a body proves a statement, given only the statements of the lemmas that it uses, or
// for a shorter proof than the one that the book has.
//
// To judge, each def that is evidence (book.ts) gets one more premise, an empty type, which also is its body: lemma : ∀+e:{}. A, by
// λe. absurd(e). Each body that is asked for gets the same premise, and passes it on. So no proof of a lemma is read, which makes
// a question cheap, and no question can use that a stub is false: it would have to say so in its own body. A body that needs a
// lemma to compute is refused, although it may be right. A search would say so, so for a shorter proof the lemmas are whole.
//
// This file has mutation for one batch after the other.

// imports

import { readFileSync } from "node:fs";
import { join } from "node:path";
import { isMainThread, parentPort } from "node:worker_threads";
import { getSession, getTurn } from "../../src/Session/host.ts";
import { REPO } from "../../src/Shared/shared.ts";
import { type Effort, EFFORT, getAnswers, MOST_FUEL, sendBook } from "../../src/Solver/scripts/ask.ts";
import { getBook, getDefs } from "../../src/Solver/scripts/bytes.ts";
import { getCompact } from "../../src/Solver/scripts/compact.ts";
import { type Def, getBookBytes, getEdit, getShorten, type Name, type Term } from "../../src/Solver/scripts/protocol.ts";
import type { Book } from "./book.ts";
import { getUses, mapParts } from "./terms.ts";

// types

// a book of defs and the names in it to judge, or the text of a book and the defs of it to make shorter
type Batch = { readonly defs: readonly Def[]; readonly names: readonly Name[] } | { readonly text: Uint8Array; readonly asked: readonly Def[] };

// constants

const SOLVER = join(REPO, "bin/solver.wasm");
const EMPTY: Term = ["Enu", []];
const STUB: Term = ["Lam", 2, ["App", 1, ["Efq"], ["Var", 0]]];
// the questions that one book has, so that a session stays small
const BATCH = 60;
// what src/Session/host.ts says of a session that is out of it
const NO_MEMORY = "out of memory";
// a pass proposes a body and the next one has it. What the search for a shorter proof does not find at once, it does not find
const SHORTEN: Effort = { fuel: MOST_FUEL, passes: 2 };

// functions

// what is asked has a name of its own, since another def of the batch may use the old one by its statement
const getAsked = (i: number): Name => `asked.${i}`;

// each name that is a stub gets the premise, which is the first variable of the def
const getPassed = (term: Term, isStub: (name: Name) => boolean, depth = 0): Term =>
  term[0] === "Ref" && isStub(term[1]) ? ["App", 2, term, ["Var", depth]] : mapParts(term, depth, (part, below) => getPassed(part, isStub, below));

// what is asked for, and the statements that it rests on
const getJudging = (book: Book, asked: readonly Def[]): Batch => {
  const isStub = (name: Name): boolean => book.has(name) && !book.meaning.has(name);
  const seen = new Set(asked.flatMap(({ type, body }) => [...getUses(type), ...getUses(body)]).filter(book.has));
  for (const name of seen) {
    const uses = isStub(name) ? getUses(book.get(name).type) : book.getUsed(name);
    for (const use of uses) if (book.has(use)) seen.add(use);
  }
  const names = book.names.filter((name) => seen.has(name));
  const getType = (type: Term): Term => ["All", 2, EMPTY, getPassed(type, isStub)];
  const rename = (term: Term, from: Name, to: Name): Term =>
    term[0] === "Ref" && term[1] === from ? ["Ref", to] : mapParts(term, 0, (part) => rename(part, from, to));
  const defs = [
    ...names.filter((name) => !isStub(name)).map(book.get),
    ...names.filter(isStub).map((name) => ({ name, type: getType(book.get(name).type), body: STUB, isOpaque: false })),
    ...asked.map(({ name, type, body }, i) => ({
      name: getAsked(i),
      type: getType(type),
      body: rename(["Lam", 2, getPassed(body, isStub)], name, getAsked(i)),
      isOpaque: false,
    })),
  ];
  return { defs, names: asked.map((_, i) => getAsked(i)) };
};

// the answers for a batch, by a session of its own: a stub for a body that is right, or the body that is shorter. This is what a
// worker runs
const getAnswered = (batch: Batch): readonly (Term | undefined)[] => {
  const bytes = getCompact("text" in batch ? getBook(getDefs(Buffer.from(batch.text.buffer))) : Buffer.from(getBookBytes(batch.defs), "latin1"));
  const session = getSession(new WebAssembly.Module(readFileSync(SOLVER)));
  const turn = (command: Uint8Array) => getTurn(session, command);
  sendBook(turn, (at, size) => bytes.subarray(at, at + size), []);
  const ask = (names: readonly Name[], holes: readonly Name[], effort: Effort) =>
    getAnswers(turn, { defs: names.map((name) => ({ name })), holes }, names, (from, to) => from === to, effort);
  if ("names" in batch) return ask(batch.names, [], EFFORT).map(({ verdict }) => (verdict === "found" ? STUB : undefined));
  return batch.asked.map((def) => {
    const [old, hole] = getShorten(def);
    [old, hole].forEach((change) => turn(getEdit(change)));
    const [row] = ask([def.name], [def.name], SHORTEN);
    [{ kind: "drop", name: old.def.name } as const, { kind: "put", def, isHole: false } as const].forEach((change) => turn(getEdit(change)));
    return row?.verdict === "found" ? row.worlds[0]?.[0] : undefined;
  });
};

// the answers of a worker, whose memory goes with it, or undefined when it has not enough
const tryBatch = async (batch: Batch): Promise<readonly (Term | undefined)[] | undefined> => {
  const worker = new Worker(import.meta.url);
  try {
    return await new Promise((resolve, reject) => {
      worker.onmessage = ({ data }) => resolve(data);
      worker.onerror = ({ message }) => (message.includes(NO_MEMORY) ? resolve(undefined) : reject(Error(message)));
      worker.postMessage(batch);
    });
  } finally {
    worker.terminate();
  }
};

// whether the body that each name gets is right. It is read when its batch begins, since all of them are too many for the memory
export const getJudged = async (book: Book, names: readonly Name[], getBody: (name: Name) => Term): Promise<readonly boolean[]> => {
  // a batch that is too much is asked again in halves, and a def that is too much alone is not right
  const getSome = async (some: readonly Name[]): Promise<readonly boolean[]> => {
    const answers = await tryBatch(getJudging(book, some.map((name) => ({ ...book.get(name), body: getBody(name) }))));
    if (answers !== undefined) return answers.map((body) => body !== undefined);
    if (some.length === 1) return [false];
    const half = Math.ceil(some.length / 2);
    return [...(await getSome(some.slice(0, half))), ...(await getSome(some.slice(half)))];
  };
  const judged: boolean[] = [];
  for (let i = 0; i < names.length; i += BATCH) judged.push(...(await getSome(names.slice(i, i + BATCH))));
  return judged;
};

// a shorter body for each name, where the solver finds one. It has the whole book, so it can use a lemma that the old proof does not
export const getShorter = async (book: Book, names: readonly Name[]): Promise<readonly (Term | undefined)[]> => {
  const answers = await tryBatch({ text: book.text, asked: names.map(book.get) });
  if (answers === undefined) throw Error(NO_MEMORY);
  return answers;
};

// side effects

if (!isMainThread) parentPort!.on("message", (batch: Batch) => parentPort!.postMessage(getAnswered(batch)));
