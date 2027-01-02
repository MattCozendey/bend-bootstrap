// Asks our solver (bin/solver.wasm) whether a body proves a statement, given only the statements of the lemmas that it uses, or
// for a shorter proof than the one that the book has.
//
// To judge, each def that is evidence (book.ts) gets one more premise, an empty type, which also is its body: lemma : ∀+e:{}. A, by
// λe. absurd(e). Each body that is asked for gets the same premise, and passes it on. So no proof of a lemma is read, which makes
// a question cheap, and no question can use that a stub is false: it would have to say so in its own body. A body that needs a
// lemma to compute is refused, although it may be right. A search would say so, so for a shorter proof the lemmas are whole.
//
// This file has mutation for the order in which the threads end.

// imports

import { readFileSync } from "node:fs";
import { join } from "node:path";
import { isMainThread, parentPort } from "node:worker_threads";
import { getSession, getTurn } from "../../src/Session/host.ts";
import { REPO } from "../../src/Shared/shared.ts";
import { type Effort, EFFORT, getAnswers, MOST_FUEL, sendBook } from "../../src/Solver/scripts/ask.ts";
import { getCompact } from "../../src/Solver/scripts/compact.ts";
import { type Def, getBookBytes, getEdit, getShorten, type Name, type Term } from "../../src/Solver/scripts/protocol.ts";
import { type Book, getClosure } from "./book.ts";
import { getUses, mapParts } from "./terms.ts";

// types

// a book, and the names in it that are asked for
type Batch = { readonly kind: "judge" | "shorten"; readonly defs: readonly Def[]; readonly names: readonly Name[] };

// constants

const SOLVER = join(REPO, "bin/solver.wasm");
const EMPTY: Term = ["Enu", []];
const STUB: Term = ["Lam", 2, ["App", 1, ["Efq"], ["Var", 0]]];
// the questions that one book has, so that a session stays small
const BATCH = 60;
const THREADS = 2;
// one page is enough: what the search for a shorter proof does not find at once, it does not find
const SHORTEN: Effort = { fuel: MOST_FUEL, passes: 1 };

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
  return { kind: "judge", defs, names: asked.map((_, i) => getAsked(i)) };
};

// the defs with all that they rest on
const getShortening = (book: Book, asked: readonly Def[]): Batch => {
  const names = asked.map(({ name }) => name);
  const closure = getClosure(names, book.getUsed);
  return { kind: "shorten", defs: book.names.filter((name) => closure.has(name)).map(book.get), names };
};

// the answers for a batch, by a session of its own: each body that is right, or that is shorter. This is what a worker runs
const getAnswered = ({ kind, defs, names }: Batch): readonly (Term | undefined)[] => {
  const bytes = getCompact(Buffer.from(getBookBytes(defs), "latin1"));
  const session = getSession(new WebAssembly.Module(readFileSync(SOLVER)));
  const turn = (command: Uint8Array) => getTurn(session, command);
  sendBook(turn, (at, size) => bytes.subarray(at, at + size), []);
  const ask = (some: readonly Name[], holes: readonly Name[], effort: Effort) => getAnswers(turn, { defs, holes }, some, (from, to) => from === to, effort);
  const own = new Map(defs.map((def) => [def.name, def]));
  if (kind === "judge") return ask(names, [], EFFORT).map(({ verdict }, i) => (verdict === "found" ? own.get(names[i]!)!.body : undefined));
  return names.map((name) => {
    const def = own.get(name)!;
    const [old, hole] = getShorten(def);
    [old, hole].forEach((change) => turn(getEdit(change)));
    const [row] = ask([name], [name], SHORTEN);
    [{ kind: "drop", name: old.def.name } as const, { kind: "put", def, isHole: false } as const].forEach((change) => turn(getEdit(change)));
    return row?.verdict === "found" ? row.worlds[0]?.[0] : undefined;
  });
};

const getAll = async (getBatch: (book: Book, asked: readonly Def[]) => Batch, book: Book, asked: readonly Def[]): Promise<readonly (Term | undefined)[]> => {
  const batches = Array.from({ length: Math.ceil(asked.length / BATCH) }, (_, i) => asked.slice(i * BATCH, (i + 1) * BATCH));
  const answers: (readonly (Term | undefined)[])[] = [];
  const todo = batches.keys();
  await Promise.all(
    Array.from({ length: THREADS }, async () => {
      for (const i of todo) {
        const batch = getBatch(book, batches[i]!);
        // the memory of a session goes with its worker
        const worker = new Worker(import.meta.url);
        answers[i] = await new Promise((resolve, reject) => {
          worker.onmessage = ({ data }) => resolve(data);
          worker.onerror = ({ message }) => reject(Error(message));
          worker.postMessage(batch);
        });
        worker.terminate();
      }
    }),
  );
  return answers.flat();
};

// whether each body is right
export const getJudged = async (book: Book, asked: readonly Def[]): Promise<readonly boolean[]> => (await getAll(getJudging, book, asked)).map((body) => body !== undefined);

// a shorter body for each def, where the solver finds one
export const getShorter = (book: Book, asked: readonly Def[]): Promise<readonly (Term | undefined)[]> => getAll(getShortening, book, asked);

// side effects

if (!isMainThread) parentPort!.on("message", (batch: Batch) => parentPort!.postMessage(getAnswered(batch)));
