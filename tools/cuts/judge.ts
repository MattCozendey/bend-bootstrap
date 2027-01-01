// Asks our solver (bin/solver.wasm) whether a body proves a statement, given only the statements of the lemmas that it uses.
//
// Each def that is evidence (book.ts) gets one more premise, an empty type, which also is its body: lemma : ∀+e:{}. A, by λe.
// absurd(e). Each body that is asked for gets the same premise, and passes it on. So no proof of a lemma is read, which makes a
// question cheap, and no question can use that a stub is false: it would have to say so in its own body. A body that needs a
// lemma to compute is refused, although it may be right.
//
// This file has mutation for the order in which the threads end.

// imports

import { readFileSync } from "node:fs";
import { join } from "node:path";
import { isMainThread, parentPort } from "node:worker_threads";
import { getSession, getTurn } from "../../src/Session/host.ts";
import { REPO } from "../../src/Shared/shared.ts";
import { EFFORT, getAnswers, sendBook } from "../../src/Solver/scripts/ask.ts";
import { getCompact } from "../../src/Solver/scripts/compact.ts";
import { type Def, getBookBytes, type Name, type Term } from "../../src/Solver/scripts/protocol.ts";
import type { Book } from "./book.ts";
import { getUses, mapParts } from "./terms.ts";

// types

// the last count defs are what is asked
type Batch = { readonly defs: readonly Def[]; readonly count: number };

// constants

const SOLVER = join(REPO, "bin/solver.wasm");
const EMPTY: Term = ["Enu", []];
const STUB: Term = ["Lam", 2, ["App", 1, ["Efq"], ["Var", 0]]];
// the questions that one book has, so that a session stays small
const BATCH = 60;
const THREADS = 2;

// functions

// what is asked has a name of its own, since another def of the batch may use the old one by its statement
const getAsked = (i: number): Name => `asked.${i}`;

// each name that is a stub gets the premise, which is the first variable of the def
const getPassed = (term: Term, isStub: (name: Name) => boolean, depth = 0): Term =>
  term[0] === "Ref" && isStub(term[1]) ? ["App", 2, term, ["Var", depth]] : mapParts(term, depth, (part, below) => getPassed(part, isStub, below));

// the defs of the book that a batch has: what it asks for, and what this rests on
const getDefs = (book: Book, asked: readonly Def[]): readonly Def[] => {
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
  return [
    ...names.filter((name) => !isStub(name)).map(book.get),
    ...names.filter(isStub).map((name) => ({ name, type: getType(book.get(name).type), body: STUB, isOpaque: false })),
    ...asked.map(({ name, type, body }, i) => ({
      name: getAsked(i),
      type: getType(type),
      body: rename(["Lam", 2, getPassed(body, isStub)], name, getAsked(i)),
      isOpaque: false,
    })),
  ];
};

// whether each of the questions of a batch is found, by a session of its own. This is what a worker runs
const getAnswered = ({ defs, count }: Batch): readonly boolean[] => {
  const bytes = getCompact(Buffer.from(getBookBytes(defs), "latin1"));
  const session = getSession(new WebAssembly.Module(readFileSync(SOLVER)));
  const turn = (command: Uint8Array) => getTurn(session, command);
  sendBook(turn, (at, size) => bytes.subarray(at, at + size), []);
  const names = Array.from({ length: count }, (_, i) => getAsked(i));
  return getAnswers(turn, { defs, holes: [] }, names, (from, to) => from === to, EFFORT).map(({ verdict }) => verdict === "found");
};

// whether each body is right
export const getJudged = async (book: Book, asked: readonly Def[]): Promise<readonly boolean[]> => {
  const batches = Array.from({ length: Math.ceil(asked.length / BATCH) }, (_, i) => asked.slice(i * BATCH, (i + 1) * BATCH));
  const answers: (readonly boolean[])[] = [];
  const todo = batches.keys();
  await Promise.all(
    Array.from({ length: THREADS }, async () => {
      for (const i of todo) {
        const batch: Batch = { defs: getDefs(book, batches[i]!), count: batches[i]!.length };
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

// side effects

if (!isMainThread) parentPort!.on("message", (batch: Batch) => parentPort!.postMessage(getAnswered(batch)));
