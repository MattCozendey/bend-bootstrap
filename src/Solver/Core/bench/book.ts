// A book as bytes for the hosts of the search: the place of each body, the session of search.bend that has the book, and what
// the solver's program says of a book in which some bodies are others.

// imports

import { type Session, getSession, getTurn } from "../../../Session/host.ts";
import { EFFORT, getAnswers, getReaches, sendBook as sendWhole, type Turn } from "../../scripts/ask.ts";
import { getCompact } from "../../scripts/compact.ts";
import { type Name, readRefs, type Row } from "../../scripts/protocol.ts";

// types

// from and to: the bytes of the body
export type Def = { readonly name: string; readonly from: number; readonly to: number };

// constants

// the letter of a def that is found, and that of one that is not found for another def or for no def
export const ACCEPTED = "1";
const OTHER = "?";
const PIECE = 1 << 21;
const NIL = 5;
const BYTE = 6;
const DEF = 13;
// how many parts each tag from 0 to 32 pops
const POPS = [0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 5, 1, 1, 2, 3, 1, 2, 3, 2, 3, 3, 3, 1, 1, 1, 3, 0, 3, 0, 3];

// functions

// the bytes in turns of whole tokens
export const sendBook = (session: Session, book: Uint8Array): readonly Buffer[] =>
  Array.from({ length: Math.ceil(book.length / PIECE) }, (_, i) =>
    Buffer.from(getTurn(session, Buffer.concat([Buffer.from("B"), book.subarray(i * PIECE, (i + 1) * PIECE)]))));

// the defs in the order of the book. The tokens are those of Bk.Book.read (src/Book/impl.bend)
export const getDefs = (book: Uint8Array): readonly Def[] => {
  // where the tokens of each part of the stack end, and its bytes when it is a name
  const stack: { readonly end: number; readonly name?: readonly number[] }[] = [];
  const defs: Def[] = [];
  for (let i = 0; i < book.length; i += 2) {
    const tag = book[i] ?? 0;
    const size = stack.length - (POPS[tag] ?? 0);
    // the parts of a def: the def before it, its name, its type, its body and its flag
    if (tag === DEF) defs.push({ name: String.fromCharCode(...(stack[size + 1]?.name ?? [])), from: stack[size + 2]?.end ?? 0, to: stack[size + 3]?.end ?? 0 });
    if (tag !== NIL) {
      stack.length = size;
      stack.push({ end: i + 2 });
      continue;
    }
    const bytes: number[] = [];
    while (book[i + 2] === BYTE) bytes.push(book[(i += 2) + 1] ?? 0);
    stack.push({ end: i + 2, name: bytes.reverse() });
  }
  return defs.reverse();
};

// the tokens of each def alone, in the order of the book: what comes after the defs before it, up to the token that adds it
export const getDefTokens = (book: Uint8Array): readonly Uint8Array[] => {
  const stack: number[] = [];
  const spans: Uint8Array[] = [];
  for (let i = 0; i < book.length; i += 2) {
    const tag = book[i] ?? 0;
    const size = stack.length - (POPS[tag] ?? 0);
    // the token after it puts it into the list of the defs before it
    if (tag === DEF) spans.push(book.subarray(stack[size] ?? 0, i + 4));
    if (tag !== NIL) {
      stack.length = size;
      stack.push(i + 2);
      continue;
    }
    while (book[i + 2] === BYTE) i += 2;
    stack.push(i + 2);
  }
  return spans.reverse();
};

// the letter with which the core refuses the def itself, when it is not found (Core/impl.bend)
export const getLetter = <D>(row: Row<D> | undefined, name: Name): string => {
  if (row?.verdict === "found") return ACCEPTED;
  const hint = row?.hints.find((hint) => hint.kind === "refused" && hint.name === name && hint.choices.length === 0);
  return hint?.kind === "refused" ? hint.letter : OTHER;
};

// the letter for each def that has another body, in the book with all of these bodies
export const getJudged = (solver: WebAssembly.Module, book: Uint8Array, defs: readonly Def[], bodies: ReadonlyMap<number, Uint8Array>): ReadonlyMap<number, string> => {
  const places = [...bodies.keys()].sort((a, b) => b - a);
  const starts = [0, ...places.map((place) => defs[place]?.to ?? 0)];
  const session = getSession(solver);
  const turn: Turn = (command) => getTurn(session, command);
  const changed = Buffer.concat([
    ...places.flatMap((place, i) => [book.subarray(starts[i], defs[place]?.from), bodies.get(place) ?? new Uint8Array()]),
    book.subarray(starts.at(-1)),
  ]);
  const packed = getCompact(changed);
  sendWhole(turn, (at, size) => packed.subarray(at, at + size), []);
  const names = places.map((place) => defs[place]?.name ?? "");
  const rows = getAnswers(turn, { defs, holes: [] }, names, getReaches(() => readRefs([changed])), EFFORT);
  return new Map(places.map((place, i) => [place, getLetter(rows[i], names[i] ?? "")]));
};
