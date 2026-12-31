// Reads the short form of a book, which bin/front.wasm gives (src/Front/Short/impl.bend says what it is). What is wrong
// here makes a wrong book: this is trusted like the parser (README 5.1).
//
// This file has mutation for speed: our own book has 300 MB of bytes.

// imports

import { type Def, type Name, type Quan, TERMS, type Term, TOKEN } from "../Solver/scripts/protocol.ts";

// types

// what is still to come of a term or a def: how many parts, and the tokens after them
type Open = { parts: number; readonly end: readonly number[] };

// the short form from a place on, which each call moves. names: those of the table at its start
type Reader = {
  readonly names: readonly Uint8Array[];
  readonly isEnd: () => boolean;
  readonly getByte: () => number;
  readonly getNumber: () => number;
};

// constants

const UNIT = 2;
const FIRST_ROOM = 2 ** 16;
// the kinds in the order of their bytes
const KINDS = [
  ...["Var", "Ref", "Ann", "Let", "Typ", "Min", "All", "Lam", "App", "Sig", "Tup", "Prj"],
  ...["Enu", "Lab", "Mat", "Efq", "Eql", "Rfl", "Rwt"],
] as const;
const HAS_QUAN: ReadonlySet<string> = new Set(["Let", "All", "Lam", "App", "Sig", "Tup"]);
const HAS_NAME: ReadonlySet<string> = new Set(["Ref", "Lab", "Mat"]);
// for each kind, the token of its term, and how many of its parts are terms
const TERM_KINDS = KINDS.map((tag) => {
  const [hasQuan, hasName] = [HAS_QUAN.has(tag), HAS_NAME.has(tag)];
  const [token, parts] = TERMS[tag];
  return { tag, hasQuan, hasName, end: [token], parts: tag === "Var" || tag === "Enu" ? 0 : parts - Number(hasQuan) - Number(hasName) };
});
const DEF_ENDS: ReadonlyMap<number, readonly number[]> = new Map([
  [KINDS.length, [TOKEN.false, TOKEN.def, TOKEN.defs]],
  [KINDS.length + 1, [TOKEN.true, TOKEN.def, TOKEN.defs]],
]);


// functions

const fail = (what: string): never => {
  throw Error(`the short book has no ${what}`);
};

const getReader = (short: Uint8Array): Reader => {
  let at = 0;
  const getByte = (): number => short[at++] ?? fail("end");
  const getNumber = (): number => {
    let number = 0;
    for (let scale = 1; ; scale *= 128) {
      const byte = getByte();
      number += (byte % 128) * scale;
      if (byte < 128) return number;
    }
  };
  const names = Array.from({ length: getNumber() }, () => {
    const length = getNumber();
    at += length;
    return short.subarray(at - length, at);
  });
  return { names, isEnd: () => at >= short.length, getByte, getNumber };
};

// the bytes of the book, as Write.book (src/Solver/Core/write.bend) gives them, the last def first: in one pass, into one
// buffer, with the bytes of each name made once
export const getLongBook = (short: Uint8Array): Uint8Array => {
  const { names, isEnd, getByte, getNumber } = getReader(short);
  const nameBytes = names.map((name) => {
    const bytes = new Uint8Array(UNIT * (name.length + 1));
    bytes[0] = TOKEN.word;
    for (let i = 0; i < name.length; i++) {
      bytes[UNIT * (i + 1)] = TOKEN.letter;
      bytes[UNIT * (i + 1) + 1] = name[name.length - 1 - i] ?? 0;
    }
    return bytes;
  });
  let out = new Uint8Array(Math.max(FIRST_ROOM, 8 * short.length));
  let size = 0;
  const room = (more: number): void => {
    if (size + more <= out.length) return;
    const bigger = new Uint8Array(Math.max(2 * out.length, size + more));
    bigger.set(out.subarray(0, size));
    out = bigger;
  };
  const write = (token: number): void => {
    room(UNIT);
    out[size] = token;
    out[size + 1] = 0;
    size += UNIT;
  };
  const writeName = (number: number): void => {
    const bytes = nameBytes[number] ?? fail("name of this number");
    room(bytes.length);
    out.set(bytes, size);
    size += bytes.length;
  };
  // what is open: how many parts each still has, and what ends it (a kind, or a def by DEF_ENDS)
  const parts: number[] = [];
  const ends: (readonly number[])[] = [];
  write(TOKEN.noDefs);
  while (!isEnd()) {
    const byte = getByte();
    const defEnd = parts.length === 0 ? DEF_ENDS.get(byte) : undefined;
    if (defEnd !== undefined) {
      writeName(getNumber());
      parts.push(2);
      ends.push(defEnd);
      continue;
    }
    const kind = parts.length === 0 ? undefined : TERM_KINDS[byte % 32];
    if (kind === undefined) return fail(`kind ${byte}`);
    if (kind.hasQuan) write(Math.floor(byte / 32));
    if (kind.hasName) writeName(getNumber());
    if (kind.tag === "Var") {
      write(TOKEN.zero);
      for (let i = getNumber(); i > 0; i--) write(TOKEN.succ);
    }
    if (kind.tag === "Enu") {
      write(TOKEN.nil);
      const numbers = Array.from({ length: getNumber() }, getNumber).reverse();
      for (const number of numbers) {
        writeName(number);
        write(TOKEN.cons);
      }
    }
    parts.push(kind.parts);
    ends.push(kind.end);
    // what has all its parts ends, and is a part of what is open before it
    while (parts.length > 0 && parts[parts.length - 1] === 0) {
      for (const token of ends.pop() ?? []) write(token);
      parts.pop();
      if (parts.length > 0) parts[parts.length - 1] = (parts[parts.length - 1] ?? 0) - 1;
    }
  }
  if (parts.length > 0) fail("end");
  return out.subarray(0, size);
};

// the defs of the book, the last one first. They are what readBook gives for the long form, without its 300 MB
export function* readShortBook(short: Uint8Array): Generator<Def> {
  const { names, isEnd, getByte, getNumber } = getReader(short);
  const texts = names.map((name) => Buffer.from(name).toString("latin1"));
  const getName = (): Name => texts[getNumber()] ?? fail("name of this number");
  const getTerm = (): Term => {
    const byte = getByte();
    const { tag, hasQuan, hasName, parts } = TERM_KINDS[byte % 32] ?? fail(`kind ${byte}`);
    if (tag === "Var") return [tag, getNumber()];
    if (tag === "Enu") return [tag, Array.from({ length: getNumber() }, getName)];
    const term: unknown[] = [tag];
    if (hasQuan) term.push(Math.floor(byte / 32) as Quan);
    if (hasName) term.push(getName());
    for (let i = 0; i < parts; i++) term.push(getTerm());
    return term as unknown as Term;
  };
  while (!isEnd()) {
    const byte = getByte();
    if (!DEF_ENDS.has(byte)) fail(`kind ${byte}`);
    yield { name: getName(), type: getTerm(), body: getTerm(), isOpaque: byte === KINDS.length + 1 };
  }
}
