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

const NO_DEFS = Buffer.from([TOKEN.noDefs, 0]);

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

// the bytes that Write.book (src/Solver/Core/write.bend) gives for each def, the last def first
function* getDefBytes(short: Uint8Array): Generator<Uint8Array> {
  const { names, isEnd, getByte, getNumber } = getReader(short);
  let out = Buffer.alloc(FIRST_ROOM);
  let size = 0;
  const write = (token: number, letter = 0): void => {
    if (size === out.length) out = Buffer.concat([out, Buffer.alloc(out.length)]);
    out[size] = token;
    out[size + 1] = letter;
    size += UNIT;
  };
  const getName = (): Uint8Array => names[getNumber()] ?? fail("name of this number");
  const writeName = (name: Uint8Array): void => {
    write(TOKEN.word);
    for (let i = name.length - 1; i >= 0; i--) write(TOKEN.letter, name[i]);
  };
  const open: Open[] = [];
  while (!isEnd()) {
    const byte = getByte();
    const defEnd = open.length === 0 ? DEF_ENDS.get(byte) : undefined;
    if (defEnd !== undefined) {
      writeName(getName());
      open.push({ parts: 2, end: defEnd });
      continue;
    }
    const kind = open.length === 0 ? undefined : TERM_KINDS[byte % 32];
    if (kind === undefined) return fail(`kind ${byte}`);
    if (kind.hasQuan) write(Math.floor(byte / 32));
    if (kind.hasName) writeName(getName());
    if (kind.tag === "Var") {
      write(TOKEN.zero);
      for (let i = getNumber(); i > 0; i--) write(TOKEN.succ);
    }
    if (kind.tag === "Enu") {
      write(TOKEN.nil);
      for (const name of Array.from({ length: getNumber() }, getName).reverse()) {
        writeName(name);
        write(TOKEN.cons);
      }
    }
    open.push({ parts: kind.parts, end: kind.end });
    // what has all its parts ends, and is a part of what is open before it
    for (let last = open.at(-1); last?.parts === 0; last = open.at(-1)) {
      for (const token of last.end) write(token);
      open.pop();
      const before = open.at(-1);
      if (before !== undefined) before.parts--;
    }
    if (open.length === 0) {
      // a copy, for the next def goes to the same place
      yield Uint8Array.from(out.subarray(0, size));
      size = 0;
    }
  }
  if (open.length > 0) fail("end");
}

// the bytes of the book, as Write.book gives them
export const getLongBook = (short: Uint8Array): Uint8Array => Buffer.concat([NO_DEFS, ...getDefBytes(short)]);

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
