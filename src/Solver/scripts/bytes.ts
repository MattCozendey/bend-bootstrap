// The bytes of a book (write, src/Shared/DataForm.lean) from the text of its .bendtt file, for the host
// (host.ts), and their compact form (compact.ts), which it sends to the solver while a thread of it still writes them.
// The kernel's parser takes longer for the same, and the solver does not wait for it: Judge.lean parses the book
// meanwhile, and compares each of the compact bytes with those that it makes. So an error here can only cost a yes.
//
// This file has mutation for speed: our own book has 300 MB of bytes.

// imports

import { closeSync, openSync, readFileSync, writeFileSync, writeSync } from "node:fs";
import { getPacker } from "./compact.ts";

// types

// book: the text. bytes, plain, names: the files to write: the compact bytes, the bytes, and a name a line in the order of
// getOrder. written: two numbers, how many bytes the compact file has, and one of STATES
export type Writing = { readonly book: string; readonly bytes: string; readonly plain: string; readonly names: string; readonly written: SharedArrayBuffer };

// where the reader is in the text, from at to end, and what it wrote: the first size of bytes. most: the greatest size
// from which it went back. binders: the place and the length of each name that is bound here, the nearest one last
type Place = { readonly text: Buffer; at: number; end: number; bytes: Uint8Array; size: number; most: number; readonly binders: number[] };

// constants

const UNIT = 2;
const STATES = { writes: 0, done: 1, failed: 2 };
const WAIT_MS = 1000;
// room for the bytes of the defs between two blank lines, as long as they need no more, and how many bytes go to the file at once
const PART_BYTES = 2 ** 28;
const TURN_BYTES = 2 ** 19;
// room for the bytes of a text in memory: our own book has 2 bytes for each one of its text
const [LEAST_ROOM, ROOM_OF_BYTE] = [2 ** 16, 8];

// the tokens of DataForm.lean. A quantity is its own token: 0, 1 or 2
const TOKEN = {
  ...{ zero: 3, succ: 4, word: 5, letter: 6, nil: 7, cons: 8, false: 9, true: 10, noDefs: 11, defs: 12, def: 13 },
  ...{ var: 14, ref: 15, ann: 16, let: 17, typ: 18, min: 19, all: 20, lam: 21, app: 22, sig: 23, tup: 24 },
  ...{ prj: 25, enu: 26, lab: 27, mat: 28, efq: 29, eql: 30, rfl: 31, rwt: 32 },
} as const;

// the bytes of the text
const CODE = {
  ...{ tab: 9, newLine: 10, return: 13, space: 32, bang: 33, hash: 35, percent: 37, ampersand: 38, open: 40, close: 41 },
  ...{ star: 42, plus: 43, comma: 44, minus: 45, dot: 46, one: 49, two: 50, colon: 58, semicolon: 59, less: 60 },
  ...{ equal: 61, more: 62, openBrace: 123, closeBrace: 125 },
  // Σ is greek and sigma, λ is greek and lambda
  ...{ greek: 0xce, sigma: 0xa3, lambda: 0xbb },
} as const;
const ALL = Buffer.from("∀");
const IS_NAME = Uint8Array.from({ length: 256 }, (_, code) => (/[\w.]/.test(String.fromCharCode(code)) ? 1 : 0));

// functions

// the names of the defs of the text, each one after those that it names, but for a circle. names: the same in the order of the
// text, which is the answer when a def does not begin after a blank line
const getOrder = (text: string, names: readonly string[]): readonly string[] => {
  const heads = Array.from(text.matchAll(/(?:^|\n\n)(?:opaque )?([\w.]+) ?:/g));
  if (heads.length !== names.length) return names;
  const places = new Map(heads.map(([, name = ""], i) => [name, i]));
  const refs = heads.map(({ index }, i) => {
    const words = text.slice(index, heads[i + 1]?.index).matchAll(/(?<![\w.])\w[\w.]*/g);
    return [...new Set(Array.from(words, ([word]) => places.get(word)))].filter((place) => place !== undefined);
  });
  const seen = new Uint8Array(heads.length);
  const order: string[] = [];
  for (let i = heads.length - 1; i >= 0; i--) {
    // the defs that wait for one that they name, and how many of their names are done
    const stack: { readonly place: number; next: number }[] = seen[i] === 1 ? [] : [{ place: i, next: 0 }];
    seen[i] = 1;
    for (let top = stack.at(-1); top !== undefined; top = stack.at(-1)) {
      const place = refs[top.place]?.[top.next++];
      if (place === undefined) {
        order.push(names[top.place] ?? "");
        stack.pop();
      } else if (seen[place] !== 1) {
        seen[place] = 1;
        stack.push({ place, next: 0 });
      }
    }
  }
  return order;
};

const fail = ({ text, at }: Place, expected: string): never => {
  throw Error(`expected ${expected} at '${text.toString("utf8", at, at + 60)}'`);
};

// the next byte that is not of a space or a comment, or 0 at the end
const peek = (p: Place): number => {
  const { text, end } = p;
  let at = p.at;
  for (;;) {
    const code = at < end ? (text[at] ?? 0) : 0;
    if (code === CODE.space || (code >= CODE.tab && code <= CODE.return)) at++;
    else if (code === CODE.hash) while (at < end && text[at] !== CODE.newLine) at++;
    else {
      p.at = at;
      return code;
    }
  }
};

// takes this byte, and the one just after it when there is a second one
const eat = (p: Place, first: number, second?: number): void => {
  if (peek(p) !== first || (second !== undefined && p.text[p.at + 1] !== second)) fail(p, String.fromCharCode(first, second ?? CODE.space));
  p.at += second === undefined ? 1 : 2;
};

const write = (p: Place, token: number, letter = 0): void => {
  p.bytes[p.size] = token;
  p.bytes[p.size + 1] = letter;
  p.size += UNIT;
};

// takes a name, which ends where the reader then is, and gives where it begins
const takeName = (p: Place): number => {
  peek(p);
  const from = p.at;
  let at = from;
  while (at < p.end && IS_NAME[p.text[at] ?? 0] === 1) at++;
  if (at === from) fail(p, "a name");
  p.at = at;
  return from;
};

// the name in the text from from to to
const writeName = (p: Place, from: number, to: number): void => {
  write(p, TOKEN.word);
  const { text, bytes } = p;
  let size = p.size;
  for (let i = to - 1; i >= from; i--) {
    bytes[size++] = TOKEN.letter;
    bytes[size++] = text[i] ?? 0;
  }
  p.size = size;
};

const writeWord = (p: Place, name: string): void => {
  write(p, TOKEN.word);
  for (let i = name.length - 1; i >= 0; i--) write(p, TOKEN.letter, name.charCodeAt(i));
};

const isUnit = (p: Place): boolean => peek(p) === CODE.open && p.text[p.at + 1] === CODE.close;

const takeQuan = (p: Place): number => {
  const code = peek(p);
  if (code !== CODE.minus && code !== CODE.plus) return 1;
  p.at++;
  return code === CODE.plus ? 2 : 0;
};

// a label, or the key of a case
const readKey = (p: Place): void => {
  if (isUnit(p)) {
    p.at += 2;
    return writeWord(p, "()");
  }
  eat(p, CODE.dot);
  writeName(p, takeName(p), p.at);
};

// a term below one more name, which begins at from and has so many letters
const readBody = (p: Place, from: number, length: number): void => {
  p.binders.push(from, length);
  readTerm(p);
  p.binders.length -= 2;
};

// after ∀ or Σ
const readBinder = (p: Place, token: number): void => {
  write(p, takeQuan(p));
  const from = takeName(p);
  const length = p.at - from;
  eat(p, CODE.colon);
  readTerm(p);
  eat(p, CODE.minus, CODE.more);
  readBody(p, from, length);
  write(p, token);
};

// after λ{
const readMatch = (p: Place): void => {
  const code = peek(p);
  if (code === CODE.closeBrace) {
    p.at++;
    return write(p, TOKEN.efq);
  }
  const isPair = code === CODE.open && p.text[p.at + 1] === CODE.comma && p.text[p.at + 2] === CODE.close;
  if (isPair) p.at += 3;
  else readKey(p);
  eat(p, CODE.colon);
  readTerm(p);
  if (!isPair) {
    eat(p, CODE.semicolon);
    readTerm(p);
  }
  eat(p, CODE.closeBrace);
  write(p, isPair ? TOKEN.prj : TOKEN.mat);
};

// after λ
const readLambda = (p: Place): void => {
  if (peek(p) === CODE.openBrace) {
    p.at++;
    return readMatch(p);
  }
  write(p, takeQuan(p));
  const from = takeName(p);
  const length = p.at - from;
  eat(p, CODE.equal, CODE.more);
  readBody(p, from, length);
  write(p, TOKEN.lam);
};

// takes == when it comes next
const takeEqual = (p: Place): boolean => {
  const isEqual = peek(p) === CODE.equal && p.text[p.at + 1] === CODE.equal;
  if (isEqual) p.at += 2;
  return isEqual;
};

// after {
const readBrace = (p: Place): void => {
  if (takeEqual(p)) {
    eat(p, CODE.closeBrace);
    return write(p, TOKEN.rfl);
  }
  readTerm(p);
  const isEql = takeEqual(p);
  if (isEql) readTerm(p);
  eat(p, CODE.colon);
  readTerm(p);
  eat(p, CODE.closeBrace);
  write(p, isEql ? TOKEN.eql : TOKEN.ann);
};

// the arguments of the function whose bytes begin at start. Each App has its quantity before its function, so
// they all stand before the function, that of the last one first
const readArguments = (p: Place, start: number): void => {
  const quans: number[] = [];
  while (peek(p) !== CODE.close) {
    quans.push(takeQuan(p));
    readTerm(p);
    write(p, TOKEN.app);
  }
  const room = UNIT * quans.length;
  const end = p.size + room;
  p.bytes.copyWithin(start + room, start, p.size);
  p.size = start;
  for (const quan of quans.reverse()) write(p, quan);
  p.size = end;
};

// after ( or, when it is not isTop, after the comma of a pair
const readParen = (p: Place, isTop: boolean): void => {
  const start = p.size;
  const quan = takeQuan(p);
  write(p, quan);
  readTerm(p);
  if (peek(p) === CODE.comma) {
    p.at++;
    readParen(p, false);
    return write(p, TOKEN.tup);
  }
  if (quan !== 1) fail(p, "a pair after a quantity mark");
  // no pair, so the quantity goes
  p.bytes.copyWithin(start, start + UNIT, p.size);
  p.most = Math.max(p.most, p.size);
  p.size -= UNIT;
  if (isTop && peek(p) === CODE.less && p.text[p.at + 1] === CODE.ampersand) {
    p.at += 2;
    eat(p, CODE.more);
    readTerm(p);
    write(p, TOKEN.min);
  } else if (isTop) readArguments(p, start);
  eat(p, CODE.close);
};

// after <
const readEnum = (p: Place): void => {
  const labels: string[] = [];
  while (peek(p) !== CODE.more) {
    const isBare = isUnit(p);
    if (isBare) p.at += 2;
    labels.push(isBare ? "()" : p.text.toString("latin1", takeName(p), p.at));
    if (peek(p) === CODE.comma) p.at++;
  }
  p.at++;
  write(p, TOKEN.nil);
  for (const label of labels.reverse()) {
    writeWord(p, label);
    write(p, TOKEN.cons);
  }
  write(p, TOKEN.enu);
};

// after %
const readRewrite = (p: Place): void => {
  readTerm(p);
  eat(p, CODE.colon);
  const outer = takeName(p);
  const length = p.at - outer;
  eat(p, CODE.comma);
  const inner = takeName(p);
  p.binders.push(outer, length);
  const size = p.at - inner;
  eat(p, CODE.equal, CODE.more);
  readBody(p, inner, size);
  p.binders.length -= 2;
  eat(p, CODE.semicolon);
  readTerm(p);
  write(p, TOKEN.rwt);
};

// after !
const readLet = (p: Place): void => {
  write(p, takeQuan(p));
  const from = takeName(p);
  const length = p.at - from;
  eat(p, CODE.equal);
  readTerm(p);
  eat(p, CODE.semicolon);
  readBody(p, from, length);
  write(p, TOKEN.let);
};

// after *
const readKind = (p: Place): void => {
  const code = peek(p);
  p.at++;
  if (code === CODE.open) {
    readTerm(p);
    eat(p, CODE.close);
  } else if (code === CODE.one || code === CODE.two) {
    writeWord(p, code === CODE.one ? "Q1" : "Q2");
    write(p, TOKEN.lab);
  } else fail(p, "a kind");
  write(p, TOKEN.typ);
};

// a name that is bound, or that of a def
const readWord = (p: Place): void => {
  const { text, binders } = p;
  const from = takeName(p);
  const length = p.at - from;
  for (let i = binders.length - 2; i >= 0; i -= 2) {
    if (binders[i + 1] !== length) continue;
    const start = binders[i] ?? 0;
    let same = 0;
    while (same < length && text[start + same] === text[from + same]) same++;
    if (same < length) continue;
    write(p, TOKEN.zero);
    for (let j = binders.length - 2; j > i; j -= 2) write(p, TOKEN.succ);
    return write(p, TOKEN.var);
  }
  writeName(p, from, p.at);
  write(p, TOKEN.ref);
};

// Term.parse of the kernel. What this takes and the kernel does not, for example a label twice, is no matter,
// since the kernel's parser reads the same text
const readTerm = (p: Place): void => {
  const code = peek(p);
  if (IS_NAME[code] === 1 && code !== CODE.dot) return readWord(p);
  if (code === CODE.dot) {
    readKey(p);
    return write(p, TOKEN.lab);
  }
  if (code === ALL[0] && p.text[p.at + 1] === ALL[1] && p.text[p.at + 2] === ALL[2]) {
    p.at += ALL.length;
    return readBinder(p, TOKEN.all);
  }
  p.at++;
  if (code === CODE.greek && p.text[p.at] === CODE.sigma) {
    p.at++;
    return readBinder(p, TOKEN.sig);
  }
  if (code === CODE.greek && p.text[p.at] === CODE.lambda) {
    p.at++;
    return readLambda(p);
  }
  if (code === CODE.open) {
    if (peek(p) !== CODE.close) return readParen(p, true);
    p.at++;
    writeWord(p, "()");
    return write(p, TOKEN.lab);
  }
  if (code === CODE.less) return readEnum(p);
  if (code === CODE.openBrace) return readBrace(p);
  if (code === CODE.percent) return readRewrite(p);
  if (code === CODE.bang) return readLet(p);
  if (code === CODE.star) return readKind(p);
  fail(p, "a term before this,");
};

// the defs of the text from from to end, in its order: the name of each one, and where its bytes end
const readDefs = (p: Place, from: number, end: number): readonly (readonly [string, number])[] => {
  Object.assign(p, { at: from, end, size: 0, most: 0 });
  p.binders.length = 0;
  const defs: (readonly [string, number])[] = [];
  while (peek(p) !== 0) {
    const first = p.text.toString("latin1", takeName(p), p.at);
    const isOpaque = first === "opaque" && peek(p) !== CODE.colon;
    const name = isOpaque ? p.text.toString("latin1", takeName(p), p.at) : first;
    writeWord(p, name);
    eat(p, CODE.colon);
    readTerm(p);
    eat(p, CODE.equal);
    readTerm(p);
    write(p, isOpaque ? TOKEN.true : TOKEN.false);
    write(p, TOKEN.def);
    write(p, TOKEN.defs);
    defs.push([name, p.size]);
  }
  const most = Math.max(p.most, p.size);
  if (most <= p.bytes.length) return defs;
  // what had no room is lost, but it was counted
  p.bytes = new Uint8Array(most);
  return readDefs(p, from, end);
};

// writes the three files. The last def comes first in the bytes, so the parts of the text come from its end on. A
// part begins after a blank line; when it is no list of defs, that line was in a def, and the part begins earlier
const writeFiles = ({ book, bytes, plain, names }: Writing, tell: (size: number) => void): void => {
  const text = readFileSync(book);
  const p: Place = { text, at: 0, end: 0, bytes: new Uint8Array(PART_BYTES), size: 0, most: 0, binders: [] };
  const { see, pack } = getPacker();
  // each def, in the order of the bytes, for pack once see had them all
  const kept: Uint8Array[] = [];
  const found: string[] = [];
  // a file and the bytes that wait for it
  const getOut = (path: string, onFlush: (size: number) => void): { readonly send: (part: Uint8Array) => void; readonly close: () => void } => {
    const file = openSync(path, "w");
    const held = Buffer.alloc(TURN_BYTES);
    let count = 0;
    const flush = (more: Uint8Array): void => {
      for (const part of [held.subarray(0, count), more]) for (let at = 0; at < part.length; ) at += writeSync(file, part, at);
      onFlush(count + more.length);
      count = 0;
    };
    return {
      send: (part) => {
        if (count + part.length > held.length) return flush(part);
        held.set(part, count);
        count += part.length;
      },
      close: () => {
        flush(new Uint8Array());
        closeSync(file);
      },
    };
  };
  const [packed, plainOut] = [getOut(bytes, tell), getOut(plain, () => undefined)];
  const first = Uint8Array.of(TOKEN.noDefs, 0);
  packed.send(first.subarray(0, 1));
  plainOut.send(first);
  for (let end = text.length, from = end; end > 0; ) {
    // the blank line before the one that ends just before from
    const line = from < 3 ? -1 : text.lastIndexOf("\n\n", from - 3);
    from = line < 0 ? 0 : line + 2;
    try {
      const defs = readDefs(p, from, end);
      for (let i = defs.length - 1; i >= 0; i--) {
        found.push(defs[i]?.[0] ?? "");
        const def = p.bytes.subarray(defs[i - 1]?.[1] ?? 0, defs[i]?.[1]);
        plainOut.send(def);
        see(def);
        kept.push(def.slice());
      }
      end = from;
    } catch (error) {
      if (from === 0) throw error;
    }
  }
  plainOut.close();
  for (const def of kept) packed.send(pack(def));
  packed.close();
  writeFileSync(names, getOrder(text.toString("latin1"), found.reverse()).map((name) => `${name}\n`).join(""));
};

// each def of the text, with its bytes, in the order of the text
export const getDefs = (text: Buffer): readonly { readonly name: string; readonly bytes: Uint8Array }[] => {
  const p: Place = { text, at: 0, end: 0, bytes: new Uint8Array(LEAST_ROOM + ROOM_OF_BYTE * text.length), size: 0, most: 0, binders: [] };
  const defs = readDefs(p, 0, text.length);
  return defs.map(([name, end], i) => ({ name, bytes: p.bytes.subarray(defs[i - 1]?.[1] ?? 0, end) }));
};

// the bytes of a book with these defs. The last one comes first
export const getBook = (defs: readonly { readonly bytes: Uint8Array }[]): Uint8Array =>
  Buffer.concat([Uint8Array.of(TOKEN.noDefs, 0), ...defs.map(({ bytes }) => bytes).reverse()]);

// writes the files, and tells in written how far it is
export const writeBook = (writing: Writing): void => {
  const state = new Int32Array(writing.written);
  const end = (one: number): void => {
    Atomics.store(state, 1, one);
    Atomics.notify(state, 0);
  };
  try {
    writeFiles(writing, (size) => {
      Atomics.add(state, 0, size);
      Atomics.notify(state, 0);
    });
    end(STATES.done);
  } catch (error) {
    console.error(`the text of the book: ${error}`);
    end(STATES.failed);
  }
};

// how many bytes the file has, once it has as many as wanted, or is whole
export const getWritten = (written: SharedArrayBuffer, wanted: number): number => {
  const state = new Int32Array(written);
  for (;;) {
    // in this order: once it is whole, the count is the last one
    const now = Atomics.load(state, 1);
    const size = Atomics.load(state, 0);
    if (now === STATES.failed) throw Error("the bytes of the book are not whole");
    if (size >= wanted || now === STATES.done) return size;
    Atomics.wait(state, 0, size, WAIT_MS);
  }
};
