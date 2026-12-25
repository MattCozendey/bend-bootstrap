// Writes the bytes of the whole book of a .bendtt file, as the Lean writer of
// src/Shared/DataForm.lean writes them, in seconds where the Lean script takes minutes. It is
// for the development loop only: the Lean writer is the reference, and no measurement that
// TODO.md keeps comes from a book of this file.
//
//   bun src/Solver/scripts/book.ts prog.bendtt prog.book
//
// The grammar is the one of the kernel's parser (Term.parse of bend/bend2/bendtt.lean). For speed the
// parser writes the bytes as it reads, in one array: our own book has 125 MB of text.

// Imports
import { closeSync, openSync, readFileSync, writeSync } from "node:fs";

// Constants
const HASH = 35;
const NEWLINE = 10;
const ENCODER = new TextEncoder();
const [ALL, SIG, LAM] = [ENCODER.encode("∀"), ENCODER.encode("Σ"), ENCODER.encode("λ")];
const [ARROW, BIND, EQUAL, UNIT, MIN, PAIR] = [
  ENCODER.encode("->"),
  ENCODER.encode("=>"),
  ENCODER.encode("=="),
  ENCODER.encode("()"),
  ENCODER.encode("<&>"),
  ENCODER.encode("(,)"),
];
// for each byte whether a name can have it
const IS_NAME = Uint8Array.from({ length: 256 }, (_, byte) =>
  /[0-9A-Za-z_.]/.test(String.fromCharCode(byte)) && byte < 128 ? 1 : 0);
// how many bytes go to the file at once
const PIECE = 1 << 26;

// State: the text and the place in it, the names of the bound variables, the innermost last, and
// what was written
let text = Buffer.alloc(0);
let at = 0;
let vars: string[] = [];
let out = new Uint8Array(1 << 20);
let size = 0;
// the tokens of each name that was written
const names = new Map<string, Uint8Array>();

// Functions
const reserve = (room: number): void => {
  if (size + room <= out.length) return;
  const more = new Uint8Array(Math.max(out.length * 2, size + room));
  more.set(out.subarray(0, size));
  out = more;
};

const put = (tag: number, arg = 0): void => {
  if (size + 2 > out.length) reserve(2);
  out[size] = tag;
  out[size + 1] = arg;
  size += 2;
};

const getNameTokens = (name: string): Uint8Array => {
  const known = names.get(name);
  if (known !== undefined) return known;
  const tokens = Uint8Array.from([5, 0, ...[...ENCODER.encode(name)].reverse().flatMap((byte) => [6, byte])]);
  names.set(name, tokens);
  return tokens;
};

const putName = (name: string): void => {
  const tokens = getNameTokens(name);
  reserve(tokens.length);
  out.set(tokens, size);
  size += tokens.length;
};

const putNat = (n: number): void => {
  put(3);
  for (let i = 0; i < n; i++) put(4);
};

// goes over spaces and comments, and gives the next byte
const getNext = (): number => {
  for (;;) {
    const byte = text[at] ?? 0;
    if (byte === HASH) {
      const end = text.indexOf(NEWLINE, at);
      at = end === -1 ? text.length : end;
    } else if (byte === 32 || (byte >= 9 && byte <= 13)) at++;
    else return byte;
  }
};

// whether the word comes next, and then goes over it
const takesWord = (word: Uint8Array): boolean => {
  getNext();
  for (let i = 0; i < word.length; i++) if (text[at + i] !== word[i]) return false;
  at += word.length;
  return true;
};

const takes = (mark: string): boolean => {
  if (getNext() !== mark.charCodeAt(0)) return false;
  at++;
  return true;
};

const fail = (what: string): never => {
  throw Error(`expected ${what} at '${text.toString("utf8", at, at + 40)}'`);
};

const expect = (mark: string): void => {
  if (!takes(mark)) fail(`'${mark}'`);
};

const expectWord = (word: Uint8Array): void => {
  if (!takesWord(word)) fail(`'${new TextDecoder().decode(word)}'`);
};

const readName = (): string => {
  getNext();
  const start = at;
  while (IS_NAME[text[at] ?? 0] === 1) at++;
  return at === start ? fail("a name") : text.toString("latin1", start, at);
};

// a label: a name, or (); as a key, .k or ()
const readLabel = (isKey: boolean): string => {
  if (takesWord(UNIT)) return "()";
  if (isKey) expect(".");
  return readName();
};

// the tag of a quantity
const readQuan = (): number => (takes("-") ? 0 : takes("+") ? 2 : 1);

// a term under one more variable
const writeUnder = (name: string): void => {
  vars.push(name);
  writeTerm();
  vars.pop();
};

const writeBind = (tag: number): void => {
  put(readQuan());
  const name = readName();
  expect(":");
  writeTerm();
  expectWord(ARROW);
  writeUnder(name);
  put(tag);
};

const writeMatch = (): void => {
  if (takes("}")) return put(29);
  if (takesWord(PAIR)) {
    expect(":");
    writeTerm();
    put(25);
  } else {
    putName(readLabel(true));
    expect(":");
    writeTerm();
    expect(";");
    writeTerm();
    put(28);
  }
  expect("}");
};

const writeLam = (): void => {
  if (takes("{")) return writeMatch();
  put(readQuan());
  const name = readName();
  expectWord(BIND);
  writeUnder(name);
  put(21);
};

const writeBrace = (): void => {
  if (takesWord(EQUAL)) put(31);
  else {
    writeTerm();
    if (takesWord(EQUAL)) {
      writeTerm();
      expect(":");
      writeTerm();
      put(30);
    } else {
      expect(":");
      writeTerm();
      put(16);
    }
  }
  expect("}");
};

const writeTyp = (): void => {
  if (takes("(")) {
    writeTerm();
    expect(")");
  } else {
    const isTwo = takes("2");
    if (!isTwo) expect("1");
    putName(isTwo ? "Q2" : "Q1");
    put(27);
  }
  put(18);
};

const writeLet = (): void => {
  put(readQuan());
  const name = readName();
  expect("=");
  writeTerm();
  expect(";");
  writeUnder(name);
  put(17);
};

// the arguments of the function that was written from start on. The quantities of all of them come
// before it, the last one first
const writeArgs = (start: number): void => {
  const quans: number[] = [];
  while (!takes(")")) {
    quans.push(readQuan());
    writeTerm();
    put(22);
  }
  const room = 2 * quans.length;
  reserve(room);
  out.copyWithin(start + room, start, size);
  quans.forEach((quan, i) => {
    out[start + room - 2 * i - 2] = quan;
    out[start + room - 2 * i - 1] = 0;
  });
  size += room;
};

// the rest of a tuple after a ","
const writeTuple = (): void => {
  const start = size;
  const quan = readQuan();
  put(quan);
  writeTerm();
  if (takes(",")) {
    writeTuple();
    return put(24);
  }
  if (quan !== 1) fail("a pair after a quantity mark");
  expect(")");
  out.copyWithin(start, start + 2, size);
  size -= 2;
};

const writeParen = (): void => {
  if (takes(")")) {
    putName("()");
    return put(27);
  }
  const start = size;
  const quan = readQuan();
  writeTerm();
  if (takes(",")) {
    reserve(2);
    out.copyWithin(start + 2, start, size);
    out[start] = quan;
    out[start + 1] = 0;
    size += 2;
    writeTuple();
    return put(24);
  }
  if (quan !== 1) fail("a pair after a quantity mark");
  if (takesWord(MIN)) {
    writeTerm();
    expect(")");
    return put(19);
  }
  writeArgs(start);
};

const writeEnum = (): void => {
  const labels: string[] = [];
  while (!takes(">")) {
    labels.push(readLabel(false));
    takes(",");
  }
  put(7);
  labels.reverse().forEach((label) => {
    putName(label);
    put(8);
  });
  put(26);
};

const writeRewrite = (): void => {
  writeTerm();
  expect(":");
  const value = readName();
  expect(",");
  const evidence = readName();
  expectWord(BIND);
  vars.push(value);
  writeUnder(evidence);
  vars.pop();
  expect(";");
  writeTerm();
  put(32);
};

const writeVarOrRef = (): void => {
  const name = readName();
  const place = vars.lastIndexOf(name);
  if (place === -1) {
    putName(name);
    put(15);
  } else {
    putNat(vars.length - 1 - place);
    put(14);
  }
};

const writeTerm = (): void => {
  const byte = getNext();
  if (byte >= 128) {
    if (takesWord(LAM)) return writeLam();
    if (takesWord(ALL)) return writeBind(20);
    if (takesWord(SIG)) return writeBind(23);
  }
  if (byte === 46) {
    putName(readLabel(true));
    return put(27);
  }
  if (IS_NAME[byte] === 1) return writeVarOrRef();
  at++;
  if (byte === 40) return writeParen();
  if (byte === 123) return writeBrace();
  if (byte === 42) return writeTyp();
  if (byte === 33) return writeLet();
  if (byte === 60) return writeEnum();
  if (byte === 37) return writeRewrite();
  at--;
  fail("a term");
};

const writeDef = (): void => {
  const first = readName();
  const isOpaque = first === "opaque" && getNext() !== 58;
  putName(isOpaque ? readName() : first);
  expect(":");
  writeTerm();
  expect("=");
  writeTerm();
  put(isOpaque ? 10 : 9);
  put(13);
  put(12);
};

// the bytes of the book of a text, in pieces: the last def comes first
export const getBook = (source: typeof text): readonly Uint8Array[] => {
  text = source;
  [at, size, vars] = [0, 0, []];
  const starts: number[] = [];
  getNext();
  while (at < text.length) {
    starts.push(size);
    writeDef();
    getNext();
  }
  const ends = [...starts.slice(1), size];
  return [Uint8Array.of(11, 0), ...starts.map((start, i) => out.subarray(start, ends[i])).reverse()];
};

// Side effects
if (import.meta.main) {
  const [source = "", target = ""] = process.argv.slice(2);
  const file = openSync(target, "w");
  const piece = new Uint8Array(PIECE);
  let used = 0;
  const flush = (): void => {
    for (let done = 0; done < used; ) done += writeSync(file, piece, done, used - done);
    used = 0;
  };
  for (const part of getBook(readFileSync(source)))
    for (let from = 0; from < part.length; ) {
      if (used === PIECE) flush();
      const taken = part.subarray(from, from + PIECE - used);
      piece.set(taken, used);
      used += taken.length;
      from += taken.length;
    }
  flush();
  closeSync(file);
}
