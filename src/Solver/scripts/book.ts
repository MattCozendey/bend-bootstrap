// Writes the bytes of the whole book of a .bendtt file, as the Lean writer of
// src/Shared/DataForm.lean writes them, in seconds where the Lean script takes minutes. It is
// for the development loop only: the Lean writer is the reference, and no measurement that
// TODO.md keeps comes from a book of this file.
//
//   bun src/Solver/scripts/book.ts prog.bendtt prog.book
//
// The host of a session writes its compute books with getBook (computehost.ts).
//
// The grammar is the one of the kernel's parser (Term.parse of bend/bend2/bendtt.lean).

// Imports
import { readFileSync, writeFileSync } from "node:fs";

// Types
// the bytes of a part of a book: one byte, or parts in their order
type Out = number | readonly Out[];
// the names of the bound variables, the innermost first
type Vars = { readonly name: string; readonly rest: Vars } | undefined;
// what a parser gives: what it wrote, and the position after what it read
type Got<A> = { readonly got: A; readonly at: number };
type Parser<A> = (text: Uint8Array, at: number, vars: Vars) => Got<A>;

// Constants
const [BENDTT_PATH = "", BOOK_PATH = ""] = process.argv.slice(2);
const ENCODER = new TextEncoder();
const DECODER = new TextDecoder();
const HASH = 35;
const NEWLINE = 10;

// Functions
const getToken = (tag: number, arg = 0): Out => [tag, arg];

const getName = (name: string): Out => [getToken(5), [...ENCODER.encode(name)].reverse().map((b) => getToken(6, b))];

const getNat = (n: number): Out => [getToken(3), Array.from({ length: n }, () => getToken(4))];

const getNames = (names: readonly string[]): Out => [
  getToken(7),
  [...names].reverse().map((name) => [getName(name), getToken(8)]),
];

const isSpace = (byte: number): boolean => byte === 32 || (byte >= 9 && byte <= 13);

const isNameByte = (byte: number): boolean =>
  (byte >= 48 && byte <= 57) || (byte >= 65 && byte <= 90) || (byte >= 97 && byte <= 122) || byte === 95 || byte === 46;

// the first position at or after at that is not a space and not in a comment
const getGap = (text: Uint8Array, at: number): number => {
  const byte = text[at];
  if (byte === undefined) return at;
  if (byte === HASH) return getGap(text, text.indexOf(NEWLINE, at) === -1 ? text.length : text.indexOf(NEWLINE, at));
  return isSpace(byte) ? getGap(text, at + 1) : at;
};

const hasWord = (text: Uint8Array, at: number, word: Uint8Array): boolean =>
  word.every((byte, j) => text[at + j] === byte);

// the position after the word when it comes next, else undefined
const tryWord = (text: Uint8Array, at: number, word: string): number | undefined => {
  const start = getGap(text, at);
  const bytes = ENCODER.encode(word);
  return hasWord(text, start, bytes) ? start + bytes.length : undefined;
};

const getAfter = (text: Uint8Array, at: number, word: string): number => {
  const after = tryWord(text, at, word);
  if (after === undefined) {
    throw new Error(`expected '${word}' at '${DECODER.decode(text.subarray(at, at + 40))}'`);
  }
  return after;
};

const getNameEnd = (text: Uint8Array, at: number): number =>
  isNameByte(text[at] ?? 0) ? getNameEnd(text, at + 1) : at;

const getNameAt = (text: Uint8Array, at: number): Got<string> => {
  const start = getGap(text, at);
  const end = getNameEnd(text, start);
  if (end === start) throw new Error(`expected a name at '${DECODER.decode(text.subarray(at, at + 40))}'`);
  return { got: DECODER.decode(text.subarray(start, end)), at: end };
};

// a label: a name, or (); as a key, .k or ()
const getLabel = (text: Uint8Array, at: number, isKey: boolean): Got<string> => {
  const unit = tryWord(text, at, "()");
  if (unit !== undefined) return { got: "()", at: unit };
  return getNameAt(text, isKey ? getAfter(text, at, ".") : at);
};

const getQuan = (text: Uint8Array, at: number): Got<Out> => {
  const dead = tryWord(text, at, "-");
  if (dead !== undefined) return { got: getToken(0), at: dead };
  const many = tryWord(text, at, "+");
  return many !== undefined ? { got: getToken(2), at: many } : { got: getToken(1), at };
};

const isLinear = (quan: Out): boolean => Array.isArray(quan) && quan[0] === 1;

const getIndex = (vars: Vars, name: string, i = 0): number | undefined =>
  vars === undefined ? undefined : vars.name === name ? i : getIndex(vars.rest, name, i + 1);

const getBind = (text: Uint8Array, at: number, vars: Vars, tag: number): Got<Out> => {
  const quan = getQuan(text, at);
  const name = getNameAt(text, quan.at);
  const domain = getTerm(text, getAfter(text, name.at, ":"), vars);
  const body = getTerm(text, getAfter(text, domain.at, "->"), { name: name.got, rest: vars });
  return { got: [quan.got, domain.got, body.got, getToken(tag)], at: body.at };
};

const getMatch: Parser<Out> = (text, at, vars) => {
  const none = tryWord(text, at, "}");
  if (none !== undefined) return { got: getToken(29), at: none };
  const pair = tryWord(text, at, "(,)");
  if (pair !== undefined) {
    const hit = getTerm(text, getAfter(text, pair, ":"), vars);
    return { got: [hit.got, getToken(25)], at: getAfter(text, hit.at, "}") };
  }
  const label = getLabel(text, at, true);
  const hit = getTerm(text, getAfter(text, label.at, ":"), vars);
  const miss = getTerm(text, getAfter(text, hit.at, ";"), vars);
  return { got: [getName(label.got), hit.got, miss.got, getToken(28)], at: getAfter(text, miss.at, "}") };
};

const getLam: Parser<Out> = (text, at, vars) => {
  const brace = tryWord(text, at, "{");
  if (brace !== undefined) return getMatch(text, brace, vars);
  const quan = getQuan(text, at);
  const name = getNameAt(text, quan.at);
  const body = getTerm(text, getAfter(text, name.at, "=>"), { name: name.got, rest: vars });
  return { got: [quan.got, body.got, getToken(21)], at: body.at };
};

const getBrace: Parser<Out> = (text, at, vars) => {
  const rfl = tryWord(text, at, "==");
  if (rfl !== undefined) return { got: getToken(31), at: getAfter(text, rfl, "}") };
  const left = getTerm(text, at, vars);
  const equal = tryWord(text, left.at, "==");
  if (equal !== undefined) {
    const right = getTerm(text, equal, vars);
    const type = getTerm(text, getAfter(text, right.at, ":"), vars);
    return { got: [left.got, right.got, type.got, getToken(30)], at: getAfter(text, type.at, "}") };
  }
  const type = getTerm(text, getAfter(text, left.at, ":"), vars);
  return { got: [left.got, type.got, getToken(16)], at: getAfter(text, type.at, "}") };
};

const getTyp: Parser<Out> = (text, at, vars) => {
  const open = tryWord(text, at, "(");
  if (open !== undefined) {
    const quan = getTerm(text, open, vars);
    return { got: [quan.got, getToken(18)], at: getAfter(text, quan.at, ")") };
  }
  const two = tryWord(text, at, "2");
  return two !== undefined
    ? { got: [getName("Q2"), getToken(27), getToken(18)], at: two }
    : { got: [getName("Q1"), getToken(27), getToken(18)], at: getAfter(text, at, "1") };
};

const getLet: Parser<Out> = (text, at, vars) => {
  const quan = getQuan(text, at);
  const name = getNameAt(text, quan.at);
  const value = getTerm(text, getAfter(text, name.at, "="), vars);
  const body = getTerm(text, getAfter(text, value.at, ";"), { name: name.got, rest: vars });
  return { got: [quan.got, value.got, body.got, getToken(17)], at: body.at };
};

// the arguments of a call of the function fun, up to the ")"
const getArgs = (text: Uint8Array, at: number, vars: Vars, fun: Out): Got<Out> => {
  const close = tryWord(text, at, ")");
  if (close !== undefined) return { got: fun, at: close };
  const quan = getQuan(text, at);
  const arg = getTerm(text, quan.at, vars);
  return getArgs(text, arg.at, vars, [quan.got, fun, arg.got, getToken(22)]);
};

// the rest of a parenthesis (isTop), or of a tuple after a ","
const getTuple = (text: Uint8Array, at: number, vars: Vars, isTop: boolean): Got<Out> => {
  const quan = getQuan(text, at);
  const first = getTerm(text, quan.at, vars);
  const comma = tryWord(text, first.at, ",");
  if (comma !== undefined) {
    const second = getTuple(text, comma, vars, false);
    return { got: [quan.got, first.got, second.got, getToken(24)], at: second.at };
  }
  if (!isLinear(quan.got)) throw new Error("expected a pair after a quantity mark");
  if (!isTop) return { got: first.got, at: getAfter(text, first.at, ")") };
  const min = tryWord(text, first.at, "<&>");
  if (min !== undefined) {
    const second = getTerm(text, min, vars);
    return { got: [first.got, second.got, getToken(19)], at: getAfter(text, second.at, ")") };
  }
  return getArgs(text, first.at, vars, first.got);
};

const getParen: Parser<Out> = (text, at, vars) => {
  const unit = tryWord(text, at, ")");
  return unit !== undefined ? { got: [getName("()"), getToken(27)], at: unit } : getTuple(text, at, vars, true);
};

const getEnum = (text: Uint8Array, at: number, names: readonly string[]): Got<Out> => {
  const close = tryWord(text, at, ">");
  if (close !== undefined) return { got: [getNames(names), getToken(26)], at: close };
  const label = getLabel(text, at, false);
  return getEnum(text, tryWord(text, label.at, ",") ?? label.at, [...names, label.got]);
};

const getRewrite: Parser<Out> = (text, at, vars) => {
  const proof = getTerm(text, at, vars);
  const value = getNameAt(text, getAfter(text, proof.at, ":"));
  const evidence = getNameAt(text, getAfter(text, value.at, ","));
  const motive = getTerm(text, getAfter(text, evidence.at, "=>"), {
    name: evidence.got,
    rest: { name: value.got, rest: vars },
  });
  const body = getTerm(text, getAfter(text, motive.at, ";"), vars);
  return { got: [proof.got, motive.got, body.got, getToken(32)], at: body.at };
};

const getVarOrRef: Parser<Out> = (text, at, vars) => {
  const name = getNameAt(text, at);
  const index = getIndex(vars, name.got);
  return {
    got: index === undefined ? [getName(name.got), getToken(15)] : [getNat(index), getToken(14)],
    at: name.at,
  };
};

const getTerm: Parser<Out> = (text, at, vars) => {
  const all = tryWord(text, at, "∀");
  if (all !== undefined) return getBind(text, all, vars, 20);
  const sig = tryWord(text, at, "Σ");
  if (sig !== undefined) return getBind(text, sig, vars, 23);
  const lam = tryWord(text, at, "λ");
  if (lam !== undefined) return getLam(text, lam, vars);
  const start = getGap(text, at);
  const mark = String.fromCharCode(text[start] ?? 32);
  if (mark === "{") return getBrace(text, start + 1, vars);
  if (mark === "*") return getTyp(text, start + 1, vars);
  if (mark === "!") return getLet(text, start + 1, vars);
  if (mark === "(") return getParen(text, start + 1, vars);
  if (mark === "<") return getEnum(text, start + 1, []);
  if (mark === "%") return getRewrite(text, start + 1, vars);
  if (mark === ".") {
    const label = getLabel(text, start, true);
    return { got: [getName(label.got), getToken(27)], at: label.at };
  }
  return getVarOrRef(text, start, vars);
};

// the def at the position at, and the position after it
const getDef = (text: Uint8Array, at: number): Got<Out> => {
  const first = getNameAt(text, at);
  const isOpaque = first.got === "opaque" && text[getGap(text, first.at)] !== 58;
  const name = isOpaque ? getNameAt(text, first.at) : first;
  const type = getTerm(text, getAfter(text, name.at, ":"), undefined);
  const body = getTerm(text, getAfter(text, type.at, "="), undefined);
  return {
    got: [getName(name.got), type.got, body.got, getToken(isOpaque ? 10 : 9), getToken(13)],
    at: body.at,
  };
};

// the defs of the text, the first one first. It is a loop, and it changes its two variables:
// a book has more defs than the stack has frames
const getDefs = (text: Uint8Array): readonly Out[] => {
  const defs: Out[] = [];
  let at = getGap(text, 0);
  while (at < text.length) {
    const def = getDef(text, at);
    defs.push(def.got);
    at = getGap(text, def.at);
  }
  return defs;
};

export const getBook = (text: Uint8Array): Uint8Array => {
  // unknown: the type of a flat of parts in parts is too deep for the type checker
  const parts: unknown[] = [getToken(11), [...getDefs(text)].reverse().map((def) => [def, getToken(12)])];
  return Uint8Array.from(parts.flat(Infinity) as number[]);
};

// Side effects
if (import.meta.main) writeFileSync(BOOK_PATH, getBook(readFileSync(BENDTT_PATH)));
