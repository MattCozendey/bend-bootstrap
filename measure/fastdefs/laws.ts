// laws.ts: a book (the bytes of src/Book/impl.bend's Book.read) with two defs more: %steps, the work that the compiler
// lets its solver do (src/Compiler/Facts), and %fast, the laws that the compiler may use (src/Compiler/Fast). A source
// can not write these names.
//
//   bun measure/fastdefs/laws.ts BOOK STEPS OUT LAW...

// imports

import { readFileSync, writeFileSync } from "node:fs";

// constants

// the tags of Book.read
const [Q1, NIL, BYTE, FALSE, DEF, CONS] = [1, 5, 6, 9, 13, 12];
const [REF, TUP, EFQ, RFL] = [15, 24, 29, 31];

// functions

const getName = (name: string): number[] => [NIL, 0, ...[...Buffer.from(name, "latin1")].toReversed().flatMap((byte) => [BYTE, byte])];

const getRfl = (): number[] => [RFL, 0];

// Tup{Q1, a, b}
const getTup = (a: number[], b: number[]): number[] => [Q1, 0, ...a, ...b, TUP, 0];

// a Nat as Facts' Term.nat reads it: a pair in a pair is a successor
const getNat = (n: number): number[] => (n === 0 ? getRfl() : getTup(getRfl(), getTup(getNat(n - 1), getRfl())));

// the names as pairs whose first parts are Ref{name} (Facts' Term.laws)
const getLaws = (names: readonly string[]): number[] =>
  names.length === 0 ? getRfl() : getTup([...getName(names[0] ?? ""), REF, 0], getLaws(names.slice(1)));

// a def of the type Efq, put in front of the defs before it
const getDef = (name: string, body: number[]): number[] => [...getName(name), EFQ, 0, ...body, FALSE, 0, DEF, 0, CONS, 0];

// side effects

const [book = "", steps = "0", out = "", ...laws] = process.argv.slice(2);
writeFileSync(out, Buffer.concat([readFileSync(book), Buffer.from([...getDef("%steps", getNat(Number(steps))), ...getDef("%fast", getLaws(laws))])]));
