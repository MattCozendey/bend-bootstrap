// A book of text (tools/compile.ts) as tools/cuts.ts reads it: each def when it is asked for, who uses it, and which defs are
// evidence: no program runs them and no type speaks of them, so another body, or none, changes no meaning.
//
// This file has mutation for speed: our own book has 280 MB of text.

// imports

import { readFileSync } from "node:fs";
import { getBook, getDefs } from "../../src/Solver/scripts/bytes.ts";
import { type Def, type Name, readBook } from "../../src/Solver/scripts/protocol.ts";
import { getUses } from "./terms.ts";

// types

export type Defs = {
  // in the order of the text, where a def comes after those that it uses
  readonly names: readonly Name[];
  readonly has: (name: Name) => boolean;
  readonly get: (name: Name) => Def;
  readonly read: (names: readonly Name[]) => readonly Def[];
  readonly text: Buffer;
};

export type Book = Defs & {
  readonly getUsed: (name: Name) => readonly Name[];
  readonly getUsers: (name: Name) => readonly Name[];
  // what a body, a program or a type can say something of
  readonly meaning: ReadonlySet<Name>;
};

// constants

// how many defs are read at once, and how many stay in memory
const BATCH = 2000;
const KEPT = 20_000;
const BREAK = "\n\n";
const OPAQUE = "opaque ";

// functions

// a name of the book as the source writes it: file:name
export const getSourceName = (name: Name): string =>
  name.replace(/_([0-9a-f]{2})_/g, (_, code: string) => String.fromCharCode(Number.parseInt(code, 16))).replaceAll("__", "_");

// where each def of the text begins, by its name, in the order of the text
const getPlaces = (text: Buffer): ReadonlyMap<Name, readonly [from: number, to: number]> => {
  const places = new Map<Name, readonly [number, number]>();
  for (let from = 0; from < text.length; ) {
    const end = text.indexOf(BREAK, from);
    const to = end < 0 ? text.length : end + BREAK.length;
    const head = text.toString("latin1", from, text.indexOf(" :", from)).trim();
    places.set(head.startsWith(OPAQUE) ? head.slice(OPAQUE.length) : head, [from, to]);
    from = to;
  }
  return places;
};

const isType = ({ type }: Def): boolean => {
  let end = type;
  while (end[0] === "All") end = end[3];
  return end[0] === "Typ";
};

// all that the names rest on, themselves too
export const getClosure = (names: Iterable<Name>, getUsed: (name: Name) => readonly Name[]): ReadonlySet<Name> => {
  const closure = new Set(names);
  // a set gives also what comes in while its items are gone through
  for (const name of closure) for (const use of getUsed(name)) closure.add(use);
  return closure;
};

// the defs of a book, without who uses them
export const getDefsOf = (file: string): Defs => {
  const text = readFileSync(file);
  const places = getPlaces(text);
  const kept = new Map<Name, Def>();
  const read = (names: readonly Name[]): readonly Def[] => readBook(getBook(names.flatMap((name) => getDefs(text.subarray(...places.get(name)!)))));
  const get = (name: Name): Def => {
    const old = kept.get(name);
    if (old !== undefined) return old;
    const def = read([name])[0]!;
    if (kept.size >= KEPT) kept.clear();
    kept.set(name, def);
    return def;
  };
  return { names: [...places.keys()], read, get, has: (name) => places.has(name), text };
};

// running: the names that a program runs. see: each def is given to it once
export const getBookOf = (file: string, running: Iterable<Name>, see: (def: Def) => void): Book => {
  const defs = getDefsOf(file);
  const { names, has } = defs;
  const uses = new Map<Name, readonly Name[]>();
  const users = new Map<Name, Name[]>(names.map((name) => [name, []]));
  const spoken = new Set(running);
  for (let at = 0; at < names.length; at += BATCH)
    for (const def of defs.read(names.slice(at, at + BATCH))) {
      const { name } = def;
      const said = getUses(def.type);
      const own = [...said.union(getUses(def.body))].filter((use) => use !== name && has(use));
      uses.set(name, own);
      for (const use of own) users.get(use)!.push(name);
      if (isType(def)) spoken.add(name);
      for (const use of said) if (has(use)) spoken.add(use);
      see(def);
    }
  const getUsed = (name: Name) => uses.get(name) ?? [];
  return { ...defs, getUsed, getUsers: (name) => users.get(name) ?? [], meaning: getClosure(spoken, getUsed) };
};
