// A session of the solver's program as its hosts use it: the book goes in, and the questions of a batch get pages until no
// page can say more. host.ts (the judge), solve.ts (the client) and the benches of src/Solver/Core/bench share it.

// imports

import { getSnapshot, type Session } from "../../Session/host.ts";
import { getAsk, getBegin, getMore, getOpen, getPage, getProven, getRefusal, type Instance, type Name, type Reaches, readReply, type Row } from "./protocol.ts";

// types

// sends a command, and gives the reply
export type Turn = (command: Uint8Array) => Uint8Array;
// fuel: that of a page. passes: how often the questions are gone through at most
export type Effort = { readonly fuel: number; readonly passes: number };

// constants

export const MOST_FUEL = 2 ** 32 - 1;
// for a book with no holes: a page has the fuel for all work, so more passes come only when a hint asks for more of it
export const EFFORT: Effort = { fuel: MOST_FUEL, passes: 3 };
// how many bytes of the book go in one turn
const PIECE = 2 ** 21;
// a question that many refused defs are under has a hint for each of them, so a page has not too many answers
const LIMITS = { answers: 1024, witnesses: 1, cores: 0, keys: 0 } as const;
// what a page needs besides the units that a hint names: the price of the largest sizes of the core (Pays of
// src/Solver/Core/solver_laws.bend)
const SIZES_FUEL = 2048;

// functions

// sends the bytes of a book. getSize: how many bytes the piece at a place has, 0 after the last one
export const sendBook = (turn: Turn, getPiece: (at: number, size: number) => Uint8Array, holes: readonly Name[]): void => {
  turn(getBegin());
  for (let at = 0, piece = getPiece(at, PIECE); piece.length > 0; at += piece.length, piece = getPiece(at, PIECE)) turn(getMore(piece));
  turn(getOpen(MOST_FUEL, holes));
};

// the state of the session, for others to go on from in their own threads
export const getSharedSnapshot = (session: Session): SharedArrayBuffer => {
  const snapshot = getSnapshot(session);
  const shared = new SharedArrayBuffer(snapshot.length);
  new Uint8Array(shared).set(snapshot);
  return shared;
};

// getRefs: the defs with the names that they have in their types and their bodies, without the bodies of the holes. It is
// called at most once, and only when a refusal is about another def than the one that was asked for
export const getReaches = (getRefs: () => Iterable<readonly [Name, Iterable<Name>, ...unknown[]]>): Reaches => {
  const users = new Map<Name, Name[]>();
  // all that rest on a name
  const restOn = new Map<Name, ReadonlySet<Name>>();
  const getRest = (to: Name): ReadonlySet<Name> => {
    if (restOn.size === 0)
      for (const [name, refs] of getRefs())
        for (const ref of refs) {
          const names = users.get(ref);
          if (names === undefined) users.set(ref, [name]);
          else names.push(name);
        }
    // a set gives also what comes in while its items are gone through
    const rest = new Set([to]);
    for (const one of rest) users.get(one)?.forEach((user) => rest.add(user));
    restOn.set(to, rest);
    return rest;
  };
  return (from, to) => from === to || (restOn.get(to) ?? getRest(to)).has(from);
};

// The last row for each name: is its def proven? A pass has a page for each LIMITS.answers of them. Another one comes as
// long as a question is open and the pass before it spent fuel, with more of it when a hint says so. So when all are found,
// the last pass alone says it of each one
export const getAnswers = <D extends { readonly name: Name }>(turn: Turn, instance: Instance<D>, names: readonly Name[], reaches: Reaches, { fuel, passes }: Effort): readonly Row<D>[] => {
  turn(getAsk(names.map(getProven)));
  const rows: Row<D>[] = [];
  let given = fuel;
  for (let pass = 0; pass < passes; pass++) {
    let [seen, spent] = [0, 0];
    while (seen < names.length) {
      const reply = turn(getPage(given, LIMITS));
      // the only page with no bytes is that of a session that has no book
      if (reply.length === 0) throw Error("the program did not read the book: its bytes are not those of a whole one");
      const page = readReply(reply, instance);
      if (page.rows.length === 0) throw Error("a page has no answer");
      page.rows.forEach((row) => (rows[row.at] = row));
      seen += page.rows.length;
      spent += given - page.left;
    }
    if (spent === 0 || !rows.some((row, i) => row.verdict === "unknown" && getRefusal(row, names[i] ?? "", reaches) === undefined)) break;
    const units = rows.flatMap(({ hints }) => hints.flatMap((hint) => (hint.kind === "fuel" ? [hint.units + SIZES_FUEL] : [])));
    given = Math.min(MOST_FUEL, units.reduce((most, n) => Math.max(most, n), given));
  }
  return rows;
};
