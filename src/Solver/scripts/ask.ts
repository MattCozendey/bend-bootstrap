// A session of the solver's program as its hosts use it: the book goes in, and the questions of a batch get pages until no
// page can say more. host.ts (the judge) and solve.ts (the client) share it.

// imports

import { getAsk, getBegin, getMore, getOpen, getPage, getRefusal, type Instance, type Name, type Question, readReply, type Row } from "./protocol.ts";

// types

// sends a command, and gives the reply
export type Turn = (command: Uint8Array) => Uint8Array;
// fuel: that of a page. passes: how often the questions are gone through at most
export type Effort = { readonly fuel: number; readonly passes: number };

// constants

export const MOST_FUEL = 2 ** 32 - 1;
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

// The last row of each question. A pass has a page for each LIMITS.answers of them. Another one comes as long as a question is
// open and the pass before it spent fuel, with more of it when a hint says so. So when all are found, the last pass alone
// says it of each one
export const getAnswers = <D extends { readonly name: Name }>(turn: Turn, instance: Instance<D>, questions: readonly Question[], { fuel, passes }: Effort): readonly Row<D>[] => {
  turn(getAsk(questions));
  const rows: Row<D>[] = [];
  let given = fuel;
  for (let pass = 0; pass < passes; pass++) {
    let [seen, spent] = [0, 0];
    while (seen < questions.length) {
      const page = readReply(turn(getPage(given, LIMITS)), instance);
      if (page.rows.length === 0) throw Error("a page has no answer");
      page.rows.forEach((row) => (rows[row.at] = row));
      seen += page.rows.length;
      spent += given - page.left;
    }
    if (spent === 0 || !rows.some((row) => row.verdict === "unknown" && getRefusal(row) === undefined)) break;
    const units = rows.flatMap(({ hints }) => hints.flatMap((hint) => (hint.kind === "fuel" ? [hint.units + SIZES_FUEL] : [])));
    given = Math.min(MOST_FUEL, units.reduce((most, n) => Math.max(most, n), given));
  }
  return rows;
};
