// Terms of the kernel (src/Solver/scripts/protocol.ts) as tools/cuts.ts reads and changes them: their parts, and the names in them.
//
// This file has mutation for speed: our own book has five million parts.

// imports

import type { Name, Term } from "../../src/Solver/scripts/protocol.ts";

// types

// a part of a term: where it stands in the array, and how many variables are bound above it
type Part = readonly [place: number, binders: number];

// where a shorter proof ends at once: after these constructors and under so many binders with {==}, or with the binder at
export type End = { readonly labels: readonly string[]; readonly binders: number; readonly at: number | undefined };

// constants

const NO_PARTS: readonly Part[] = [];
const PARTS: Partial<Record<Term[0], readonly Part[]>> = {
  ...{ Typ: [[1, 0]], Prj: [[1, 0]], Ann: [[1, 0], [2, 0]], Min: [[1, 0], [2, 0]], Lam: [[2, 1]] },
  ...{ Let: [[2, 0], [3, 1]], All: [[2, 0], [3, 1]], Sig: [[2, 0], [3, 1]] },
  ...{ App: [[2, 0], [3, 0]], Tup: [[2, 0], [3, 0]], Mat: [[2, 0], [3, 0]] },
  ...{ Eql: [[1, 0], [2, 0], [3, 0]], Rwt: [[1, 0], [2, 2], [3, 0]] },
};

// functions

const getParts = (term: Term): readonly Part[] => PARTS[term[0]] ?? NO_PARTS;

// the term with each part changed. depth: how many variables are bound above the part
export const mapParts = (term: Term, depth: number, change: (part: Term, depth: number) => Term): Term => {
  const parts = getParts(term);
  return parts.length === 0
    ? term
    : (term.map((item, place) => {
        const part = parts.find(([at]) => at === place);
        return part === undefined ? item : change(item as Term, depth + part[1]);
      }) as unknown as Term);
};

// the defs that a term names
export const getUses = (term: Term, uses = new Set<Name>()): Set<Name> => {
  if (term[0] === "Ref") uses.add(term[1]);
  else for (const [at] of getParts(term)) getUses(term[at] as Term, uses);
  return uses;
};

// the parts of a term in the order of a walk, each one with a dot for a name. isNames: the names alone
export const getSkeleton = (term: Term, isNames = false): readonly (string | number)[] => {
  const words: (string | number)[] = [];
  const walk = (one: Term): void => {
    const parts = getParts(one);
    if (!isNames) words.push(one[0]);
    one.forEach((item, place) => {
      if (place === 0) return;
      if (parts.some(([at]) => at === place)) walk(item as Term);
      else if (isNames && typeof item !== "number") words.push(typeof item === "string" ? item : (item as readonly string[]).join("|"));
      else if (!isNames) words.push(typeof item === "number" ? item : ".");
    });
  };
  walk(term);
  return words;
};

// the ends of the proof now that the proof old does not have, as far as they are {==} or a binder
export const getEnds = (old: Term, now: Term, labels: readonly string[] = [], binders = 0): readonly End[] => {
  if (old[0] === "Lam" && now[0] === "Lam") return getEnds(old[2], now[2], labels, binders + 1);
  if (old[0] === "Prj" && now[0] === "Prj") return getEnds(old[1], now[1], labels, binders);
  const getBelow = (label: string): readonly string[] => (label === "()" ? labels : [...labels, label.split(/[.:]|_3a_/).at(-1)!]);
  if (old[0] === "Mat" && now[0] === "Mat" && old[1] === now[1]) {
    // where the new proof has one end for all the other labels, each of them has it
    const getRest = (rest: Term): readonly End[] => (rest[0] === "Mat" ? [...getEnds(rest[2], now[3], getBelow(rest[1]), binders), ...getRest(rest[3])] : []);
    return [...getEnds(old[2], now[2], getBelow(old[1]), binders), ...(now[3][0] === "Mat" ? getEnds(old[3], now[3], labels, binders) : getRest(old[3]))];
  }
  const getEnd = (term: Term, count: number): readonly End[] =>
    term[0] === "Lam" ? getEnd(term[2], count + 1) : term[0] === "Rfl" ? [{ labels, binders: count, at: undefined }] : term[0] === "Var" ? [{ labels, binders: count, at: count - 1 - term[1] }] : [];
  return getSkeleton(old).length > getSkeleton(now).length ? getEnd(now, binders) : [];
};
