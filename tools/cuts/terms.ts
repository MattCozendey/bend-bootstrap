// Terms of the kernel (src/Solver/scripts/protocol.ts) as tools/cuts.ts changes them: their parts, their variables, and the
// call of a lemma that gives a statement by matching alone.
//
// This file has mutation for speed: our own book has five million parts.

// imports

import type { Def, Name, Quan, Term } from "../../src/Solver/scripts/protocol.ts";

// types

// a part of a term: where it stands in the array, and how many variables are bound above it
type Part = readonly [place: number, binders: number];
// ∀ a. ∀ b. … end, with the first domain first
type Telescope = { readonly domains: readonly { readonly quan: Quan; readonly type: Term }[]; readonly end: Term };
// the value of each variable of a lemma, the first one first
type Values = readonly (Term | undefined)[];

// constants

const NO_PARTS: readonly Part[] = [];
const PARTS: Partial<Record<Term[0], readonly Part[]>> = {
  ...{ Typ: [[1, 0]], Prj: [[1, 0]], Ann: [[1, 0], [2, 0]], Min: [[1, 0], [2, 0]], Lam: [[2, 1]] },
  ...{ Let: [[2, 0], [3, 1]], All: [[2, 0], [3, 1]], Sig: [[2, 0], [3, 1]] },
  ...{ App: [[2, 0], [3, 0]], Tup: [[2, 0], [3, 0]], Mat: [[2, 0], [3, 0]] },
  ...{ Eql: [[1, 0], [2, 0], [3, 0]], Rwt: [[1, 0], [2, 2], [3, 0]] },
};
const RFL: Term = ["Rfl"];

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

const shift = (term: Term, by: number, from = 0): Term =>
  term[0] === "Var" ? (term[1] >= from ? ["Var", term[1] + by] : term) : mapParts(term, from, (part, depth) => shift(part, by, depth));

export const isSame = (a: unknown, b: unknown): boolean =>
  a === b || (Array.isArray(a) && Array.isArray(b) && a.length === b.length && a.every((item, i) => isSame(item, b[i])));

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

const getTelescope = (type: Term): Telescope => {
  if (type[0] !== "All") return { domains: [], end: type };
  const { domains, end } = getTelescope(type[3]);
  return { domains: [{ quan: type[1], type: type[2] }, ...domains], end };
};

const getHead = (term: Term): string => (term[0] === "App" ? getHead(term[2]) : term[0] === "Ref" ? term[1] : term[0] === "Var" ? "?" : term[0]);

// what two statements share when one may be a case of the other. "?" stands where a lemma has a variable
export const getKey = (type: Term): readonly string[] => {
  const { end } = getTelescope(type);
  return end[0] === "Eql" ? ["Eql", getHead(end[1]), getHead(end[2])] : [getHead(end), end[0] === "App" ? getHead(end[3]) : "", ""];
};

// the values with which the pattern is the term. The pattern stands under the variables of values. A value never holds a
// variable that is bound inside the pattern, so this is matching of the first order
const getMatch = (pattern: Term, term: Term, values: Values, depth = 0): Values | undefined => {
  if (pattern[0] === "Var" && pattern[1] >= depth && pattern[1] - depth < values.length) {
    const at = values.length - 1 - (pattern[1] - depth);
    if (depth > 0) return undefined;
    const old = values[at];
    if (old === undefined) return values.with(at, term);
    return isSame(old, term) ? values : undefined;
  }
  if (pattern[0] !== term[0]) return undefined;
  const parts = getParts(pattern);
  return pattern.reduce<Values | undefined>((found, item, place) => {
    if (found === undefined) return undefined;
    const part = parts.find(([at]) => at === place);
    if (part === undefined) return isSame(item, term[place]) ? found : undefined;
    return getMatch(item as Term, term[place] as Term, found, depth + part[1]);
  }, values);
};

const getLambda = ({ domains }: Telescope, body: Term): Term => domains.reduceRight<Term>((inner, { quan }) => ["Lam", quan, inner], body);

// {==} under the binders of the type
export const getReflexive = (type: Term): Term => getLambda(getTelescope(type), RFL);

// whether a value of the type says something: an equation, or a type that speaks of its variables. Another value of a plain
// type is other data
export const isStatement = (type: Term): boolean => {
  const hasVariable = (term: Term): boolean => term[0] === "Var" || getParts(term).some(([at]) => hasVariable(term[at] as Term));
  const { end } = getTelescope(type);
  return end[0] === "Eql" || hasVariable(end);
};

// the body λ x…. lemma(…) for the type, when the end of the lemma matches its end, and each premise is a parameter or {==}.
// Whether it is right is for the solver to say
export const getCall = (type: Term, lemma: Def): Term | undefined => {
  const [goal, rule] = [getTelescope(type), getTelescope(lemma.type)];
  const count = rule.domains.length;
  const given = goal.domains.map((domain, i) => ({ value: ["Var", goal.domains.length - 1 - i] as Term, type: shift(domain.type, goal.domains.length - i) }));
  const ended = getMatch(rule.end, goal.end, Array<Term | undefined>(count).fill(undefined));
  // from the last premise to the first one: a parameter that fits it can give the values of variables before it
  const values = rule.domains.reduceRight<Values | undefined>((found, domain, i) => {
    if (found === undefined || found[i] !== undefined) return found;
    const fits = given.flatMap(({ value, type: has }) => {
      const before = getMatch(domain.type, has, found.slice(0, i));
      return before === undefined ? [] : [[...before, value, ...found.slice(i + 1)]];
    });
    return fits[0] ?? (domain.type[0] === "Eql" ? found.with(i, RFL) : undefined);
  }, ended);
  if (values === undefined) return undefined;
  const call = values.reduce<Term>((inner, value, i) => ["App", rule.domains[i]!.quan, inner, value!], ["Ref", lemma.name]);
  return getLambda(goal, call);
};
