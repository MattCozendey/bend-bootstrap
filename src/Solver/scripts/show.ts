// The text of a term, a def or a hint of the solver, for a person or an agent. A term is in the syntax of a .bendtt file, so
// a body can go into one as it is.

// imports

import { type Change, type Choice, type Def, getReason, type Hint, type Instance, type Name, type Quan, type Term } from "./protocol.ts";

// constants

const QUANS = ["-", "", "+"] as const;
const UNIT = "()";

// functions

const getLabel = (name: Name): string => (name === UNIT ? UNIT : `.${name}`);

// depth: how many variables are bound. The one at level n is the prefix and n
const getText = (term: Term, depth: number, prefix: string): string => {
  const show = (part: Term, more = 0): string => getText(part, depth + more, prefix);
  const name = `${prefix}${depth}`;
  const bind = (mark: string, quan: Quan): string => `${mark}${QUANS[quan]}${name}`;
  // the arguments of one function stand in one pair of brackets, which is still open here
  const getCall = (call: Term): string => (call[0] === "App" ? `${getCall(call[2])} ${QUANS[call[1]]}${show(call[3])}` : `(${show(call)}`);
  // so do the parts of a tuple. Its bracket is open before this
  const getParts = (tuple: Term): string => (tuple[0] === "Tup" ? `${QUANS[tuple[1]]}${show(tuple[2])}, ${getParts(tuple[3])}` : `${show(tuple)})`);
  switch (term[0]) {
    case "Var":
      return term[1] < depth ? `${prefix}${depth - 1 - term[1]}` : `the variable ${term[1]}`;
    case "Ref":
      return term[1];
    case "Ann":
      return `{${show(term[1])} : ${show(term[2])}}`;
    case "Let":
      return `${bind("!", term[1])} = ${show(term[2])}; ${show(term[3], 1)}`;
    case "Typ":
      return `*(${show(term[1])})`;
    case "Min":
      return `(${show(term[1])} <&> ${show(term[2])})`;
    case "All":
      return `${bind("∀", term[1])} : ${show(term[2])} -> ${show(term[3], 1)}`;
    case "Sig":
      return `${bind("Σ", term[1])} : ${show(term[2])} -> ${show(term[3], 1)}`;
    case "Lam":
      return `${bind("λ", term[1])} => ${show(term[2], 1)}`;
    case "App":
      return `${getCall(term)})`;
    case "Tup":
      return `(${getParts(term)}`;
    case "Prj":
      return `λ{(,): ${show(term[1])}}`;
    case "Enu":
      return `<${term[1].join(", ")}>`;
    case "Lab":
      return getLabel(term[1]);
    case "Mat":
      return `λ{${getLabel(term[1])}: ${show(term[2])}; ${show(term[3])}}`;
    case "Efq":
      return "λ{}";
    case "Eql":
      return `{${show(term[1])} == ${show(term[2])} : ${show(term[3])}}`;
    case "Rfl":
      return "{==}";
    case "Rwt":
      return `%${show(term[1])} : ${name}, ${prefix}${depth + 1} => ${show(term[2], 2)}; ${show(term[3])}`;
  }
};

// whether a def of the term has a name that begins with the prefix
const hasName = (term: Term, prefix: string): boolean =>
  term[0] === "Ref" ? term[1].startsWith(prefix) : term[0] !== "Enu" && term.some((part) => Array.isArray(part) && hasName(part as unknown as Term, prefix));

// no variable has the name of a def in the term
export const getTermText = (term: Term, prefix = "x"): string => (hasName(term, prefix) ? getTermText(term, `${prefix}x`) : getText(term, 0, prefix));

// a def of a .bendtt file
export const getDefText = ({ name, type, body, isOpaque }: Def): string => `${isOpaque ? "opaque " : ""}${name} : ${getTermText(type)} =\n  ${getTermText(body)}`;

const getGoalText = ({ name, type }: Def): string => `${name} : ${getTermText(type)}`;

const getChangeText = (change: Change): string => {
  if (change.kind === "drop") return `without ${change.name}`;
  const place = change.kind === "before" ? `before ${change.next}, ` : "";
  return `${place}${change.isHole ? `the hole ${getGoalText(change.def)}` : getDefText(change.def)}`;
};

// with these bodies, when there are any
const getWith = (choices: readonly Choice[]): string => choices.map(({ name, body }) => `\n  with ${name} = ${getTermText(body)}`).join("");

const getList = (lines: readonly string[]): string => lines.map((line) => `\n  ${line.replaceAll("\n", "\n  ")}`).join("");

const getNextText = <D extends { readonly name: Name }>(changed: readonly Name[], { defs, holes }: Instance<D>, getDef: (def: D) => Def): string => {
  const [news, goals] = [new Set(changed), new Set(holes)];
  const show = (names: ReadonlySet<Name>, get: (def: Def) => string): string => getList(defs.filter(({ name }) => names.has(name)).map((def) => get(getDef(def))));
  return `${show(news.difference(goals), getDefText)}\n${holes.length === 0 ? "nothing is left to find" : `still to find:${show(goals, getGoalText)}`}`;
};

// what the hint says. getDef: a def of the instance
export const getHintText = <D extends { readonly name: Name }>(hint: Hint<D>, getDef: (def: D | Def) => Def): string => {
  switch (hint.kind) {
    case "partial":
      return `partial result${hint.changed.length === 0 ? ": no hole is filled, and all else is right" : ", with these defs"}${getNextText(hint.changed, hint.next, getDef)}`;
    case "fix":
      return `with these other defs the answer is found${getNextText(hint.changed, hint.next, getDef)}`;
    case "cut":
      return `no answer${hint.choices.length === 0 ? " with any bodies" : getWith(hint.choices)}`;
    case "refused":
      return `refused: ${hint.name}: ${getReason(hint.letter)}${getWith(hint.choices)}`;
    case "gave_up":
      return `the core comes to a limit of its own at ${hint.name}${getWith(hint.choices)}`;
    case "headed":
      return `refused: ${hint.name}: ${getReason(hint.letter)}, by the types of ${hint.heads.join(", ")} alone${getWith(hint.choices)}`;
    case "missing":
      return `the book has no def ${hint.name}, which ${hint.by ?? "the question"} names`;
    case "twice":
      return `two defs have the name ${hint.name}, which ${hint.by ?? "the question"} names`;
    case "fuel":
      return `the fuel ended at ${hint.name}: ${hint.units} units more bring an answer or another hint`;
    case "open":
      return `no way yet to establish the tag ${hint.asked.tag} of ${hint.asked.name}, for the claim ${hint.asked.claim}`;
    case "guess":
      return [
        `only a guess, nothing is proven: with these changes an answer may be found (chance ${hint.chance} of 100)${getList(hint.changes.map(getChangeText))}`,
        ...(hint.see.length === 0 ? [] : [`worth a look: ${hint.see.join(", ")}`]),
      ].join("\n");
  }
};
