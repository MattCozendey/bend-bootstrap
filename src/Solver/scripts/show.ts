// The text of a term, a def or a hint of the solver, for a person or an agent. A term is in the syntax of a .bendtt file, so
// a body can go into one as it is.

// imports

import { type Change, type Choice, type Def, getReason, type Hint, type Instance, type Name, type Quan, type Term } from "./protocol.ts";

// constants

const QUANS = ["-", "", "+"] as const;
const UNIT = "()";

// functions

const getLabel = (name: Name): string => (name === UNIT ? UNIT : `.${name}`);

// vars: the names of the variables, the last one bound first. prefix: how these names begin
const getText = (term: Term, vars: readonly string[], prefix: string): string => {
  const show = (part: Term, more: readonly string[] = []): string => getText(part, [...more, ...vars], prefix);
  const name = `${prefix}${vars.length}`;
  const bind = (mark: string, quan: Quan): string => `${mark}${QUANS[quan]}${name}`;
  switch (term[0]) {
    case "Var":
      return vars[term[1]] ?? `the variable ${term[1]}`;
    case "Ref":
      return term[1];
    case "Ann":
      return `{${show(term[1])} : ${show(term[2])}}`;
    case "Let":
      return `${bind("!", term[1])} = ${show(term[2])}; ${show(term[3], [name])}`;
    case "Typ":
      return `*(${show(term[1])})`;
    case "Min":
      return `(${show(term[1])} <&> ${show(term[2])})`;
    case "All":
      return `${bind("∀", term[1])} : ${show(term[2])} -> ${show(term[3], [name])}`;
    case "Sig":
      return `${bind("Σ", term[1])} : ${show(term[2])} -> ${show(term[3], [name])}`;
    case "Lam":
      return `${bind("λ", term[1])} => ${show(term[2], [name])}`;
    case "App": {
      const [, quan, fun, arg] = term;
      const text = show(fun);
      // the arguments of one function stand in one pair of brackets
      return `${fun[0] === "App" ? text.slice(0, -1) : `(${text}`} ${QUANS[quan]}${show(arg)})`;
    }
    case "Tup": {
      const [, quan, first, rest] = term;
      const text = show(rest);
      return `(${QUANS[quan]}${show(first)}, ${rest[0] === "Tup" ? text.slice(1) : `${text})`}`;
    }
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
    case "Rwt": {
      const inner = `${prefix}${vars.length + 1}`;
      return `%${show(term[1])} : ${name}, ${inner} => ${show(term[2], [inner, name])}; ${show(term[3])}`;
    }
  }
};

// no variable has the name of a def in the term
export const getTermText = (term: Term, prefix = "x"): string =>
  JSON.stringify(term).includes(`["Ref","${prefix}`) ? getTermText(term, `${prefix}x`) : getText(term, [], prefix);

export const getDefText = ({ name, type, body, isOpaque }: Def): string => `${isOpaque ? "opaque " : ""}${name} : ${getTermText(type)} =\n  ${getTermText(body)}`;

const getGoalText = ({ name, type }: Def): string => `${name} : ${getTermText(type)}`;

const getChangeText = (change: Change): string => {
  if (change.kind === "drop") return `without ${change.name}`;
  const place = change.kind === "before" ? `before ${change.next}, ` : "";
  return `${place}${change.isHole ? `the hole ${getGoalText(change.def)}` : getDefText(change.def)}`;
};

// with these bodies, when there are any
const getWith = (choices: readonly Choice[]): string => choices.map(({ name, body }) => `\n  with ${name} = ${getTermText(body)}`).join("");

const indent = (text: string): string => text.replaceAll("\n", "\n  ");

const getList = (lines: readonly string[]): string => lines.map((line) => `\n  ${indent(line)}`).join("");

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
