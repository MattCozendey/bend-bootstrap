// Makes, from the text of a book and comparisons of closed terms, what a host needs for
// proofs by computation: the compute book (the defs that the comparisons reach, and a main
// that runs requests on them), and the request of each comparison. It is a stand-in with no
// proof: the session is to write both itself. The host of a session uses it (computehost.ts).
//
//   bun src/Solver/scripts/computebook.ts prog.bendtt OUT
//
// As a script it takes the comparisons of the book's own defs `k : {a == b : T} = {==}`, and
// writes OUT.bendtt (the compute book), OUT.req (the requests, one after the other) and
// OUT.json (for each of these defs, the name and where its request ends, or why it has none).

// Imports
import { readFileSync, writeFileSync } from "node:fs";
import { getArgs } from "../../Shared/shared.ts";

// Types
type Term =
  | { readonly tag: "var" | "ref" | "lab"; readonly name: string }
  | { readonly tag: "app"; readonly quan: string; readonly fun: Term; readonly arg: Term }
  | { readonly tag: "lam"; readonly name: string; readonly body: Term }
  | { readonly tag: "sig"; readonly name: string; readonly first: Term; readonly second: Term }
  | { readonly tag: "tup"; readonly first: Term; readonly second: Term }
  | { readonly tag: "mat"; readonly name: string; readonly hit: Term; readonly miss: Term }
  | { readonly tag: "prj"; readonly hit: Term }
  | { readonly tag: "enu"; readonly names: readonly string[] }
  | { readonly tag: "efq" | "stuck" };
type Got = { readonly got: Term; readonly at: number };
export type Def = { readonly name: string; readonly isOpaque: boolean; readonly type: string; readonly body: string };
// what compares two values of a type: labels; a pair whose first part is a label that chooses
// the second part's node; a pair of two nodes; nothing
type Node =
  | { readonly kind: "enu"; readonly names: readonly string[] }
  | { readonly kind: "data"; readonly arms: readonly (readonly [string, number])[] }
  | { readonly kind: "pair"; readonly first: number; readonly second: number }
  | { readonly kind: "none" };
type Nodes = { readonly keys: ReadonlyMap<string, number>; readonly nodes: readonly Node[] };
type Made = { readonly state: Nodes; readonly index: number };
// the two sides of a comparison and its type, as texts
export type Sides = readonly [string, string, string];
// the text of a compute book, the names of the defs that it was made from, and what gives the
// request of a comparison for it, or why it has none
export type Compute = {
  readonly bendtt: string;
  readonly reach: ReadonlySet<string>;
  readonly getRequest: (sides: Sides) => readonly number[] | string;
};

// Constants
const TOKEN = /λ\{|\(\)|\(,\)|=>|->|==|\.[A-Za-z0-9_.]+|[A-Za-z0-9_][A-Za-z0-9_.]*|[^\s]/gu;
const DEF = /^(opaque )?([A-Za-z0-9_.]+) : (.*) =\n((?: {2}.*\n?)+)/gmu;
const STUCK: Term = { tag: "stuck" };
// the variable of a pair's second type when the first part is no label
const UNKNOWN = "?";
const FUEL = 10000;
// the bits of an index in a request, and the request's operations
const WIDTH = 24;
const [REF, LAB, APP1, APP2, TUP, EQ] = [0, 1, 2, 3, 4, 5];
const PRELUDE = `Compute.raw : <()> =
  λ{(,): λl => λ{(): l; λ{}}}

Compute.byte : <()> =
  λf => λ{(,): λ{.WCon: λ{(,): λb => λ{(,): λt => λ{(): (Compute.byte f t (Compute.raw b)); λ{}}}}; λ{.WNil: λ{(): f; λ{}}; λ{}}}}

Compute.feed1 : <()> =
  λf => λ{(,): λ{.Con: λ{(,): λb => λ{(,): λr => λ{(): (Compute.byte f b r); λ{}}}}; λ{}}}

Compute.feed2 : <()> =
  λf => λ{(,): λ{.Con: λ{(,): λb => λ{(,): λr => λ{(): (Compute.feed1 (Compute.byte f b) r); λ{}}}}; λ{}}}

Compute.feed3 : <()> =
  λf => λ{(,): λ{.Con: λ{(,): λb => λ{(,): λr => λ{(): (Compute.feed2 (Compute.byte f b) r); λ{}}}}; λ{}}}

Compute.push : <()> =
  λv => λr => λs => λo => (Compute.go r (v, s) o)

Compute.app1 : <()> =
  λr => λ{(,): λx => λ{(,): λf => λs => λo => (Compute.go r ((f x), s) o)}}

Compute.app2 : <()> =
  λr => λ{(,): λx => λ{(,): λf => λs => λo => (Compute.go r ((f +x), s) o)}}

Compute.tup : <()> =
  λr => λ{(,): λb => λ{(,): λa => λs => λo => (Compute.go r ((a, b), s) o)}}

Compute.verdict : <()> =
  λ{.True: YES; λ{.False: NO; λ{}}}

Compute.test : <()> =
  λe => λr => λ{(,): λy => λ{(,): λx => λs => λo => (Compute.go r s (.Con, ((Compute.verdict (e x y)), (o, ()))))}}

Compute.op : <()> =
  λa => λb => λc => λd => λe => λ{.False: λ{.False: λ{.False: (Compute.feed3 Compute.ref); λ{.True: (Compute.feed3 Compute.lab); λ{}}}; λ{.True: λ{.False: Compute.app1; λ{.True: Compute.app2; λ{}}}; λ{}}}; λ{.True: λ{.False: λ{.False: Compute.tup; λ{.True: (Compute.feed3 Compute.eq); λ{}}}; λ{}}; λ{}}}

Compute.go : <()> =
  λ{(,): λ{.Nil: λ{(): λs => λo => o; λ{}}; λ{.Con: λ{(,): λb => λ{(,): λr => λ{(): (Compute.byte Compute.op b r); λ{}}}}; λ{}}}}

main : <()> =
  λi => (Compute.go i () (.Nil, ()))
`;

// Functions
const getTokens = (text: string): readonly string[] => text.match(TOKEN) ?? [];

const getExpected = (tokens: readonly string[], at: number, word: string): number => {
  if (tokens[at] !== word) throw new Error(`no ${word}`);
  return at + 1;
};

const getLabelName = (token: string): string => (token === "()" ? token : token.slice(1));

// the terms up to the closing parenthesis: a call when no comma comes, else a tuple
const getParen = (tokens: readonly string[], at: number, vars: readonly string[], head?: Term): Got => {
  const token = tokens[at] ?? "";
  if (token === ")") {
    if (head === undefined) throw new Error("empty");
    return { got: head, at: at + 1 };
  }
  if (token === ",") {
    if (head === undefined) throw new Error("no first part");
    const rest = getParen(tokens, at + 1, vars);
    return { got: { tag: "tup", first: head, second: rest.got }, at: rest.at };
  }
  const quan = token === "+" || token === "-" ? token : "";
  const arg = getTerm(tokens, quan === "" ? at : at + 1, vars);
  if (head === undefined && quan !== "") throw new Error("a part with a quantity");
  return getParen(tokens, arg.at, vars, head === undefined ? arg.got : { tag: "app", quan, fun: head, arg: arg.got });
};

// one term of the part of the grammar that types of data and closed calls use; else it throws
const getTerm = (tokens: readonly string[], at: number, vars: readonly string[]): Got => {
  const token = tokens[at] ?? "";
  if (token === "λ{") {
    const key = tokens[at + 1] ?? "";
    if (key === "}") return { got: { tag: "efq" }, at: at + 2 };
    const hit = getTerm(tokens, getExpected(tokens, at + 2, ":"), vars);
    if (key === "(,)") return { got: { tag: "prj", hit: hit.got }, at: getExpected(tokens, hit.at, "}") };
    const miss = getTerm(tokens, getExpected(tokens, hit.at, ";"), vars);
    return {
      got: { tag: "mat", name: getLabelName(key), hit: hit.got, miss: miss.got },
      at: getExpected(tokens, miss.at, "}"),
    };
  }
  if (token === "λ" || token === "Σ") {
    const next = tokens[at + 1] ?? "";
    const nameAt = next === "+" || next === "-" ? at + 2 : at + 1;
    const name = tokens[nameAt] ?? "";
    if (token === "λ") {
      const body = getTerm(tokens, getExpected(tokens, nameAt + 1, "=>"), [name, ...vars]);
      return { got: { tag: "lam", name, body: body.got }, at: body.at };
    }
    if (next === "-") throw new Error("a dead first part");
    const first = getTerm(tokens, getExpected(tokens, nameAt + 1, ":"), vars);
    const second = getTerm(tokens, getExpected(tokens, first.at, "->"), [name, ...vars]);
    return { got: { tag: "sig", name, first: first.got, second: second.got }, at: second.at };
  }
  if (token === "<") {
    const end = tokens.indexOf(">", at);
    return { got: { tag: "enu", names: tokens.slice(at + 1, end).filter((name) => name !== ",") }, at: end + 1 };
  }
  if (token === "(") return getParen(tokens, at + 1, vars);
  if (token === "()" || token.startsWith(".")) return { got: { tag: "lab", name: getLabelName(token) }, at: at + 1 };
  if (!/^[A-Za-z0-9_]/u.test(token)) throw new Error(`no term at ${token}`);
  return { got: { tag: vars.includes(token) ? "var" : "ref", name: token }, at: at + 1 };
};

const tryTerm = (text: string): Term | undefined => {
  try {
    const tokens = getTokens(text);
    const term = getTerm(tokens, 0, []);
    return term.at === tokens.length ? term.got : undefined;
  } catch {
    return undefined;
  }
};

// the term with the closed term value in the place of each free variable name
const getSubst = (term: Term, name: string, value: Term): Term => {
  const go = (part: Term): Term => getSubst(part, name, value);
  if (term.tag === "var") return term.name === name ? value : term;
  if (term.tag === "app") return { ...term, fun: go(term.fun), arg: go(term.arg) };
  if (term.tag === "lam") return term.name === name ? term : { ...term, body: go(term.body) };
  if (term.tag === "sig")
    return { ...term, first: go(term.first), second: term.name === name ? term.second : go(term.second) };
  if (term.tag === "tup") return { ...term, first: go(term.first), second: go(term.second) };
  if (term.tag === "mat") return { ...term, hit: go(term.hit), miss: go(term.miss) };
  if (term.tag === "prj") return { ...term, hit: go(term.hit) };
  return term;
};

// the head form of a type, or STUCK. It unfolds only what a check may unfold
const getHead = (bodies: ReadonlyMap<string, Term>, fuel: number, term: Term, spine: readonly Term[]): Term => {
  if (fuel === 0) return STUCK;
  const go = (next: Term, rest: readonly Term[]): Term => getHead(bodies, fuel - 1, next, rest);
  if (term.tag === "app") return go(term.fun, [term.arg, ...spine]);
  if (term.tag === "ref") {
    const body = bodies.get(term.name);
    return body === undefined ? STUCK : go(body, spine);
  }
  const [arg, ...rest] = spine;
  if (arg === undefined) return term;
  if (term.tag === "lam") return go(getSubst(term.body, term.name, arg), rest);
  const value = term.tag === "mat" || term.tag === "prj" ? go(arg, []) : STUCK;
  if (term.tag === "mat" && value.tag === "lab")
    return value.name === term.name ? go(term.hit, rest) : go(term.miss, [value, ...rest]);
  if (term.tag === "prj" && value.tag === "tup") return go(term.hit, [value.first, value.second, ...rest]);
  return STUCK;
};

const getPut = (state: Nodes, index: number, node: Node): Nodes => ({ ...state, nodes: state.nodes.with(index, node) });

// the node of a closed type, made once for each type
const getNode = (bodies: ReadonlyMap<string, Term>, state: Nodes, type: Term): Made => {
  const key = JSON.stringify(type);
  const known = state.keys.get(key);
  if (known !== undefined) return { state, index: known };
  const index = state.nodes.length;
  const open: Nodes = { keys: new Map([...state.keys, [key, index]]), nodes: [...state.nodes, { kind: "none" }] };
  const head = getHead(bodies, FUEL, type, []);
  if (head.tag === "enu") return { state: getPut(open, index, { kind: "enu", names: head.names }), index };
  if (head.tag !== "sig") return { state: open, index };
  const first = getHead(bodies, FUEL, head.first, []);
  if (first.tag !== "enu") {
    const left = getNode(bodies, open, head.first);
    const right = getNode(bodies, left.state, getSubst(head.second, head.name, { tag: "var", name: UNKNOWN }));
    return { state: getPut(right.state, index, { kind: "pair", first: left.index, second: right.index }), index };
  }
  const arms = first.names.reduce<{ readonly state: Nodes; readonly arms: readonly (readonly [string, number])[] }>(
    (made, name) => {
      const arm = getNode(bodies, made.state, getSubst(head.second, head.name, { tag: "lab", name }));
      return { state: arm.state, arms: [...made.arms, [name, arm.index]] };
    },
    { state: open, arms: [] },
  );
  return { state: getPut(arms.state, index, { kind: "data", arms: arms.arms }), index };
};

const getKids = (node: Node): readonly number[] =>
  node.kind === "data" ? node.arms.map(([, arm]) => arm) : node.kind === "pair" ? [node.first, node.second] : [];

// the nodes that compare: each node that reaches no node of the kind none
const getGood = (nodes: readonly Node[], good: readonly boolean[]): readonly boolean[] => {
  const next = nodes.map((node, at) => good[at] === true && getKids(node).every((kid) => good[kid] === true));
  return next.every((is, at) => is === good[at]) ? good : getGood(nodes, next);
};

const getEq = (node: Node, at: number): string => {
  const name = (index: number): string => `Compute.eq.${index}`;
  const body =
    node.kind === "enu"
      ? node.names.reduceRight((miss, k) => `λ{.${k}: λ{.${k}: .True; λz => .False}; ${miss}}`, "λ{}")
      : node.kind === "data"
        ? `λ{(,): ${node.arms.reduceRight((miss, [k, arm]) => `λ{.${k}: λa => λ{(,): λ{.${k}: λb => (${name(arm)} a b); λz => λb => .False}}; ${miss}}`, "λ{}")}}`
        : node.kind === "pair"
          ? `λ{(,): λa => λb => λ{(,): λc => λd => (λ{.True: λp => λq => (${name(node.second)} p q); λ{.False: λp => λq => .False; λ{}}} (${name(node.first)} a c) b d)}}`
          : "λ{}";
  return `${name(at)} : <()> =\n  ${body.replaceAll(".():", "():")}\n\n`;
};

// the term that takes WIDTH bits, the highest first, and gives the leaf of that index: the
// bits that no index has set are one line of nodes at the top
const getTrie = (leaves: readonly (readonly [number, string])[], bit: number): string => {
  if (leaves.length === 0) return "λ{}";
  if (bit < 0) return leaves[0]?.[1] ?? "λ{}";
  const side = (is: number): string =>
    getTrie(leaves.filter(([index]) => ((index >> bit) & 1) === is), bit - 1);
  return `λ{.False: ${side(0)}; λ{.True: ${side(1)}; λ{}}}`;
};

// the tries of one kind of index: one def for each 16 indexes, and one def that chooses among
// those, since the compiler is slow on a def with many calls in a row
const getTries = (name: string, leaves: readonly (readonly [number, string])[]): string => {
  const chunks = [...new Set(leaves.map(([index]) => index >> 4))];
  const parts = chunks.map((chunk) => {
    const own = leaves.filter(([index]) => index >> 4 === chunk).map(([index, leaf]) => [index & 15, leaf] as const);
    return `Compute.${name}.c${chunk} : <()> =\n  ${getTrie(own, 3)}\n\n`;
  });
  const top = getTrie(chunks.map((chunk) => [chunk, `Compute.${name}.c${chunk}`] as const), WIDTH - 5);
  return `${parts.join("")}Compute.${name} : <()> =\n  ${top}\n\n`;
};

const getIndexBytes = (index: number): readonly number[] => [(index >> 16) & 255, (index >> 8) & 255, index & 255];

const getByteTerm = (byte: number): string =>
  Array.from({ length: 8 }, (_, bit) => bit).reduceRight(
    (rest, bit) => `(.WCon, ((.${((byte >> bit) & 1) === 1 ? "True" : "False"}, ()), (${rest}, ())))`,
    "(.WNil, ())",
  );

// the request's bytes that leave the value of a closed term on the stack, or why they do not exist
const getCode = (
  runs: ReadonlyMap<string, number>,
  labels: ReadonlyMap<string, number>,
  term: Term | undefined,
): readonly number[] | string => {
  if (term === undefined) return "not a call on data";
  if (term.tag === "ref") {
    const index = runs.get(term.name);
    return index === undefined ? `${term.name} does not run` : [REF, ...getIndexBytes(index)];
  }
  if (term.tag === "lab") {
    const index = labels.get(term.name);
    return index === undefined ? `no label ${term.name}` : [LAB, ...getIndexBytes(index)];
  }
  const [left, right, op] =
    term.tag === "app"
      ? [term.fun, term.arg, term.quan === "" ? APP1 : term.quan === "+" ? APP2 : undefined]
      : term.tag === "tup"
        ? [term.first, term.second, TUP]
        : [undefined, undefined, undefined];
  if (op === undefined) return "not a call on data";
  const first = getCode(runs, labels, left);
  const second = getCode(runs, labels, right);
  return typeof first === "string" ? first : typeof second === "string" ? second : [...first, ...second, op];
};

export const getDefs = (text: string): readonly Def[] =>
  [...text.matchAll(DEF)].map((found) => ({
    name: found[2] ?? "",
    isOpaque: found[1] !== undefined,
    type: found[3] ?? "",
    body: (found[4] ?? "").trim(),
  }));

// seen, and the name of each def that the tokens name, and that the bodies of those name
const getReach = (defs: ReadonlyMap<string, Def>, tokens: readonly string[], seen: ReadonlySet<string>): ReadonlySet<string> =>
  tokens.reduce((made, token) => {
    const def = defs.get(token);
    return def === undefined || made.has(token) ? made : getReach(defs, getTokens(def.body), new Set([...made, token]));
  }, seen);

// the compute book of the comparisons, with only the defs of the book that they reach
export const getCompute = (defs: readonly Def[], laws: readonly Sides[]): Compute => {
  // a name is the first def that has it
  const byName = new Map(defs.toReversed().map((def) => [def.name, def] as const));
  const lawTokens = laws.flatMap((sides) => sides.flatMap(getTokens));
  const reach = getReach(byName, lawTokens, new Set());
  const reached = defs.filter((def) => reach.has(def.name) && byName.get(def.name) === def && def.name !== "main");
  // a def runs when it is not opaque and each def that its body names runs: a def names only
  // itself and defs above it
  const runs = reached.reduce<ReadonlyMap<string, number>>((made, def, at) => {
    const refs = getTokens(def.body).filter((token) => reach.has(token) && token !== def.name);
    return def.isOpaque || !refs.every((ref) => made.has(ref)) ? made : new Map([...made, [def.name, at]]);
  }, new Map());
  // a def whose body is {==} is a value already: no request names it, so it gets no code
  const named = new Map([...runs].filter(([, at]) => reached[at]?.body !== "{==}"));
  const bodies = new Map(
    reached.flatMap((def) => {
      const body = def.isOpaque ? undefined : tryTerm(def.body);
      return body === undefined ? [] : [[def.name, body] as const];
    }),
  );
  const tokens = [...lawTokens, ...reached.flatMap((def) => getTokens(def.body))];
  const labelNames = [...new Set(tokens.filter((token) => token === "()" || token.startsWith(".")).map(getLabelName))];
  const labels = new Map(labelNames.map((name, at) => [name, at] as const));
  const typed = laws.reduce<{ readonly state: Nodes }>(
    (made, sides) => {
      const type = tryTerm(sides[2]);
      return type === undefined ? made : { state: getNode(bodies, made.state, type).state };
    },
    { state: { keys: new Map(), nodes: [] } },
  );
  const { nodes } = typed.state;
  const good = getGood(nodes, nodes.map((node) => node.kind !== "none"));
  const getRequest = (sides: Sides): readonly number[] | string => {
    const term = tryTerm(sides[2]);
    const type = term === undefined ? undefined : typed.state.keys.get(JSON.stringify(term));
    const left = getCode(named, labels, tryTerm(sides[0]));
    const right = getCode(named, labels, tryTerm(sides[1]));
    if (typeof left === "string") return left;
    if (typeof right === "string") return right;
    return type === undefined || good[type] !== true ? "no way to compare at the type" : [...left, ...right, EQ, ...getIndexBytes(type)];
  };
  const prelude = PRELUDE.replace("YES", getByteTerm(49)).replace("NO", getByteTerm(48));
  const tries = [
    ["ref", [...named].map(([name, at]) => [at, `(Compute.push ${name})`] as const)] as const,
    ["lab", labelNames.map((name, at) => [at, `(Compute.push ${name === "()" ? name : `.${name}`})`] as const)] as const,
    ["eq", nodes.flatMap((_, at) => (good[at] === true ? [[at, `(Compute.test Compute.eq.${at})`] as const] : []))] as const,
  ].map(([name, leaves]) => getTries(name, leaves));
  const kept = reached.filter((def) => runs.has(def.name)).map((def) => `${def.name} : <()> =\n  ${def.body}\n\n`);
  const eqs = nodes.flatMap((node, at) => (good[at] === true ? [getEq(node, at)] : []));
  return { bendtt: [...kept, ...eqs, ...tries, prelude].join(""), reach, getRequest };
};

// Side effects
if (import.meta.main) {
  const [bendttPath, out] = getArgs("<prog.bendtt>", "<OUT>");
  const defs = getDefs(readFileSync(bendttPath, "utf8"));
  const laws = defs.flatMap((def) => {
    const sides = /^\{(.*) == (.*) : ([^:]*)\}$/u.exec(def.type);
    return def.body === "{==}" && sides !== null ? [{ name: def.name, sides: [sides[1] ?? "", sides[2] ?? "", sides[3] ?? ""] as const }] : [];
  });
  const { bendtt, getRequest } = getCompute(defs, laws.map((law) => law.sides));
  const requests = laws.map((law) => getRequest(law.sides));
  const bytes = requests.flatMap((request) => (typeof request === "string" ? [] : request));
  const ends = requests.reduce<readonly number[]>(
    (made, request) => [...made, (made.at(-1) ?? 0) + (typeof request === "string" ? 0 : request.length)],
    [],
  );
  writeFileSync(`${out}.bendtt`, bendtt);
  writeFileSync(`${out}.req`, Uint8Array.from(bytes));
  writeFileSync(
    `${out}.json`,
    JSON.stringify(
      laws.map((law, at) => ({ name: law.name, end: ends[at], none: typeof requests[at] === "string" ? requests[at] : undefined })),
    ),
  );
  console.log(
    `${defs.length} defs, ${laws.length} comparisons, ${requests.filter((request) => typeof request !== "string").length} with a request, ${bytes.length} bytes`,
  );
}
