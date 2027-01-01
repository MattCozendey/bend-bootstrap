// candidates.ts ROOT.bend MODULE OUT: lists what may leave a module, as evidence for a person or an agent who redesigns it.
// It reads only, and judges nothing. ROOT is the file whose imports make the book (src/main.bend for the whole project),
// MODULE a folder of src (src/Compiler/Spirv/Link), and OUT the folder for the reports:
//
//   summary.txt  the sizes, and how many bytes each report names
//   dead.txt     defs of the module that no law and no main reaches
//   foreign.txt  defs of the module that reach no runtime def or type of it, by the folder that they speak of
//   twins.txt    statements that the book proves more than once, and equal defs with other names
//   shapes.txt   defs that differ only in names and constants: one ~ def may replace them
//   types.txt    types of the whole book with the same constructors, up to names
//   plumbing.txt the parameters that the module's defs repeat most
//   cost.txt     how many bytes go when a def goes: itself, and all that only it reaches
//   uses.txt     for each runtime def of the module, the bytes of the proofs that name it
//
// Sizes are bytes of source, with the comments above a def. A def is a proof when its file is proof.bend or in proofs/.

// imports

import { mkdirSync, realpathSync, writeFileSync } from "node:fs";
import { dirname, join, relative, resolve } from "node:path";
import * as B from "../../bend/bend2/bend.ts";
import { getArgs, REPO } from "../../src/Shared/shared.ts";

// types

type Term = { readonly [key: string]: unknown };
type Chunk = { readonly kind: string; readonly text: string };
type Def = {
  readonly name: string;
  // the name without the path of its file
  readonly short: string;
  // from the root of the repo
  readonly file: string;
  readonly kind: string;
  readonly isProof: boolean;
  readonly isType: boolean;
  readonly size: number;
  readonly signature: number;
  readonly type: Term;
  readonly value: Term | readonly Term[] | undefined;
  readonly refs: readonly string[];
  // how many names its type and its value hold: defs of one shape hold as many
  readonly weight: string;
};
type Group = { readonly key: string; readonly defs: readonly Def[] };

// constants

const SHOWN = 400;
// a shape smaller than this is equal by chance
const SHAPE_NODES = 25;
const HEAD = /^(?:def|type|law)\s/;
// what a term says of the source and not of its meaning
const SKIPPED = new Set(["s"]);
const NAMED = new Set(["Ref", "ADT", "Ctr", "Mat"]);
const BINDERS = new Set(["Var", "All", "Lam", "Let"]);

// functions

const getSum = (defs: readonly Def[]): number => defs.reduce((sum, { size }) => sum + size, 0);

const getKb = (bytes: number): string => `${(bytes / 1000).toFixed(1)} KB`;

const getTable = (defs: readonly Def[]): string =>
  defs.map((def) => `  ${String(def.size).padStart(7)}  ${def.kind.padEnd(4)} ${def.file}  ${def.short}`).join("\n");

const getGroups = (defs: readonly Def[], getKey: (def: Def) => string | undefined): readonly Group[] =>
  [...Map.groupBy(defs, getKey)]
    .flatMap(([key, group]) => (key === undefined ? [] : [{ key, defs: group }]))
    .sort((a, b) => getSum(b.defs) - getSum(a.defs));

const isTerm = (value: unknown): value is Term => typeof value === "object" && value !== null;

const getNames = (term: unknown): readonly string[] =>
  Array.isArray(term)
    ? term.flatMap(getNames)
    : isTerm(term)
      ? [
          ...(NAMED.has(String(term["$"])) ? [String(term["k"])] : []),
          ...Object.entries(term).flatMap(([key, value]) => (SKIPPED.has(key) ? [] : getNames(value))),
        ]
      : [];

// a term as text, each global name by getName and each literal by getLiteral; a local is its level
const getText = (term: unknown, getName: (name: string) => string, getLiteral: (value: unknown) => string): string =>
  Array.isArray(term)
    ? `[${term.map((part) => getText(part, getName, getLiteral)).join(" ")}]`
    : isTerm(term)
      ? term["$"] === "Lit"
        ? getLiteral(term["v"])
        : `(${Object.entries(term)
            .flatMap(([key, value]) =>
              SKIPPED.has(key) || (key === "k" && BINDERS.has(String(term["$"])))
                ? []
                : [key === "k" && NAMED.has(String(term["$"])) ? getName(String(value)) : getText(value, getName, getLiteral)],
            )
            .join(" ")})`
      : String(term);

const getExact = (def: Def, term: unknown): string => getText(term, (name) => (name === def.name ? "self" : name), String);

// the same with each name and literal by the order of its first use
const getShape = (def: Def, term: unknown): string => {
  const order = new Map<string, string>([[def.name, "self"]]);
  const getSlot = (key: string): string => {
    if (!order.has(key)) order.set(key, `#${order.size}`);
    return order.get(key)!;
  };
  return getText(term, getSlot, (value) => getSlot(`literal ${value}`));
};

// the top parts of a file by where they start, each with the comments above it
const getChunks = (source: string): ReadonlyMap<number, Chunk> => {
  const lines = source.split("\n");
  const starts = lines.reduce<readonly number[]>((all, line) => [...all, all.at(-1)! + line.length + 1], [0]);
  const heads = lines.flatMap((line, i) => (HEAD.test(line) ? [i] : []));
  const getTop = (i: number): number => (i > 0 && lines[i - 1]!.startsWith("#") ? getTop(i - 1) : i);
  return new Map(
    heads.map((head, i) => {
      const end = heads[i + 1] === undefined ? lines.length : getTop(heads[i + 1]!);
      return [starts[head]!, { kind: lines[head]!.split(/\s/)[0]!, text: lines.slice(getTop(head), end).join("\n").trimEnd() }];
    }),
  );
};

const getBook = async (root: string): Promise<readonly Def[]> => {
  const book = B.book_nil();
  await B.book_load(book, B.BASE_BEND, "", new Map());
  const baseCount = book.order.length;
  await B.book_load(book, root, "", new Map([[B.BASE_BEND, ""]]));
  const chunks = new Map<string, { readonly starts: readonly number[]; readonly parts: ReadonlyMap<number, Chunk> }>();
  const getChunk = (span: B.Span | undefined): Chunk | undefined => {
    if (span === undefined) return undefined;
    if (!chunks.has(span.file.ns)) {
      const parts = getChunks(span.file.str);
      chunks.set(span.file.ns, { starts: [...parts.keys()], parts });
    }
    const { starts, parts } = chunks.get(span.file.ns)!;
    const start = starts.findLast((at) => at <= span.beg);
    return start === undefined ? undefined : parts.get(start);
  };
  // a law comes before what its fill uses, and once more with its fill: the last place counts
  const names = [...new Set(book.order.slice(baseCount).toReversed())].toReversed();
  // a constructor stands for its type
  const owners = new Map(names.flatMap((name) => {
    const tld = book.tlds[name]!;
    return tld.$ === "ADT" ? tld.c.map(({ k }) => [k, name] as const) : [];
  }));
  return names.map((name) => {
    const tld = book.tlds[name]!;
    const type = B.term_lower(tld.T) as unknown as Term;
    const value =
      tld.$ === "ADT"
        ? tld.c.map(({ T }) => B.term_lower(T) as unknown as Term)
        : tld.v === null
          ? undefined
          : (B.term_lower(tld.v) as unknown as Term);
    const colon = name.lastIndexOf(":");
    const [stated, filled] = [getChunk(tld.T.s), tld.$ === "ADT" || tld.v === null ? undefined : getChunk(tld.v.s)];
    const text = stated?.text ?? "";
    const file = colon < 0 ? root : resolve(dirname(root), `${name.slice(0, colon)}.bend`);
    const path = relative(REPO, file).replaceAll("\\", "/");
    const [typeNames, valueNames] = [getNames(type), getNames(value)];
    return {
      name,
      short: name.slice(colon + 1),
      file: path,
      kind: stated?.kind ?? "def",
      isProof: /(?:^|\/)(?:proof\.bend$|proofs\.bend$|proofs\/)/.test(path),
      isType: tld.$ === "ADT",
      size: text.length + (filled === undefined || filled === stated ? 0 : filled.text.length),
      signature: Math.max(0, text.search(/:\n/)),
      type,
      value,
      refs: [...new Set([...typeNames, ...valueNames].map((ref) => owners.get(ref) ?? ref))].filter((ref) => ref !== name),
      weight: `${typeNames.length} ${valueNames.length}`,
    };
  });
};

// for each def, its nearest dominator: the one def that all paths from the roots to it pass. "" is above the roots, and a
// def without one is dead. A def names only defs before it, so its callers all have theirs when its turn comes
const getDominators = (defs: readonly Def[], isRoot: (def: Def) => boolean): ReadonlyMap<string, string> => {
  const callers = defs.reduce((all, { name, refs }) => {
    refs.forEach((ref) => all.set(ref, [...(all.get(ref) ?? []), name]));
    return all;
  }, new Map<string, readonly string[]>());
  const [above, depth] = [new Map<string, string>(), new Map<string, number>([["", 0]])];
  const getMeet = (a: string, b: string): string =>
    a === b ? a : depth.get(a)! >= depth.get(b)! ? getMeet(above.get(a)!, b) : getMeet(a, above.get(b)!);
  defs.toReversed().forEach((def) => {
    const live = (callers.get(def.name) ?? []).filter((name) => above.has(name));
    if (!isRoot(def) && live.length === 0) return;
    const dominator = isRoot(def) ? "" : live.reduce(getMeet);
    above.set(def.name, dominator);
    depth.set(def.name, depth.get(dominator)! + 1);
  });
  return above;
};

const getBinders = (term: Term): readonly string[] =>
  term["$"] === "All" ? [`${term["k"]}: ${getSourceText(term["A"])}`, ...getBinders(term["B"] as Term)] : [];

// a type with the names of its locals
const getSourceText = (term: unknown): string =>
  Array.isArray(term)
    ? term.map(getSourceText).join(", ")
    : isTerm(term)
      ? term["$"] === "Lit"
        ? String(term["v"])
        : term["$"] === "App"
          ? `${getSourceText(term["f"])}(${getSourceText(term["x"])})`
          : term["$"] === "ADT"
            ? `${String(term["k"]).replace(/^.*:/, "")}<${getSourceText(term["x"])}>`
            : term["$"] === "Var" || term["$"] === "Ref"
              ? String(term["k"]).replace(/^.*:/, "")
              : `${term["$"]}(${Object.entries(term).flatMap(([key, value]) => (isTerm(value) && !SKIPPED.has(key) ? [getSourceText(value)] : [])).join(", ")})`
      : "";

// side effects

const [rootArg, moduleArg, out] = getArgs("ROOT.bend", "MODULE", "OUT");
const folder = `${relative(REPO, resolve(moduleArg)).replaceAll("\\", "/")}/`;
mkdirSync(out, { recursive: true });
const write = (file: string, text: string): void => writeFileSync(join(out, file), `${text}\n`);

const defs = await getBook(realpathSync(rootArg));
const byName = new Map(defs.map((def) => [def.name, def]));
const isMine = ({ file }: Def): boolean => file.startsWith(folder);
const mine = defs.filter(isMine);

const dominators = getDominators(defs, ({ kind, short, file }) => kind === "law" || (short === "main" && file === relative(REPO, realpathSync(rootArg))));
const dead = mine.filter(({ name }) => !dominators.has(name));
write("dead.txt", getTable(dead.toSorted((a, b) => b.size - a.size)));

// what each def of the module speaks of: the module itself, or the files outside it that it reaches through the module
const speaks = mine.reduce((all, def) => {
  const seen = def.refs.flatMap((ref) => {
    const used = byName.get(ref);
    return used === undefined ? [] : isMine(used) ? [...(all.get(ref) ?? [])] : [dirname(used.file)];
  });
  return all.set(def.name, new Set(def.isProof ? seen : ["", ...seen]));
}, new Map<string, ReadonlySet<string>>());
const isForeign = ({ name }: Def): boolean => !speaks.get(name)!.has("");
const foreign = mine.filter(isForeign);
// the deepest folder that holds all of them
const getShared = (folders: readonly string[]): string =>
  folders.reduce((a, b) => {
    const parts = b.split("/");
    const apart = a.split("/").findIndex((part, i) => part !== parts[i]);
    return apart < 0 ? a : parts.slice(0, apart).join("/");
  });
const getHome = ({ name }: Def): string => {
  const folders = [...speaks.get(name)!].map((path) => path.replace(/\/proofs(?:\/.*)?$/, ""));
  const own = folders.filter((path) => !path.startsWith("src/Shared"));
  return folders.length === 0 ? "Base only" : own.length === 0 ? "src/Shared" : own.length === 1 ? own[0]! : `between: ${getShared(own)}`;
};
const homes = getGroups(foreign, getHome);
write(
  "foreign.txt",
  homes.map(({ key, defs: group }) => `${key}: ${group.length} defs, ${getKb(getSum(group))}\n${getTable(group.toSorted((a, b) => b.size - a.size).slice(0, SHOWN))}`).join("\n\n"),
);

const hasMine = ({ defs: group }: Group): boolean => group.length > 1 && group.some(isMine);
const proofs = defs.filter(({ isType, value }) => !isType && value !== undefined);
// the defs that a cheap key leaves as possible twins of one of the module
const getNear = (getKey: (def: Def) => string): readonly Def[] => getGroups(proofs, getKey).filter(hasMine).flatMap(({ defs: group }) => group);
const near = getNear(({ weight }) => weight);
const stated = getGroups(
  getNear(({ weight }) => weight.split(" ")[0]!),
  (def) => (JSON.stringify(def.type, (key, value) => (SKIPPED.has(key) ? undefined : value)).includes('"Eql"') ? getExact(def, def.type) : undefined),
).filter(hasMine);
const equal = getGroups(near, (def) => getExact(def, [def.type, def.value])).filter(hasMine);
write(
  "twins.txt",
  [["the same statement", stated] as const, ["the same type and body", equal] as const]
    .map(([title, groups]) => `${title}: ${groups.length} groups\n\n${groups.slice(0, SHOWN).map((group) => getTable(group.defs)).join("\n\n")}`)
    .join("\n\n"),
);

const shapes = getGroups(near.filter(({ size }) => size >= SHAPE_NODES * 4), (def) => getShape(def, [def.type, def.value])).filter(hasMine);
write("shapes.txt", shapes.slice(0, SHOWN).map(({ defs: group }) => `${group.length} defs, ${getKb(getSum(group))}\n${getTable(group)}`).join("\n\n"));

const types = getGroups(defs.filter(({ isType }) => isType), (def) =>
  // records are alike too often: they have to hold the same types
  (def.value as readonly Term[]).length > 1 ? getShape(def, [def.type, def.value]) : getExact(def, [def.type, def.value]),
).filter(({ defs: group }) => group.length > 1);
write("types.txt", types.map(({ defs: group }) => getTable(group)).join("\n\n"));

const binders = [...Map.groupBy(mine.filter(({ isType }) => !isType).flatMap(({ type }) => getBinders(type)), String)]
  .map(([binder, uses]) => ({ binder, count: uses.length }))
  .sort((a, b) => b.count * b.binder.length - a.count * a.binder.length);
write("plumbing.txt", binders.slice(0, SHOWN).map(({ binder, count }) => `${String(count).padStart(6)}  ${binder.slice(0, 200)}`).join("\n"));

const costs = defs.toReversed().reduce<Map<string, number>>((all, { name }) => all.set(name, 0), new Map());
defs.forEach(({ name, size }) => {
  const addUp = (at: string | undefined): void => {
    if (at === undefined || at === "") return;
    costs.set(at, costs.get(at)! + size);
    addUp(dominators.get(at));
  };
  if (dominators.has(name)) addUp(name);
});
write(
  "cost.txt",
  mine.toSorted((a, b) => costs.get(b.name)! - costs.get(a.name)!).slice(0, SHOWN).map((def) => `  ${String(costs.get(def.name)).padStart(8)}  ${def.file}  ${def.short}`).join("\n"),
);

const proofUses = defs.filter(({ isProof }) => isProof).reduce((all, { refs, size }) => {
  refs.forEach((ref) => all.set(ref, (all.get(ref) ?? 0) + size));
  return all;
}, new Map<string, number>());
write(
  "uses.txt",
  mine.filter(({ isProof }) => !isProof).toSorted((a, b) => (proofUses.get(b.name) ?? 0) - (proofUses.get(a.name) ?? 0)).map((def) => `  ${String(proofUses.get(def.name) ?? 0).padStart(8)}  ${def.file}  ${def.short}`).join("\n"),
);

const getExtra = (groups: readonly Group[]): number => groups.reduce((sum, { defs: group }) => sum + getSum(group) - Math.max(...group.map(({ size }) => size)), 0);
const summary = [
  `book: ${defs.length} defs, ${getKb(getSum(defs))}`,
  `module: ${mine.length} defs, ${getKb(getSum(mine))}, of which proofs ${getKb(getSum(mine.filter(({ isProof }) => isProof)))}`,
  `signatures: ${getKb(mine.reduce((sum, { signature }) => sum + signature, 0))}`,
  `dead: ${dead.length} defs, ${getKb(getSum(dead))}`,
  `foreign: ${foreign.length} defs, ${getKb(getSum(foreign))}`,
  ...homes.map(({ key, defs: group }) => `  ${getKb(getSum(group)).padStart(10)}  ${String(group.length).padStart(5)}  ${key}`),
  `proven twice: ${stated.length} groups, ${getKb(getExtra(stated))} more than one of each`,
  `equal: ${equal.length} groups, ${getKb(getExtra(equal))} more than one of each`,
  `same shape: ${shapes.length} groups, ${getKb(getExtra(shapes))} more than one of each`,
  `types with the same constructors: ${types.length} groups`,
  `parameters: ${binders.reduce((sum, { count }) => sum + count, 0)}, of which different ${binders.length}`,
].join("\n");
write("summary.txt", summary);
console.log(summary);
