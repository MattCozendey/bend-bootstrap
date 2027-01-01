// cuts.ts WORK: finds what our book can do without, and lets our own solver say whether the rest still holds.
//
//   [HALF=first|second] [SAMPLE=n] [SEED=s] [BIG=1] bun tools/cuts.ts WORK            what it finds, as a table and in WORK/cuts.tsv
//   APPLY=folder [UNUSED=1] bun tools/cuts.ts WORK                the same, and writes the cuts of once and names into that folder of src
//
// It changes evidence only (tools/cuts/book.ts): defs that no program runs and no type speaks of, and no law. The book is a
// grammar, where a lemma is a rule and a call is its use, and the kinds are the ways in which a grammar is too large:
//
//   unused    a def that no law and no program rests on. It may be a result of its own, so only UNUSED=1 takes it out
//   once      a lemma with one call, whose body goes into the place of the call
//   names     a call that one proof has again and again, which gets a name
//   {==}      a proof that is {==}
//   same      a statement that an earlier lemma has, word for word
//   call      a proof that is one call of an earlier lemma, whose statement is more general
//   family    defs that are the same but for the names in them, so that one more general def could give all. No one judges these
//
// unused, once, names and family look at all of the evidence, the others at SAMPLE defs of each half, or at the largest with BIG=1.
// Each new body is judged from the statements of its lemmas alone (tools/cuts/judge.ts); a def with a body that is refused stays
// as it is. The verdict (tools/verdict.ts) still has to judge the book that comes out.
//
// The modules are split in two halves by the hash of their name, so that a change of the finder can be made on one of them, and
// measured on the other.

// imports

import { createHash } from "node:crypto";
import { cpSync, globSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { getArgs, getInputsHash, getPosixPath, getStamp, isKept, REPO } from "../src/Shared/shared.ts";
import type { Def, Name, Term } from "../src/Solver/scripts/protocol.ts";
import { type Book, getBookOf, getDefsOf, getSourceName } from "./cuts/book.ts";
import { getJudged } from "./cuts/judge.ts";
import { getInlined, getItems, getNamed, type Item } from "./cuts/source.ts";
import { getCall, getKey, getReflexive, getSkeleton, isSame, isStatement } from "./cuts/terms.ts";

// types

type Half = "first" | "second";
type Evidence = { readonly name: Name; readonly file: string; readonly half: Half; readonly item: Item };
type Found = { readonly kind: string; readonly def: Evidence; readonly saved: number; readonly how: string };
// what stands in the source: the new text of each def that changes, and in which def each lemma is that has gone
type Plan = { readonly texts: ReadonlyMap<Name, string>; readonly homes: ReadonlyMap<Name, Name>; readonly found: readonly Found[] };

// constants

const SRC = join(REPO, "src");
// what runs, by its source: the compiler, and the programs of our binaries
const PROGRAMS = ["main", "front", "server", "demand"];
const SAMPLE = Math.trunc(Number(process.env.SAMPLE)) || 150;
const SEED = process.env.SEED ?? "";
const BIG = process.env.BIG === "1";
const { APPLY } = process.env;
const UNUSED = process.env.UNUSED === "1";
// the lemmas that are tried for one statement
const TRIED = 8;
// in how many parts the changes are cut to find the one that has no book. All but one run at once, each with 4 GB
const PARTS = 3;
const HALVES: readonly Half[] = (["first", "second"] as const).filter((half) => (process.env.HALF ?? half) === half);
// where a refusal of the parser is. One at the first letter of a line is about what ends there
const PLACE = /src\/(\S+)\.bend:(\d+):(\d+): (.*)/;
const NAMED = /^Error: (\S+):(\S+): (.*)/;
const COMPILE = join(REPO, "tools/compile.ts");

// functions

const say = (line: string): void => console.log(`[${(performance.now() / 1000).toFixed(0)} s] ${line}`);

const getSum = <T>(items: readonly T[], getNumber: (item: T) => number): number => items.reduce((sum, item) => sum + getNumber(item), 0);

// why the source has no book, or undefined when out has it
const getRefusal = async (file: string, out: string, vars: Record<string, string>): Promise<string | undefined> => {
  const child = Bun.spawn([process.execPath, COMPILE, file, out], { env: { ...process.env, ...vars }, stdout: "ignore", stderr: "pipe" });
  const said = await new Response(child.stderr).text();
  return (await child.exited) === 0 ? undefined : said.trim();
};

// a module is a folder of src, and its proofs are part of it
const getHalf = (file: string): Half => {
  const module = file.replace(/\/[^/]*$/, "").replace(/\/proofs?(\/.*)?$/, "");
  return createHash("sha256").update(module).digest()[0]! % 2 === 0 ? "first" : "second";
};

const getSize = ({ item }: Evidence): number => item.text.length;

// how long the proof of a def is: its text without its name and its statement
const getProofSize = ({ item }: Evidence): number => item.text.length - item.sig;

const getEvidence = (book: Book, files: ReadonlyMap<string, ReadonlyMap<string, Item>>, laws: ReadonlySet<Name>): readonly Evidence[] =>
  book.names.flatMap((name) => {
    if (book.meaning.has(name) || laws.has(name)) return [];
    const [file = "", local = ""] = getSourceName(name).split(":");
    const items = files.get(file);
    const item = items?.get(local);
    // the def of a law that its own file states
    return item === undefined || items?.has(`law ${local}`) ? [] : [{ name, file, half: getHalf(file), item }];
  });

// the evidence that only evidence of this kind uses, or nothing
const getUnused = (book: Book, evidence: readonly Evidence[], isNamed: (def: Evidence) => boolean): readonly Evidence[] => {
  const unused = new Set<Name>();
  // a def comes after those that it uses, so its users are known when its turn comes
  return evidence.toReversed().filter((def) => {
    const isUnused = !isNamed(def) && book.getUsers(def.name).every((user) => unused.has(user));
    if (isUnused) unused.add(def.name);
    return isUnused;
  });
};

const getPlan = (book: Book, evidence: readonly Evidence[], files: ReadonlyMap<string, ReadonlyMap<string, Item>>, fixed: ReadonlySet<Name>, isNamed: (def: Evidence) => boolean): Plan => {
  const defs = new Map(evidence.map((def) => [def.name, def]));
  const items = new Map<Name, Item>();
  const homes = new Map<Name, Name>();
  const found: Found[] = [];
  const getNow = ({ name, item }: Evidence): Item => items.get(name) ?? item;
  for (const def of evidence.filter(({ half }) => HALVES.includes(half))) {
    const [user, other] = book.getUsers(def.name);
    const home = user === undefined || other !== undefined ? undefined : defs.get(user);
    if (home === undefined || home.file !== def.file || fixed.has(home.name) || isNamed(def)) continue;
    const [lemma, old] = [getNow(def), getNow(home)];
    const outcome = getInlined(old, lemma);
    if ("refused" in outcome) continue;
    const saved = lemma.text.length + "\n\n".length + old.text.length - outcome.text.length;
    if (saved <= 0) continue;
    items.set(home.name, { ...old, text: outcome.text });
    items.delete(def.name);
    homes.set(def.name, home.name);
    found.push({ kind: "once", def, saved, how: `into ${getSourceName(home.name)}` });
  }
  for (const def of evidence.filter(({ half }) => HALVES.includes(half))) {
    if (homes.has(def.name) || fixed.has(def.name)) continue;
    const old = getNow(def);
    const outcome = getNamed(old, new Set(files.get(def.file)!.keys()));
    if ("refused" in outcome) continue;
    items.set(def.name, { ...old, text: outcome.text });
    found.push({ kind: "names", def, saved: old.text.length - outcome.text.length, how: "" });
  }
  return { texts: new Map(Array.from(items, ([name, { text }]) => [name, text])), homes, found };
};

// writes the sources with the defs that change, and without those that go
const writeSources = (root: string, evidence: readonly Evidence[], texts: ReadonlyMap<Name, string>, isGone: (name: Name) => boolean): void => {
  const changed = Map.groupBy(evidence.filter(({ name }) => texts.has(name) || isGone(name)), ({ file }) => file);
  for (const [file, defs] of changed) {
    const path = join(root, `${file}.bend`);
    const text = defs.toSorted((a, b) => b.item.from - a.item.from).reduce((rest, { name, item: { from, to } }) => {
      if (!isGone(name)) return rest.slice(0, from) + texts.get(name)! + rest.slice(to);
      // the comment right above a def goes with it
      const above = /(?:(?<![^\n])#.*\n)*$/.exec(rest.slice(0, from))!;
      return rest.slice(0, above.index) + rest.slice(to).replace(/^\n+/, "");
    }, readFileSync(path, "utf8"));
    writeFileSync(path, `${text.trimEnd()}\n`);
  }
};

// the def that a refusal is about, by its file and its name, and what it says
const getRefused = (root: string, refusal: string): { readonly file: string; readonly local: string; readonly why: string } | undefined => {
  const place = PLACE.exec(refusal);
  if (place === null) {
    const [, file = "", local = "", why = ""] = NAMED.exec(refusal) ?? [];
    return file === "" ? undefined : { file, local, why };
  }
  const [, file = "", line, column, why = ""] = place;
  const lines = readFileSync(join(root, `${file}.bend`), "utf8").split("\n").slice(0, Number(line) - (column === "1" ? 1 : 0));
  const head = lines.findLast((text) => /^[^\s#]/.test(text)) ?? "";
  return { file, local: /^def ([^\s(:<]+)/.exec(head)?.[1] ?? "", why };
};

const getBest = (found: readonly Found[]): readonly Found[] =>
  [...Map.groupBy(found, ({ def }) => def.name).values()].map((some) => some.reduce((a, b) => (b.saved > a.saved ? b : a)));

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
mkdirSync(work, { recursive: true });
const inputs = getInputsHash();
const main = join(work, "cuts.bendtt");
const getReach = (program: string): string => join(work, `reach.${program}.bendtt`);
if (!isKept(main, inputs)) {
  const made = await Promise.all([
    getRefusal(join(SRC, "main.bend"), main, { UNCHECKED: "1" }),
    ...PROGRAMS.map((program) => getRefusal(join(SRC, `${program}.bend`), getReach(program), { REACH: "1" })),
  ]);
  const refusals = made.filter((refusal) => refusal !== undefined);
  if (refusals.length > 0) throw Error(refusals.join("\n"));
  writeFileSync(getStamp(main), inputs);
}

// two defs with one skeleton are the same but for names
const skeletons = new Map<string, Name[]>();
const book = getBookOf(main, PROGRAMS.flatMap((program) => getDefsOf(getReach(program)).names), (def) => {
  const key = `${Bun.hash(getSkeleton(def.type).join())} ${Bun.hash(getSkeleton(def.body).join())}`;
  const names = skeletons.get(key);
  if (names === undefined) skeletons.set(key, [def.name]);
  else names.push(def.name);
});
const sources = globSync("**/*.bend", { cwd: SRC }).map((path) => getPosixPath(path).slice(0, -".bend".length));
const files = new Map(sources.map((file) => [file, getItems(join(SRC, `${file}.bend`))]));
const laws = new Set(readFileSync(join(REPO, "frozen/laws.txt"), "utf8").split("\n").map((row) => row.split(" ")[0]!));
const evidence = getEvidence(book, files, laws);
// the words of the sources that are not in the book, such as tests. A def that one of them may name stays
const inBook = new Set(book.names.map((name) => getSourceName(name).split(":")[0]));
const outside = new Set(
  sources.filter((file) => !inBook.has(file)).flatMap((file) => readFileSync(join(SRC, `${file}.bend`), "utf8").match(/[A-Za-z_][\w.]*/g) ?? []).flatMap((word) => [...word.matchAll(/(?<=^|\.)[^.]/g)].map(({ index }) => word.slice(index))),
);
const isNamed = ({ item }: Evidence): boolean => outside.has(item.name);
const unused = getUnused(book, evidence, isNamed);
say(`${evidence.length} defs of ${book.names.length} are evidence, ${getSum(evidence, getSize)} bytes of source`);

// the cuts that are judged as terms
const sample = HALVES.flatMap((half) =>
  evidence.filter((def) => def.half === half).map((def) => [BIG ? -getSize(def) : Number(Bun.hash(def.name + SEED) % 2n ** 52n), def] as const).sort(([a], [b]) => a - b).slice(0, SAMPLE).map(([, def]) => def));
const lemmas = Map.groupBy(evidence, ({ name }) => getKey(book.get(name).type).join(" "));
const places = new Map(book.names.map((name, i) => [name, i]));
const asked = sample.flatMap((def) => {
  const { type, body, isOpaque } = book.get(def.name);
  if (!isStatement(type)) return [];
  const getFound = (kind: string, term: Term, how: string, size: number) =>
    isSame(term, body) ? [] : [{ found: { kind, def, how, saved: getProofSize(def) - size }, asked: { name: def.name, type, body: term, isOpaque } satisfies Def }];
  const [tag, left = "", right = ""] = getKey(type);
  const near = [left, "?"].flatMap((a) => [right, "?"].flatMap((b) => lemmas.get([tag, a, b].join(" ")) ?? []));
  // an earlier def does not rest on a later one
  const earlier = [...new Set(near)].filter(({ name }) => places.get(name)! < places.get(def.name)!);
  const calls = earlier.flatMap((lemma) => {
    const rule = book.get(lemma.name);
    const call = getCall(type, rule);
    // each part of the call is about a word
    return call === undefined ? [] : getFound(isSame(rule.type, type) ? "same" : "call", call, getSourceName(lemma.name), lemma.item.name.length + 4 * getSkeleton(call).length);
  });
  return [...getFound("{==}", getReflexive(type), "", "\n  {==}".length), ...calls.slice(0, TRIED)];
});
const answers = await getJudged(book, asked.map((question) => question.asked));
const proven = getBest(asked.filter(({ found }, i) => answers[i] && found.saved > 0).map(({ found }) => found));
say(`${asked.length} short proofs tried for ${sample.length} defs`);

// the families
const defs = new Map(evidence.map((def) => [def.name, def]));
const family = [...skeletons.values()].flatMap((names) => {
  const members = names.flatMap((name) => defs.get(name) ?? []).sort((a, b) => getSize(b) - getSize(a));
  const [first, ...rest] = members;
  if (first === undefined || rest.length === 0) return [];
  // the names of each member in the order of a walk. Places with the same names in each member are one parameter
  const words = members.map(({ name }) => getSkeleton(book.get(name).body, true).map((word) => (word === name ? "" : word)));
  const count = new Set(words[0]!.map((_, i) => words.map((own) => own[i]!)).filter((column) => new Set(column).size > 1).map((column) => column.join())).size;
  // the largest pays for the general def. A member stays as its statement and a call, with about 25 bytes for an argument
  return rest.map((def) => ({ kind: "family", def, saved: getProofSize(def) - 25 * (count + 1), how: getSourceName(first.name) })).filter(({ saved }) => saved > 0);
});

// the book of the sources with these changes, in a folder of its own, or why there is none
const getCut = async (folder: string, plan: Plan, isIn: (name: Name) => boolean): Promise<{ readonly out: string; readonly tree: string; readonly refusal: string | undefined }> => {
  const [tree, out] = [join(work, folder, "src"), join(work, folder, "cut.bendtt")];
  const getHome = (name: Name): Name => {
    const home = plan.homes.get(name);
    return home === undefined ? name : getHome(home);
  };
  rmSync(tree, { recursive: true, force: true });
  cpSync(SRC, tree, { recursive: true });
  writeSources(tree, evidence, new Map([...plan.texts].filter(([name]) => isIn(name))), (name) => plan.homes.has(name) && isIn(getHome(name)));
  return { out, tree, refusal: await getRefusal(join(tree, "main.bend"), out, { UNCHECKED: "1" }) };
};

// the def of these whose change has no book, for a refusal that does not say it
const getCulprit = async (plan: Plan, names: readonly Name[]): Promise<Name> => {
  if (names.length === 1) return names[0]!;
  const size = Math.ceil(names.length / PARTS);
  const parts = Array.from({ length: PARTS }, (_, i) => names.slice(i * size, (i + 1) * size)).filter((part) => part.length > 0);
  // the last part needs no run: when the others are right, it is that one
  const cuts = await Promise.all(parts.slice(0, -1).map((part, i) => getCut(`part${i}`, plan, (name) => part.includes(name))));
  return getCulprit(plan, parts[cuts.findIndex(({ refusal }) => refusal !== undefined)] ?? parts.at(-1)!);
};

// the cuts that are judged in the source: a def that is refused, by the parser or the judge, stays as it is, and the rest is made again
const fixed = new Set<Name>();
const right = new Map<Name, string>();
const getRight = async (): Promise<Plan> => {
  const plan = getPlan(book, evidence, files, fixed, isNamed);
  const { out, tree, refusal } = await getCut("tree", plan, () => true);
  if (refusal !== undefined) {
    const refused = getRefused(tree, refusal);
    const placed = evidence.find(({ file, item }) => file === refused?.file && item.name === refused.local);
    const name = placed !== undefined && plan.texts.has(placed.name) ? placed.name : await getCulprit(plan, [...plan.texts.keys()]);
    say(`${getSourceName(name)} stays: ${refusal}`);
    fixed.add(name);
    return getRight();
  }
  const cut = getDefsOf(out);
  const open = [...plan.texts].filter(([name, text]) => right.get(name) !== text);
  const judged = await getJudged(book, open.map(([name]) => ({ ...book.get(name), body: cut.get(name).body })));
  open.forEach(([name, text], i) => (judged[i] ? right.set(name, text) : fixed.add(name)));
  const refused = judged.filter((is) => !is).length;
  say(`${open.length} new proofs judged, ${refused} refused`);
  return refused === 0 ? plan : getRight();
};
const plan = await getRight();

const all = [...unused.map((def): Found => ({ kind: "unused", def, saved: getSize(def), how: "" })), ...plan.found, ...proven, ...family];
writeFileSync(join(work, "cuts.tsv"), all.toSorted((a, b) => b.saved - a.saved).map(({ kind, def, saved, how }) => `${[kind, def.half, saved, getSourceName(def.name), how].join("\t")}\n`).join(""));
const SAMPLED = new Set(["{==}", "same", "call"]);
console.table(
  ["unused", "once", "names", "{==}", "same", "call", "family"].flatMap((kind) =>
    HALVES.map((half) => {
      const some = all.filter((cut) => cut.kind === kind && cut.def.half === half);
      const tried = (SAMPLED.has(kind) ? sample : evidence).filter((def) => def.half === half);
      const [saved, bytes] = [getSum(some, (cut) => cut.saved), getSum(tried, getSize)];
      return { kind, half, defs: tried.length, bytes, cuts: some.length, saved, percent: Number(((100 * saved) / bytes).toFixed(2)) };
    }),
  ),
);

if (APPLY !== undefined) {
  const isIn = ({ file }: Evidence): boolean => file.startsWith(`${APPLY}/`);
  const gone = new Set([...plan.homes.keys(), ...(UNUSED ? unused.map(({ name }) => name) : [])]);
  writeSources(SRC, evidence.filter(isIn), plan.texts, (name) => gone.has(name));
  say(`the cuts of ${APPLY} are in src`);
}
