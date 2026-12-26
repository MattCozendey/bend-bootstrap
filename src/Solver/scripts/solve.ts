// Asks the solver's program (src/Solver/Program/main.bend) about the book of a .bendtt file, in one live session: whether defs
// are proven, with the bodies that it finds for holes, or with its hints. It writes to no file of the caller.
//
//   [FUEL=n] [PASSES=n] [PROGRAM=solver.wasm] bun src/Solver/scripts/solve.ts BOOK.bendtt [STEP...]
//
// The steps go in their order. Without one, each line of the standard input is a step, so an agent can go on with a session
// after it has read what came before:
//
//   hole:NAME,...     the solver is to find the bodies of these defs. What the book has for them says nothing
//   put:FILE          the defs of this .bendtt file take the places of the ones with their names, or come at the end
//   goal:FILE         the same, and they are holes
//   before:NAME:FILE  the same as put, but a new def comes before the def NAME
//   drop:NAME,...     these defs go
//   ask:NAME,...      is each of these defs proven, with all that it rests on?
//   ask               the same of each def of the book
//
//   bun src/Solver/scripts/solve.ts prog.bendtt hole:add.zero ask:add.zero put:lemma.bendtt ask
//
// A def is found, with the body of each hole that it rests on and the names of the other holes, which nothing checked, or
// refused, which no body for a hole can change, or unknown, with the hints of the solver: partial results, with what is
// still to find, bodies that are ruled out, and guesses.
// The exit code is 1 when the last ask did not find each def.
//
// FUEL: that of a page of answers (default 20000); more of it searches longer for a body. PASSES: how many pages a question
// gets at most (default 16). PROGRAM: the compiled program; without it, it is made of the source of today, once for each
// state of it, which takes a minute. The kernel is the authority: a found is no verdict of it.

// imports

import { existsSync, mkdirSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { getSession, getTurn } from "../../Session/host.ts";
import { getBend, getInputsHash, MAIN, REPO, run, runModule } from "../../Shared/shared.ts";
import { getAnswers, getReaches, sendBook, type Turn } from "./ask.ts";
import { getBook, getDefs } from "./bytes.ts";
import { type Change, type Def, getChanged, getEdit, getRefusal, type Hint, type Instance, isRefusal, type Name, type Reaches, readBook, readRefs, type Row, type Term } from "./protocol.ts";
import { getHintText, getTermText } from "./show.ts";

// types

// a def of the text, which is read only when it shows, or one of an edit or a hint
type Kept = ReturnType<typeof getDefs>[number] | Def;
// isFound: the last ask found each def
type State = { readonly instance: Instance<Kept>; readonly isFound: boolean };

// constants

const USAGE = "usage: bun src/Solver/scripts/solve.ts BOOK.bendtt [hole:NAME,... | put:FILE | goal:FILE | before:NAME:FILE | drop:NAME,... | ask[:NAME,...]]...";
const FOLDER = join(REPO, ".cache/solver");
const EFFORT = { fuel: Number(process.env.FUEL ?? 20_000), passes: Number(process.env.PASSES ?? 16) };
// how many names a line has that only counts them
const SHOWN = 10;

// functions

// the compiled program of the source of today
const getProgram = (): string => {
  const program = join(FOLDER, `${getInputsHash()}.wasm`);
  if (existsSync(program)) return program;
  console.error("the solver's program is compiled, which takes a minute");
  mkdirSync(FOLDER, { recursive: true });
  const at = (end: string): string => join(FOLDER, `${process.pid}.${end}`);
  run(getBend(join(REPO, "src/Solver/Program/main.bend"), at("bendtt")));
  writeFileSync(at("book"), getBook(getDefs(readFileSync(at("bendtt")))));
  runModule(MAIN, at("book"), at("wasm"));
  renameSync(at("wasm"), program);
  ["bendtt", "book"].forEach((end) => rmSync(at(end)));
  return program;
};

const getDef = (def: Kept): Def => {
  if ("type" in def) return def;
  const [read] = readBook(getBook([def]));
  if (read === undefined) throw Error(`no def in the bytes of ${def.name}`);
  return read;
};

const getRefs = (terms: readonly Term[]): readonly Name[] => Array.from(JSON.stringify(terms).matchAll(/"Ref","([^"]*)"/g), ([, name = ""]) => name);

const getNames = (list: string): readonly Name[] => list.split(",").filter((name) => name !== "");

const getCount = (names: readonly Name[]): string => `${names.slice(0, SHOWN).join(", ")}${names.length > SHOWN ? `, and ${names.length - SHOWN} more` : ""}`;

const getBookReaches = ({ defs, holes }: Instance<Kept>): Reaches =>
  getReaches(() => {
    const open = new Set(holes);
    const texts = defs.flatMap((def) => ("bytes" in def && !open.has(def.name) ? [def] : []));
    const others = defs.filter((def) => !("bytes" in def) || open.has(def.name)).map(getDef);
    return [
      ...readRefs(texts.map(({ bytes }) => bytes)),
      ...others.map(({ name, type, body }) => [name, getRefs(open.has(name) ? [type] : [type, body])] as const),
    ];
  });

// The bodies in the world of the holes that the def rests on. The world has one for each other hole too, but the word found
// says nothing of it (found_one of src/Solver/Whole/Program.lean)
const getBodies = ({ defs, holes }: Instance<Kept>, name: Name, world: readonly Term[], isAll: boolean): string => {
  const bodies = new Map(holes.map((hole, i) => [hole, world[i]]));
  const kept = new Map(defs.map((def) => [def.name, def]));
  // a set gives also what comes in while its items are gone through
  const rests = new Set([name]);
  for (const one of rests) {
    const def = kept.get(one);
    if (def === undefined) continue;
    const { type, body } = getDef(def);
    getRefs([type, bodies.get(one) ?? body]).forEach((ref) => rests.add(ref));
  }
  const others = holes.filter((hole) => !rests.has(hole));
  return [
    ...holes.flatMap((hole) => (rests.has(hole) && bodies.has(hole) ? [`\n  ${hole} =\n    ${getTermText(bodies.get(hole) as Term)}`] : [])),
    // of the whole book, each of them has a line of its own
    ...(isAll || others.length === 0 ? [] : [`\n  not part of this answer, not checked: ${getCount(others)}`]),
  ].join("");
};

// a hint that names another def than this one is not about it
const isAbout = (hint: Hint<Kept>, name: Name): boolean => !("name" in hint) || hint.name === name || ("by" in hint && hint.by === name);

const getHints = (hints: readonly Hint<Kept>[], name: Name, reaches: Reaches): string => {
  const isStray = (hint: Hint<Kept>): boolean => isRefusal(hint) && "name" in hint && !reaches(name, hint.name);
  const texts = hints.map((hint) => `${getHintText(hint, getDef)}${isStray(hint) ? `\n  only a hint: nothing shows that ${name} rests on it` : ""}`);
  return [...new Set(texts)].map((text) => `\n  ${text.replaceAll("\n", "\n  ")}`).join("");
};

// what the rows say of the defs of these names. isAll: of the whole book, so the many that say nothing new are only counted
const getReport = (instance: Instance<Kept>, names: readonly Name[], rows: readonly Row<Kept>[], reaches: Reaches, isAll: boolean): string => {
  const holes = new Set(instance.holes);
  const all = names.flatMap((name, i) => {
    const row = rows[i];
    return row === undefined ? [] : [{ name, row, refusal: row.verdict === "unknown" ? getRefusal(row, name, reaches) : undefined }];
  });
  const found = all.filter(({ row }) => row.verdict === "found");
  const [refused, unknown] = [all.filter(({ row, refusal }) => row.verdict === "none" || refusal !== undefined), all.filter(({ row, refusal }) => row.verdict === "unknown" && refusal === undefined)];
  // the others rest on one of these
  const isOwn = ({ name, refusal }: (typeof all)[number]): boolean => !isAll || refusal === undefined || isAbout(refusal, name);
  const rest = refused.filter((one) => !isOwn(one)).map(({ name }) => name);
  return [
    ...found.filter(({ name }) => !isAll || holes.has(name)).map(({ name, row }) => `found ${name}${getBodies(instance, name, row.worlds[0] ?? [], isAll)}`),
    ...refused.filter(isOwn).map(({ name, row }) => `refused ${name}${getHints(isAll ? row.hints.filter((hint) => isAbout(hint, name)) : row.hints, name, reaches)}`),
    ...(rest.length === 0 ? [] : [`refused, since they rest on these: ${getCount(rest)}`]),
    ...unknown.map(({ name, row }) => `unknown ${name}${getHints(row.hints, name, reaches)}`),
    `${found.length} found, ${refused.length} refused, ${unknown.length} unknown`,
  ].join("\n");
};

// the changes of a step that is no ask
const getChanges = ({ defs }: Instance<Kept>, verb: string, rest: string): readonly Change[] => {
  const take = (name: Name): Def => {
    const def = defs.find((def) => def.name === name);
    if (def === undefined) throw Error(`the book has no def ${name}`);
    return getDef(def);
  };
  const read = (file: string): readonly Def[] => readBook(getBook(getDefs(readFileSync(file))));
  if (verb === "hole") return getNames(rest).map((name) => ({ kind: "put", def: take(name), isHole: true }));
  if (verb === "drop") return getNames(rest).map((name) => ({ kind: "drop", name: take(name).name }));
  if (verb === "put" || verb === "goal") return read(rest).map((def) => ({ kind: "put", def, isHole: verb === "goal" }));
  const at = rest.indexOf(":");
  if (verb !== "before" || at === -1) throw Error(USAGE);
  const next = take(rest.slice(0, at)).name;
  return read(rest.slice(at + 1)).map((def) => ({ kind: "before", def, next, isHole: false }));
};

const doStep = (turn: Turn, { instance, isFound }: State, step: string): State => {
  const at = `${step}:`.indexOf(":");
  const [verb, rest] = [step.slice(0, at), step.slice(at + 1)];
  if (verb === "ask") {
    const names = rest === "" ? [...new Set(instance.defs.map(({ name }) => name))] : getNames(rest);
    const reaches = getBookReaches(instance);
    const rows = getAnswers(turn, instance, names, reaches, EFFORT);
    console.log(getReport(instance, names, rows, reaches, rest === ""));
    return { instance, isFound: rows.every(({ verdict }) => verdict === "found") };
  }
  const changes = getChanges(instance, verb, rest);
  changes.forEach((change) => turn(getEdit(change)));
  return { instance: changes.reduce<Instance<Kept>>(getChanged, instance), isFound };
};

// side effects

const [file, ...steps] = process.argv.slice(2);
if (file === undefined) {
  console.error(USAGE);
  process.exit(1);
}
const defs = getDefs(readFileSync(file));
const session = getSession(new WebAssembly.Module(readFileSync(process.env.PROGRAM ?? getProgram())));
const turn: Turn = (command) => getTurn(session, command);
const since = performance.now();
const say = (what: string, from: number): void => console.error(`[${((performance.now() - from) / 1000).toFixed(2)} s] ${what}`);
const [first = ""] = steps;
// the holes of a first step go with the book
const holes = first.startsWith("hole:") ? getNames(first.slice("hole:".length)) : [];
const missing = holes.filter((hole) => !defs.some(({ name }) => name === hole));
if (missing.length > 0) {
  console.error(`the book has no def ${missing.join(", ")}`);
  process.exit(1);
}
const book = getBook(defs);
sendBook(turn, (at, size) => book.subarray(at, at + size), holes);
say(`the book is read: ${defs.length} defs`, since);
let state: State = { instance: { defs, holes }, isFound: true };
const go = (step: string): void => {
  const from = performance.now();
  state = doStep(turn, state, step);
  say(step, from);
};
steps.slice(holes.length > 0 ? 1 : 0).forEach(go);
if (steps.length === 0) {
  for await (const line of console) {
    try {
      if (line.trim() !== "") go(line.trim());
    } catch (error) {
      // the session goes on after a step with a mistake in it
      console.error(String(error));
    }
  }
}
process.exit(state.isFound ? 0 : 1);
