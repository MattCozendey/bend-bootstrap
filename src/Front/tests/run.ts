// run.ts [FILE.bend ..]: a test of kind b of bin/front.wasm, against a source that we do not own: `bend -o`. No
// law can replace it, since the kernel has no source syntax.
//
// Each file is given to both. When `bend -o` writes a book, ours must say the same: each def of theirs is in ours, with
// an equal type and an equal body. Our solver judges that (same.bend), in a program that `bend -o` and bin/seed.wasm
// make, so bin/front.wasm has no part in its own judgement. When `bend -o` refuses the file, or says that it is out of the
// kernel's scope, ours must refuse it too. Without files: those of bend/tests and bend/demos, Base, and each file of src/ that
// no other file imports, but for src/main.bend, which takes each of the two minutes and ours the 4 GB of a WASM memory.
//
// The two number the copies of a template, and the groups of defs that call each other, in their own way. So those get
// their pairs from the places that use them, from the defs on that the source wrote, and no name says which two are the
// same. A copy that no such def uses has no part in the comparison: each of the two has checked it in its own book.
//
// It prints each file that differs, with the first defs that do, and exits with 1 when there is one. A file that both
// refuse is no evidence that ours reads it, so it counts those too. It uses THREADS processes (default: one per core).

// imports

import { mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { basename, dirname, join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { getBend, REPO, run, runModule, SEED } from "../../Shared/shared.ts";
import { getBook, getDefs } from "../../Solver/scripts/bytes.ts";
import { type Def, getBookBytes, type Name, readBook, type Term } from "../../Solver/scripts/protocol.ts";
import { FRONT, getResult, type Outcome, tryOutcome } from "../host.ts";
import { getLongBook } from "../short.ts";

// types

// what this uses of bend/bend2/bend.ts and of bend/bend2/safe.ts, which are not ours to type-check
type Book = { readonly hols: number };
type Bend = {
  readonly book_nil: () => Book;
  readonly book_load: (book: Book, file: string, ns: string, seen: Map<string, string | null>) => Promise<unknown>;
  readonly book_valid: (book: Book, done: number) => void;
};
type Safe = { readonly safe_emit: (book: Book, out: string) => readonly string[] };
type Defs = ReadonlyMap<Name, Def>;
// a name of theirs, and the one of ours at the same place
type Pair = readonly [Name, Name];
// a file, how the two differ on it, and whether both refuse it
type Row = readonly [string, string, boolean];

// constants

const THREADS = Math.max(1, Math.trunc(Number(process.env.THREADS)) || availableParallelism());
const BASE = realpathSync(join(REPO, "bend/bend2/base.bend"));
const MAIN_SOURCE = join(REPO, "src/main.bend");
// how many defs that differ a line shows
const SHOWN = 5;
// the size of a book, for same.bend
const SIZE_BYTES = 4;
// a process with this in its env compares the files of its standard input, with the program there that judges two books
const SHARE = "FRONT_TEST_SHARE";
// the names that the two give to a copy, to a group, and to the value of a ~ parameter where its template is checked
const IS_COPY = /_7e_|\.group(_\d+)?$|\.q[012v]+(_\d+)?$/;
// a line of same.bend for a def that only theirs has
const IS_MISSING = /^-/;

// functions

const getModule = (file: string): Promise<unknown> => import(pathToFileURL(join(REPO, "bend/bend2", file)).href);

const getWhy = (error: unknown): string => {
  const { exp } = (error ?? {}) as { readonly exp?: unknown };
  return typeof exp === "string" ? exp : exp === undefined ? String(error) : "a type";
};

// what `bend FILE -o` does, with the bytes of the book that it writes
const getReference = async (bend: Bend, safe: Safe, file: string, scratch: string): Promise<Outcome> => {
  const book = bend.book_nil();
  const seen = new Map<string, string | null>();
  const laws = join(dirname(file), "LAWS.bend");
  try {
    await bend.book_load(book, file, "", seen);
    if (basename(file) === "PROOF.bend" && (await Bun.file(laws).exists()) && !seen.has(realpathSync(laws))) return { refused: "no laws" };
    bend.book_valid(book, 0);
  } catch (error) {
    return { refused: getWhy(error) };
  }
  if (book.hols > 0) return { refused: "a hole, or an open law" };
  const out = join(scratch, "reference.bendtt");
  const [why] = safe.safe_emit(book, out);
  return why === undefined ? { bytes: getBook(getDefs(readFileSync(out))) } : { refused: why.trim() };
};

const getByName = (bytes: Uint8Array): Defs => new Map(readBook(bytes).map((def) => [def.name, def]));

const isTerm = (part: unknown): part is Term => Array.isArray(part);

// the terms in a term
const getParts = (term: Term): readonly Term[] => (term[0] === "Enu" ? [] : term.slice(1).filter(isTerm));

const getRefs = (term: Term): readonly Name[] => (term[0] === "Ref" ? [term[1]] : getParts(term).flatMap(getRefs));

// the names at the same place in both terms, as far as the two have one shape
const getPairs = (their: Term, our: Term | undefined): readonly Pair[] => {
  if (our === undefined || their[0] !== our[0]) return [];
  if (their[0] === "Ref") return [[their[1], our[1] as Name]];
  const parts = getParts(our);
  return getParts(their).flatMap((part, i) => getPairs(part, parts[i]));
};

// the defs of ours that those of theirs are paired with, from the pairs next on
const getPaired = (theirs: Defs, ours: Defs, next: readonly Pair[], paired: ReadonlyMap<Name, Name> = new Map()): ReadonlyMap<Name, Name> => {
  const fresh = new Map(next.filter(([their, our]) => !paired.has(their) && theirs.has(their) && ours.has(our)));
  if (fresh.size === 0) return paired;
  const found = [...fresh].flatMap(([their, our]) => {
    const [a, b] = [theirs.get(their), ours.get(our)];
    return a === undefined || b === undefined ? [] : [...getPairs(a.type, b.type), ...getPairs(a.body, b.body)];
  });
  return getPaired(theirs, ours, found, new Map([...paired, ...fresh]));
};

// the defs that those of the names use, and they themselves
const getUsed = (defs: Defs, next: readonly Name[], used: ReadonlySet<Name> = new Set()): ReadonlySet<Name> => {
  const fresh = [...new Set(next)].filter((name) => !used.has(name) && defs.has(name));
  if (fresh.length === 0) return used;
  return getUsed(defs, fresh.flatMap((name) => [defs.get(name)].flatMap((def) => (def === undefined ? [] : [...getRefs(def.type), ...getRefs(def.body)]))), new Set([...used, ...fresh]));
};

// a term of ours with the names of theirs. their: the term at the same place there, whose name goes first
const getRenamed = (our: Term, their: Term | undefined, isPair: (their: Name, our: Name) => boolean, getName: (our: Name) => Name): Term => {
  const same = their?.[0] === our[0] ? their : undefined;
  if (our[0] === "Ref") return ["Ref", same?.[0] === "Ref" && isPair(same[1], our[1]) ? same[1] : getName(our[1])];
  if (our[0] === "Enu") return our;
  const parts = same === undefined ? [] : same.slice(1);
  return our.map((part, i) => {
    const other = parts[i - 1];
    return isTerm(part) ? getRenamed(part, isTerm(other) ? other : undefined, isPair, getName) : part;
  }) as unknown as Term;
};

// both books, with one name for each two defs that have to be the same
const getNamed = (theirBytes: Uint8Array, ourBytes: Uint8Array): readonly (readonly Def[])[] => {
  const [theirs, ours] = [getByName(theirBytes), getByName(ourBytes)];
  const [theirRoots = [], ourRoots = []] = [theirs, ours].map((defs) => [...defs.keys()].filter((name) => !IS_COPY.test(name)));
  const paired = getPaired(theirs, ours, theirRoots.map((name) => [name, name]));
  const back = new Map([...paired].map(([their, our]) => [our, their]));
  // a def that has no pair gets a name that no book has
  const getName = (our: Name): Name => back.get(our) ?? (theirs.has(our) || ours.has(our) ? `\x01${our}` : our);
  const isPair = (their: Name, our: Name) => paired.get(their) === our;
  const get = (name: Name, def: Def, their?: Def): Def => ({
    ...def,
    name,
    type: getRenamed(def.type, their?.type, isPair, getName),
    body: getRenamed(def.body, their?.body, isPair, getName),
  });
  const [theirUsed, ourUsed] = [getUsed(theirs, theirRoots), getUsed(ours, ourRoots)];
  return [
    [...theirs.values()].filter(({ name }) => theirUsed.has(name)),
    [
      ...[...paired].flatMap(([their, our]) => [ours.get(our)].flatMap((def) => (def === undefined ? [] : [get(their, def, theirs.get(their))]))),
      ...[...ours.values()].filter(({ name }) => ourUsed.has(name) && !back.has(name)).map((def) => get(getName(def.name), def)),
    ],
  ];
};

// how the book of ours differs from theirs, or nothing. same: the program of same.bend
const getDifference = (same: WebAssembly.Module, theirs: Outcome, ours: Outcome): string | undefined => {
  if ("refused" in theirs) return "refused" in ours ? undefined : `we accept it, and bend does not: ${theirs.refused}`;
  if ("refused" in ours) return `we refuse it: ${ours.refused}`;
  if (Buffer.compare(theirs.bytes, ours.bytes) === 0) return undefined;
  const [a = "", b = ""] = getNamed(theirs.bytes, ours.bytes).map(getBookBytes);
  const size = Buffer.alloc(SIZE_BYTES);
  size.writeUInt32BE(a.length);
  const result = getResult(same, Buffer.concat([size, Buffer.from(a + b, "latin1")]));
  if ("refused" in result) return `the two books are not compared: ${result.refused}`;
  // a copy that only theirs has is no difference by itself: the body that uses it is judged
  const lines = Buffer.from(result.bytes).toString("latin1").split("\n").filter((line) => line !== "" && !(IS_MISSING.test(line) && IS_COPY.test(line)));
  return lines.length === 0 ? undefined : `${lines.length} defs: ${lines.slice(0, SHOWN).join(", ")}`;
};

// the files of src/ that no other one imports
const getRoots = (): readonly string[] => {
  const files = [...new Bun.Glob("src/**/*.bend").scanSync({ cwd: REPO })].map((file) => join(REPO, file));
  const imported = new Set(files.flatMap((file) => [...readFileSync(file, "utf8").matchAll(/^import\s+(\S+\.bend)/gm)].map(([, to = ""]) => resolve(dirname(file), to))));
  return files.filter((file) => file !== MAIN_SOURCE && !imported.has(file)).toSorted();
};

const getFiles = (): readonly string[] => [
  ...[...new Bun.Glob("bend/{tests,demos}/**/*.bend").scanSync({ cwd: REPO })].map((file) => join(REPO, file)).toSorted(),
  BASE,
  ...getRoots(),
];

// compares the files, and prints a line for each: the file, the difference or nothing, and whether both refuse it
const compare = async (files: readonly string[], program: string): Promise<void> => {
  const module = new WebAssembly.Module(readFileSync(FRONT));
  const same = new WebAssembly.Module(readFileSync(program));
  const bend = (await getModule("bend.ts")) as Bend;
  const safe = (await getModule("safe.ts")) as Safe;
  const scratch = mkdtempSync(join(tmpdir(), "front-test-"));
  for (const file of files) {
    const theirs = await getReference(bend, safe, file, scratch);
    const short = tryOutcome(module, "B", file);
    const ours = "refused" in short ? short : { bytes: getLongBook(short.bytes) };
    const refused = "refused" in theirs && "refused" in ours;
    // the memory of the instance goes now, and not some files later
    Bun.gc(true);
    console.log(JSON.stringify([file, getDifference(same, theirs, ours) ?? "", refused]));
  }
  rmSync(scratch, { recursive: true });
};

const isRow = (row: unknown): row is Row => Array.isArray(row) && row.length === 3;

const getShare = async (files: readonly string[], program: string): Promise<readonly Row[]> => {
  const child = Bun.spawn(["sh", "-c", 'ulimit -s 1953125; exec "$0" "$1"', process.execPath, import.meta.path], {
    env: { ...process.env, [SHARE]: program, BUN_JSC_maxPerThreadStackUsage: "2000000000" },
    stdin: Buffer.from(files.join("\n")),
    stdout: "pipe",
    stderr: "inherit",
  });
  const rows = (await new Response(child.stdout).text()).split("\n").filter((line) => line !== "").map((line): unknown => JSON.parse(line)).filter(isRow);
  const done = new Set(rows.map(([file]) => file));
  return [...rows, ...files.filter((file) => !done.has(file)).map((file) => [file, "no answer: its process ended", false] as const)];
};

// the program of same.bend, made in the folder
const getProgram = (folder: string): string => {
  const at = (file: string) => join(folder, file);
  run(getBend(join(import.meta.dirname, "same.bend"), at("same.bendtt")));
  writeFileSync(at("same.book"), getBook(getDefs(readFileSync(at("same.bendtt")))));
  runModule(SEED, at("same.book"), at("same.wasm"));
  return at("same.wasm");
};

// side effects

const share = process.env[SHARE];
if (share !== undefined) await compare((await Bun.stdin.text()).split("\n").filter((file) => file !== ""), share);
else {
  const given = process.argv.slice(2).map((file) => realpathSync(file));
  const files = given.length > 0 ? given : getFiles();
  const start = performance.now();
  const folder = mkdtempSync(join(tmpdir(), "front-test-"));
  const program = getProgram(folder);
  const rows = (await Promise.all(Array.from({ length: Math.min(THREADS, files.length) }, (_, i) => getShare(files.filter((_, j) => j % THREADS === i), program)))).flat();
  rmSync(folder, { recursive: true });
  const different = rows.filter(([, difference]) => difference !== "");
  different.forEach(([file, difference]) => console.log(`${file}: ${difference}`));
  console.log(`${files.length} files, ${different.length} different, ${rows.filter(([, , refused]) => refused).length} refused by both, ${Math.round((performance.now() - start) / 1000)} s`);
  process.exit(different.length > 0 ? 1 : 0);
}
