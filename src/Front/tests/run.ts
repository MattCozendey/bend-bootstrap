// run.ts [FILE.bend ..]: a test of kind b of src/front.wasm, against a source that we do not own: `bend -o`. No
// law can replace it, since the kernel has no source syntax.
//
// Each file is given to both. When `bend -o` writes a book, ours must have the same bytes: the same defs, with
// the same names, in the same order. When `bend -o` refuses the file, or says that it is out of the kernel's
// scope, ours must refuse it too. Without files: those of bend/tests and bend/demos, Base, and each file of src/ that
// no other file imports, but for src/main.bend, whose 37 MB of source with all proofs take too long for now.
//
// It prints each file that differs, with the first defs that do, and exits with 1 when there is one. It uses
// THREADS processes (default: one per core).

// imports

import { mkdtempSync, readFileSync, realpathSync, rmSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { basename, dirname, join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { REPO } from "../../Shared/shared.ts";
import { getBook, getDefs } from "../../Solver/scripts/bytes.ts";
import { FRONT, type Outcome, tryOutcome } from "../host.ts";

// types

// what this uses of bend/bend2/bend.ts and of bend/bend2/safe.ts, which are not ours to type-check
type Book = { readonly hols: number };
type Bend = {
  readonly book_nil: () => Book;
  readonly book_load: (book: Book, file: string, ns: string, seen: Map<string, string | null>) => Promise<unknown>;
  readonly book_valid: (book: Book, done: number) => void;
};
type Safe = { readonly safe_emit: (book: Book, out: string) => readonly string[] };

// constants

const THREADS = Math.max(1, Math.trunc(Number(process.env.THREADS)) || availableParallelism());
const BASE = realpathSync(join(REPO, "bend/bend2/base.bend"));
const MAIN_SOURCE = join(REPO, "src/main.bend");
// how many defs that differ a line shows
const SHOWN = 5;
// a process with this in its env compares the files of its standard input
const SHARE = "FRONT_TEST_SHARE";
// the token after each def of a book, and the one of a letter (src/Book/impl.bend)
const [DEFS, LETTER] = [12, 6];
const UNIT = 2;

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

// the defs of a book: the name and the bytes of each
const getParts = (book: Uint8Array): ReadonlyMap<string, Buffer> => {
  const bytes = Buffer.from(book);
  const ends = Array.from({ length: bytes.length / UNIT }, (_, i) => i * UNIT).filter((at) => bytes[at] === DEFS);
  return new Map(
    ends.map((end, i) => {
      const part = bytes.subarray((ends[i - 1] ?? 0) + UNIT, end);
      const units = Array.from({ length: part.length / UNIT - 1 }, (_, j) => (j + 1) * UNIT);
      const size = units.findIndex((at) => part[at] !== LETTER);
      return [units.slice(0, size).map((at) => String.fromCharCode(part[at + 1] ?? 0)).reverse().join(""), part];
    }),
  );
};

// how our answer differs from the reference's, or nothing
const getDifference = (theirs: Outcome, ours: Outcome): string | undefined => {
  if ("refused" in theirs) return "refused" in ours ? undefined : `we accept it, and bend does not: ${theirs.refused}`;
  if ("refused" in ours) return `we refuse it: ${ours.refused}`;
  if (Buffer.compare(theirs.bytes, ours.bytes) === 0) return undefined;
  const [a, b] = [getParts(theirs.bytes), getParts(ours.bytes)];
  const names = [...new Set([...a.keys(), ...b.keys()])].filter((name) => !a.get(name)?.equals(b.get(name) ?? Buffer.of()));
  return names.length === 0 ? "the order of the defs" : `${names.length} of ${a.size} defs: ${names.slice(0, SHOWN).join(", ")}`;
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

// compares the files, and prints a line for each: the difference, or nothing, after the file
const compare = async (files: readonly string[]): Promise<void> => {
  const module = new WebAssembly.Module(readFileSync(FRONT));
  const bend = (await getModule("bend.ts")) as Bend;
  const safe = (await getModule("safe.ts")) as Safe;
  const scratch = mkdtempSync(join(tmpdir(), "front-test-"));
  for (const file of files) {
    const difference = getDifference(await getReference(bend, safe, file, scratch), tryOutcome(module, "B", file));
    // the memory of the instance goes now, and not some files later
    Bun.gc(true);
    console.log(JSON.stringify([file, difference ?? ""]));
  }
  rmSync(scratch, { recursive: true });
};

const isPair = (row: unknown): row is readonly [string, string] => Array.isArray(row) && row.length === 2;

const getShare = async (files: readonly string[]): Promise<readonly (readonly [string, string])[]> => {
  const child = Bun.spawn(["sh", "-c", 'ulimit -s 1953125; exec "$0" "$1"', process.execPath, import.meta.path], {
    env: { ...process.env, [SHARE]: "1", BUN_JSC_maxPerThreadStackUsage: "2000000000" },
    stdin: Buffer.from(files.join("\n")),
    stdout: "pipe",
    stderr: "inherit",
  });
  const rows = (await new Response(child.stdout).text()).split("\n").filter((line) => line !== "").map((line): unknown => JSON.parse(line)).filter(isPair);
  const done = new Set(rows.map(([file]) => file));
  return [...rows, ...files.filter((file) => !done.has(file)).map((file) => [file, "no answer: its process ended"] as const)];
};

// side effects

if (process.env[SHARE] === "1") await compare((await Bun.stdin.text()).split("\n").filter((file) => file !== ""));
else {
  const given = process.argv.slice(2).map((file) => realpathSync(file));
  const files = given.length > 0 ? given : getFiles();
  const start = performance.now();
  const rows = (await Promise.all(Array.from({ length: Math.min(THREADS, files.length) }, (_, i) => getShare(files.filter((_, j) => j % THREADS === i))))).flat();
  const wrong = rows.filter(([, difference]) => difference !== "");
  wrong.forEach(([file, difference]) => console.log(`${file}: ${difference}`));
  console.log(`${files.length} files, ${wrong.length} different, ${Math.round((performance.now() - start) / 1000)} s`);
  process.exit(wrong.length > 0 ? 1 : 0);
}
