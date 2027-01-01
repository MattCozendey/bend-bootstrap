// An accepted book: a book of src/main.bend that the kernel accepted, or the solver of an accepted book before
// it. Only the solver and the compiler of such a book judge the next one, for a solver whose proof stands in the
// book that it judges proves nothing. Each book that joins is a step of Chain (src/Solver/Chain.lean).
//
// It is a folder, .cache/verdict/accepted/<hash of the book>, with
//
//   main.bendtt   the book
//   main.wasm     its compiler, compiled by itself
//   solver.bendtt the book of its solver, src/Solver/Program/main.bend
//   solver.wasm   its solver, compiled by main.wasm
//   record.json   the hash of each of these, who accepted the book, and which book of the kernel is the first
//
// That the book holds the laws of its solver and of its compiler is tested when it joins, and again before it judges
// when the Lean library is another one by then, since a yes rests on the theorems of today. The record then names that
// library, so each library tests a book once. A book takes about 300 MB,
// so only the KEPT last ones stay.
//
// bin/ has an accepted book too, for who has no such folder: bin/seed.wasm is its main.wasm, and bin/solver.wasm and
// bin/solver.json are its solver and its record. It has no text of the book, so it judges only with the Lean library of its
// record. tools/selfhost.ts writes it.
//
// What is trusted here:
// - The first compiler. Chain.first asks that the interpreter would write main.wasm for the kernel's book (README
//   2.5), and nothing tests that: bin/seed.wasm compiles that book, and the result compiles it again, which gives
//   that binary when bin/seed.wasm is right for the book that it came from. So bin/seed.wasm is trusted at the
//   start, as it is by tools/selfhost.ts: the interpreter ran for an older book, and each binary since then comes from
//   the one before it.
// - The folder, and bin/. A hash finds a file that changed, but who can write there can write a false record with
//   right hashes. So CI judges with a folder that a push to main kept, or else with the bin/ of the base, and makes the bin/ of
//   the commit again.
// - The engines. Each compile runs in two, bun's and node's, which must write the same bytes, as in tools/selfhost.ts.
// - That each session of a solver before it was sent the whole book: only a run with FRESH=1 lets a book join, since
//   no theorem speaks of a session that goes on from a snapshot.

// imports

import { createHash, randomUUID } from "node:crypto";
import { copyFileSync, existsSync, globSync, lstatSync, mkdirSync, readFileSync, renameSync, rmSync, statSync, writeFileSync } from "node:fs";
import { basename, dirname, join, resolve } from "node:path";
import type { getFront } from "../../Front/lower.ts";
import { type getBend, getFileHash, getLake, getPosixPath, HOST, REPO, type run, SEED } from "../../Shared/shared.ts";

// types

// the record. at: when the book joined. first: the hash of the kernel's book at the start of the chain. judge: that of
// the book whose solver judged this one, when it was not the kernel. library: the hash of the last Lean library that
// found its laws in it
type Joined = {
  readonly at: string;
  readonly hashes: Readonly<Record<string, string>>;
  readonly library: string;
  readonly first: string;
  readonly judge?: string;
};

// where the record of an accepted book is, and its files by their names in the record
type Place = { readonly record: string; readonly files: Readonly<Record<string, string>> };

// solver, compiler: its binaries. book: its hash. watch: getWatch of the Lean library from before its laws were tested
export type Accepted = {
  readonly place: Place;
  readonly solver: string;
  readonly compiler: string;
  readonly book: string;
  readonly first: string;
  readonly watch: string;
};

// constants

const FOLDERS = join(REPO, ".cache/verdict/accepted");
const FILES = ["main.bendtt", "main.wasm", "solver.bendtt", "solver.wasm"];
const RECORD = "record.json";
const [COMPILER, SOLVER] = ["main.wasm", "solver.wasm"] as const;
const BIN = {
  record: join(REPO, "bin/solver.json"),
  files: { [COMPILER]: SEED, [SOLVER]: join(REPO, "bin/solver.wasm") },
} satisfies Place;
const KEPT = 4;
// how the name of a folder begins that is not whole yet
const NEW = "new-";
const DAY_MS = 86_400_000;
const ENGINES = [process.execPath, "node"];

// functions

const getPlace = (folder: string): Place => ({
  record: join(folder, RECORD),
  files: Object.fromEntries(FILES.map((file) => [file, join(folder, file)])),
});

const getRecord = ({ record }: Place): Joined => JSON.parse(readFileSync(record, "utf8")) as Joined;

// it comes to its place when it is whole, since another run may read it
const writeRecord = ({ record }: Place, joined: Joined): void => {
  const file = join(dirname(record), `${NEW}${randomUUID()}`);
  writeFileSync(file, `${JSON.stringify(joined, undefined, 2)}\n`);
  renameSync(file, record);
};

// the files of the Lean library, the kernel and the version of Lean included
const getLibraryFiles = (): string[] =>
  ["src/**/*.lean", "bend/bend2/bendtt.lean", "lean-toolchain", "lakefile.lean", "lake-manifest.json"].flatMap((pattern) => globSync(pattern, { cwd: REPO })).map(getPosixPath).sort();

// a hash of these files, by what each one gives
const getHash = (files: readonly string[], get: (file: string) => Buffer | string): string =>
  files.reduce((hash, file) => hash.update(`${file}\0`).update(get(join(REPO, file))), createHash("sha256")).digest("hex");

// the same on each system: a checkout on Windows may have other line endings
const getLibrary = (): string => getHash(getLibraryFiles(), (file) => readFileSync(file, "utf8").replaceAll("\r\n", "\n"));

// a file, and the folders that it is in, below the repo: a/b/c gives a, a/b and a/b/c
const getPlaces = (file: string): string[] => file.split("/").map((_, i, parts) => parts.slice(0, i + 1).join("/"));

// when each file of the Lean library last changed, and each folder of it. No program can set this time back, so two
// equal ones say that the library was the same from the first to the second, also when somebody changed a file or
// moved a folder and then put it back
export const getWatch = (): string =>
  getHash([...new Set(getLibraryFiles().flatMap(getPlaces))], (file) => {
    const { ino, ctimeNs } = lstatSync(file, { bigint: true });
    return `${ino} ${ctimeNs}\0`;
  });

// the folders of the accepted books, the last one that joined first
const getFolders = (): string[] =>
  globSync(join(FOLDERS, "*", RECORD))
    .map((file) => dirname(file))
    .filter((folder) => !basename(folder).startsWith(NEW))
    .sort((a, b) => getRecord(getPlace(b)).at.localeCompare(getRecord(getPlace(a)).at));

// the files of an accepted book that are not what they were when it joined; another run may have removed it
export const getChanged = (place: Place): string[] => {
  if (!existsSync(place.record)) return [place.record];
  const { hashes } = getRecord(place);
  return Object.entries(place.files).flatMap(([name, file]) => (existsSync(file) && getFileHash(file) === hashes[name] ? [] : [file]));
};

// Lean's test that the book in the folder holds the laws; with a folder in work, it writes the pruned books there
const getLawTest = (folder: string, work = ""): Parameters<typeof run>[0] =>
  getLake(["lean", "src/Solver/scripts/Accept.lean", "--", "--tstack=4194304"], {
    BOOK: join(folder, "main.bendtt"),
    PROGRAM: join(folder, "solver.bendtt"),
    WORK: work,
  });

// the accepted book that judges: of the folder that ACCEPTED names, or else the last one that joined, but for those with the
// program of an older solver, or else that of bin/. Without one, or when it can not judge, the script stops
export const getJudge = (): Accepted => {
  const stop = (why: string): never => {
    console.log(`SOLVER: NOT ACCEPTED: ${why}`);
    process.exit(1);
  };
  const [folder] = process.env.ACCEPTED ? [resolve(process.env.ACCEPTED)] : getFolders().filter((folder) => FILES.every((file) => file in getRecord(getPlace(folder)).hashes));
  const place = folder === undefined ? BIN : getPlace(folder);
  if (!existsSync(place.record)) return stop("no accepted book yet: run the kernel once (KERNEL=1 FRESH=1 bun tools/verdict.ts WORK)");
  const changed = getChanged(place);
  if (changed.length > 0) return stop(`the accepted book of ${place.record} changed since it joined: ${changed.join(", ")}. Start from a kernel run`);
  const record = getRecord(place);
  const { hashes, first } = record;
  const watch = getWatch();
  const library = getLibrary();
  if (record.library !== library) {
    if (folder === undefined) return stop("the Lean library is not the one that bin/solver.json names: start from a kernel run");
    const { cmd, ...options } = getLawTest(folder);
    const { success } = Bun.spawnSync(cmd, { ...options, stdout: "inherit", stderr: "inherit" });
    if (!success) return stop(`the accepted book of ${place.record} lacks what the theorems of today ask of it: start from a kernel run`);
    if (getWatch() !== watch) return stop("the Lean library changed during the test of the accepted book");
    writeRecord(place, { ...record, library });
  }
  return { place, solver: place.files[SOLVER] ?? "", compiler: place.files[COMPILER] ?? "", book: hashes["main.bendtt"] ?? "", first, watch };
};

// puts the accepted book with this hash into bin/, when its binaries or its library are not those that bin/ has. Another
// book with the same ones needs no new record: the solver of the old one judges as well
export const writeBin = (hash: string): void => {
  const place = getPlace(join(FOLDERS, hash));
  if (!existsSync(place.record)) return;
  const joined = getRecord(place);
  if (getChanged(BIN).length === 0 && getRecord(BIN).library === joined.library && getFileHash(BIN.files[SOLVER]) === joined.hashes[SOLVER]) return;
  copyFileSync(place.files[SOLVER] ?? "", BIN.files[SOLVER]);
  writeRecord(BIN, joined);
  console.log(`${BIN.files[SOLVER]}: the solver of the book ${hash}`);
};

// runs a command that makes a file; when it fails, it throws
const make = ({ cmd, ...options }: Parameters<typeof run>[0]): void => {
  if (!Bun.spawnSync(cmd, { stdout: "inherit", stderr: "inherit", ...options }).success) throw Error(`this failed: ${cmd.slice(-3).join(" ")}`);
};

// writes the module that the compiler gives for the book of these bytes, the same in each engine; else it throws
const compile = (compiler: string, book: string, module: string): void => {
  const outputs = ENGINES.map((engine) => `${module}.${basename(engine)}`);
  ENGINES.forEach((engine, i) => make({ cmd: [engine, HOST, compiler, book, outputs[i] ?? module], stdout: "ignore" }));
  if (new Set(outputs.map(getFileHash)).size > 1) throw Error(`the engines differ on ${book}`);
  copyFileSync(outputs[0] ?? module, module);
  outputs.forEach((output) => rmSync(output));
};

// makes the folder of a book of src/main.bend that was judged just now, by the solver of judge or else by the
// kernel. book: the file that was judged, getOwnBook of judge.ts; hash: what it was then. getBook: what made it, and makes that
// of its solver, since both name the copies of a template alike. Gives why the book did not join, for example a law of its solver that it
// lacks; undefined, when it did
export const tryAcceptBook = (book: string, hash: string, getBook: typeof getBend | typeof getFront, judge?: Accepted): string | undefined => {
  // another run may do the same: the folder comes to its place when it is whole
  const folder = join(FOLDERS, `${NEW}${randomUUID()}`);
  const at = (file: string): string => join(folder, file);
  try {
    mkdirSync(folder, { recursive: true, mode: 0o700 });
    copyFileSync(book, at("main.bendtt"));
    if (getFileHash(at("main.bendtt")) !== hash) return "the book changed after it was judged";
    const target = join(FOLDERS, hash);
    // the word of the kernel stands above that of a solver
    if (judge !== undefined && existsSync(join(target, RECORD))) return undefined;
    make(getBook(join(REPO, "src/Solver/Program/main.bend"), at("solver.bendtt")));
    const watch = getWatch();
    const library = getLibrary();
    make(getLawTest(folder, folder));
    if (getWatch() !== watch) return "the Lean library changed during the test of the book's laws";
    compile(judge?.compiler ?? SEED, at("main.book"), at("first.wasm"));
    compile(at("first.wasm"), at("main.book"), at("main.wasm"));
    compile(at("main.wasm"), at("solver.book"), at("solver.wasm"));
    ["main.book", "solver.book", "first.wasm"].forEach((file) => rmSync(at(file)));
    const joined: Joined = {
      at: new Date().toISOString(),
      hashes: Object.fromEntries(FILES.map((file) => [file, getFileHash(at(file))])),
      library,
      first: judge?.first ?? hash,
      ...(judge && { judge: judge.book }),
    };
    writeRecord(getPlace(folder), joined);
    rmSync(target, { recursive: true, force: true });
    renameSync(folder, target);
    getFolders()
      .slice(KEPT)
      .forEach((old) => rmSync(old, { recursive: true, force: true }));
    // what runs left that were killed: none takes a day
    globSync(join(FOLDERS, `${NEW}*`))
      .filter((left) => Date.now() - statSync(left).mtimeMs > DAY_MS)
      .forEach((left) => rmSync(left, { recursive: true, force: true }));
    return undefined;
  } catch (error) {
    return String(error);
  } finally {
    // it is gone when the book joined
    if (existsSync(folder)) rmSync(folder, { recursive: true, force: true });
  }
};
