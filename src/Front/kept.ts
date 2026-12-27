// kept.ts: writes src/Front/Emit/kept.bend, the hashes of the local names of the defs whose text a check compares. Our parser
// writes the long Nat literals of all other bodies as arithmetic on short ones (Lits.free in src/Front/Emit/types.bend). Those
// defs are:
// - each def that a Lean file holds (src/**/Generated): Trusted.missing, Law.missing, Gate.missing, missingWhole and
//   Front.missing compare them with the book, term for term
// - each def whose body a fingerprint of frozen/laws.txt reads (src/Joining/scripts/BendLaws.lean): the type of the law, and
//   the type and the body of each def that it reaches, but the body of one of its programs
// A def is known by the part of its name after its file, so that the books of src/main.bend, src/front.bend and the solver's
// program take the same choice for it. Only the names of such defs with a body that has more than 64 Succ go in: no other has a
// long literal. Two names with one hash keep the long literals of both. Run it when a Generated file, frozen/laws.txt, the defs
// that a law reaches or their literals change:
//
//   bun src/Front/kept.ts

// imports

import { readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { REPO } from "../Shared/shared.ts";
import { getDefs } from "../Solver/Core/bench/book.ts";
import { getRefs, type Name, readRefs, TERMS, TOKEN } from "../Solver/scripts/protocol.ts";
import { FRONT, tryOutcome } from "./host.ts";
import { getLongBook, readShortBook } from "./short.ts";

// types

// the names that each def has in its type and body, and those that each program of a law has in its type
type Refs = { readonly all: ReadonlyMap<Name, ReadonlySet<Name>>; readonly types: ReadonlyMap<Name, ReadonlySet<Name>> };

// a line of frozen/laws.txt: the law and its programs
type Law = { readonly law: Name; readonly programs: ReadonlySet<Name> };

// constants

const BOOK = join(REPO, "src/main.bend");
const OUT = join(REPO, "src/Front/Emit/kept.bend");
const LAWS = join(REPO, "frozen/laws.txt");
// a Def of a Lean file begins with its name
const LEAN_DEF = /^\s*⟨"([^"]*)",/gm;
// the kernel's : between a file and a name
const FILE_END = "_3a_";
const [FNV_START, FNV_PRIME] = [2166136261, 16777619];
// the tokens of the label Succ, its letters the last one first; and the most of them that a body with no long literal has
const SUCC = Buffer.from([TOKEN.word, 0, ...[..."ccuS"].flatMap((letter) => [TOKEN.letter, letter.charCodeAt(0)]), TERMS.Lab[0], 0]).toString("latin1");
const SHORT = 64;

// functions

// the name after its file
const getLocal = (name: Name): Name => name.slice(name.lastIndexOf(FILE_END) + (name.includes(FILE_END) ? FILE_END.length : 0));

// Name.hash of src/Compiler/Names/impl.bend
const getHash = (name: Name): number => {
  const h = Array.from(Buffer.from(name, "latin1")).reduce((h, byte) => Math.imul(h ^ byte, FNV_PRIME) >>> 0, FNV_START);
  return (h ^ (h >>> 15)) >>> 0;
};

const getFiles = (dir: string): readonly string[] =>
  readdirSync(dir, { withFileTypes: true }).flatMap((entry) => (entry.isDirectory() ? getFiles(join(dir, entry.name)) : [join(dir, entry.name)]));

const getLeanNames = (): readonly Name[] =>
  getFiles(join(REPO, "src"))
    .filter((file) => file.includes("/Generated/") && file.endsWith(".lean"))
    .flatMap((file) => Array.from(readFileSync(file, "utf8").matchAll(LEAN_DEF), (match) => match[1] ?? ""));

// the defs whose bodies a law reads, from the names that it reaches next, by rounds
const getRead = (refs: Refs, programs: ReadonlySet<Name>, next: readonly Name[], seen: ReadonlySet<Name>): ReadonlySet<Name> => {
  const fresh = [...new Set(next)].filter((name) => !seen.has(name));
  if (fresh.length === 0) return new Set([...seen].filter((name) => !programs.has(name)));
  const missing = fresh.find((name) => !refs.all.has(name));
  if (missing !== undefined) throw Error(`a law reaches ${missing}, which the book lacks`);
  const after = fresh.flatMap((name) => [...((programs.has(name) ? refs.types.get(name) : refs.all.get(name)) ?? [])]);
  return getRead(refs, programs, after, new Set([...seen, ...fresh]));
};

const getLaws = (): readonly Law[] =>
  readFileSync(LAWS, "utf8")
    .split("\n")
    .filter((line) => line !== "")
    .map((line) => {
      const [law = "", programs = ""] = line.split(" ");
      return { law, programs: new Set(programs.split(",").filter((name) => name !== "-")) };
    });

// a law is a program here too, for the fingerprint reads its type alone
const getRefsOf = (short: Uint8Array, long: Uint8Array, laws: readonly Law[]): Refs => {
  const typed = new Set(laws.flatMap(({ law, programs }) => [law, ...programs]));
  return {
    all: new Map(readRefs([long]).map(([name, refs]) => [name, refs] as const)),
    types: new Map(Array.from(readShortBook(short)).filter((def) => typed.has(def.name)).map((def) => [def.name, new Set(getRefs({ ...def, body: ["Efq"] }))] as const)),
  };
};

// the local names of the defs with more Succ in their bodies than a short literal has
const getLongNames = (long: Uint8Array): ReadonlySet<Name> =>
  new Set(getDefs(long).filter(({ from, to }) => Buffer.from(long.subarray(from, to)).toString("latin1").split(SUCC).length - 1 > SHORT).map(({ name }) => getLocal(name)));

const getText = (hashes: readonly number[]): string =>
  [
    "import Base",
    "",
    "# Kept",
    "# ====",
    "#",
    "# Written by src/Front/kept.ts, which says what these are: the hashes (Name.hash of src/Compiler/Names/impl.bend) of the",
    "# local names of the defs whose long Nat literals stay as bend -o writes them.",
    "",
    "def Kept.hashes() -> List<&2, U32>:",
    `  [${hashes.join(", ")}]`,
    "",
  ].join("\n");

// side effects

const outcome = tryOutcome(new WebAssembly.Module(readFileSync(FRONT)), "U", BOOK);
if ("refused" in outcome) throw Error(outcome.refused);
const laws = getLaws();
const long = getLongBook(outcome.bytes);
const refs = getRefsOf(outcome.bytes, long, laws);
const read = laws.flatMap(({ law, programs }) => [...getRead(refs, programs, [...(refs.types.get(law) ?? [])], new Set())]);
const longNames = getLongNames(long);
const locals = [...new Set([...getLeanNames(), ...read].map(getLocal))];
const kept = locals.filter((name) => longNames.has(name));
writeFileSync(OUT, getText([...new Set(kept.map(getHash))].sort((a, b) => a - b)));
console.log(`${kept.length} of ${locals.length} names have long literals; ${new Set(read).size} defs whose bodies a law reads, of ${refs.all.size}`);
