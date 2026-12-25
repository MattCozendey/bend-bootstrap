// generate.ts BOOK: writes the files of src/Solver/Generated from BOOK, the .bendtt file that
// `bend -o` writes for src/Solver/Core/run_law.bend, and says which ones changed. The proofs of
// src/Solver hold for a book that has these defs exactly, which src/Solver/scripts/Missing.lean
// checks of main.bend's book. So run this when Missing.lean names one of them, or after a change of
// the theory, of spec.bend or of a law; then `lake build` says which proofs a change breaks.
//
//   bend src/Solver/Core/run_law.bend -o run_law.bendtt
//   bun src/Solver/generate.ts run_law.bendtt
//
//   Version.lean   theoryVersion: the defs that the proofs are about, with the names that they have
//                  in their own files
//   Places.lean    theoryPlaces: the file of each name of theoryVersion and of the reader, as the
//                  prefix that `bend -o` gives the file in main.bend's book. A name of Base has none

// imports

import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, relative, resolve } from "node:path";
import { getArgs, getLake, REPO, run } from "../Shared/shared.ts";

// constants

// the file of the book, and the files that it imports whose names lose their prefix (paths in src/)
const LAW = "Solver/Core/run_law";
const SPEC = "Solver/spec";
const LAWS = "Solver/Core/laws";
const FILES = [
  "Shared/shared",
  "Book/impl",
  "Eval/impl",
  "Theory/impl",
  "Theory/live",
  SPEC,
  "Solver/Core/impl",
  LAWS,
  "Solver/Core/serve",
];
// the defs that the proofs name, with all that they need
const ROOTS = [
  [SPEC, ["Proven", "Def.Good", "Defs.Good", "Defs.fill"]],
  [LAWS, ["Defs.Distinct", "Good", "Commands.book", "Command.ask", "Bytes.at"]],
] as const;
const BASE = ["U32.lit49", "U32.lit81", "U32.add", "U32.from__nat", "U32.to__nat", "Nat.add"];
// the defs of the laws, alone: the reader that they need is src/Book/Generated/Reader.lean
const OWN = [
  "Tagged.book",
  "Tagged.book.if",
  "Defs.bodies",
  "Goals.Proven",
  "Found.Claim",
  "Answer.Claim",
  "Law.Run",
  "Live.reply",
  "Live.said",
  "Session.reply",
  "Law.Session",
];
const READER = "src/Book/Generated/Reader.lean";
const GENERATED = "src/Solver/Generated";
const VERSION = join(GENERATED, "Version.lean");
const PLACES = join(GENERATED, "Places.lean");
const WIDTH = 100;

// functions

// a path in the names of `bend -o`, and what it puts before the names of the file at this path
const getPrefix = (path: string): string =>
  `${path.replaceAll("_", "__").replace(/^\./, "_2e_").replaceAll("/", "_2f_")}_3a_`;

// the same in the book of LAW
const getLawPrefix = (file: string): string => getPrefix(relative(dirname(LAW), file));

const getText = (file: string): string => (existsSync(file) ? readFileSync(file, "utf8") : "");

// the strings of a Lean file
const getStrings = (file: string): readonly string[] =>
  [...getText(file).matchAll(/"([^"]+)"/g)].map(([, name = ""]) => name);

// words separated by commas, in lines
const getLines = (words: readonly string[]): string =>
  words
    .reduce<readonly string[]>((lines, word) => {
      const last = lines.at(-1);
      return last !== undefined && last.length + word.length + 2 <= WIDTH
        ? [...lines.slice(0, -1), `${last}, ${word}`]
        : [...lines, `    ${word}`];
    }, [])
    .join(",\n");

// side effects

const [bookArg] = getArgs("BOOK");
const file = resolve(bookArg);
const book = readFileSync(file, "utf8");
const outputs = [VERSION, PLACES].map((path) => ({ path, before: getText(join(REPO, path)) }));

run(
  getLake(["lean", "src/Shared/scripts/Defs.lean", "--", "--tstack=4194304"], {
    BOOK: file,
    SOURCE: `src/${LAW}.bend (src/Solver/generate.ts)`,
    OUTPUT: join(REPO, VERSION),
    NAME: "theoryVersion",
    ROOTS: [...ROOTS.flatMap(([from, names]) => names.map((name) => getLawPrefix(from) + name)), ...BASE].join(","),
    ONLY: OWN.join(","),
    STRIP: FILES.map(getLawPrefix).join(","),
  }),
);

const words = new Set(book.match(/\w[\w.]*/g));
const names = [...new Set([VERSION, READER].flatMap((path) => getStrings(join(REPO, path))))].sort();
const places = [
  ...FILES.map((from) => ({ from, has: (name: string) => words.has(getLawPrefix(from) + name) })),
  { from: LAW, has: (name: string) => OWN.includes(name) },
].map(({ from, has }) => ({ prefix: getPrefix(from), names: names.filter(has) }));
writeFileSync(
  join(REPO, PLACES),
  `-- Made by src/Solver/generate.ts from the \`bend -o\` output of src/${LAW}.bend.
-- Do not edit it.

def theoryPlaces : List (String × List String) :=
  [${places
    .map((place) => `(${JSON.stringify(place.prefix)}, [\n${getLines(place.names.map((n) => JSON.stringify(n)))}])`)
    .join(",\n   ")}]
`,
);

outputs.forEach(({ path, before }) =>
  console.log(`${path}: ${getText(join(REPO, path)) === before ? "the same" : "changed"}`),
);
