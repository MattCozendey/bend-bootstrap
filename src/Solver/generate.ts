// generate.ts SPEC PROGRAM: writes the files of src/Solver/Generated from two .bendtt files that
// `bend -o` writes, and says which ones changed. The proofs of src/Solver hold for a book that has these
// defs exactly, which src/Solver/scripts/MissingWhole.lean checks of main.bend's book. So run this when
// MissingWhole.lean names one of them, or after a change of the theory or of a law; then `lake build`
// says which proofs a change breaks.
//
//   bend src/Solver/Program/spec.bend -o spec.bendtt
//   bend src/Solver/Program/proofs/main.bend -o program.bendtt
//   bun src/Solver/generate.ts spec.bendtt program.bendtt
//
//   Version.lean   theoryVersion: the defs that Proven needs, and those of a whole book, with the names
//                  that they have in their own files
//   Whole.lean     wholeVersion: the laws of the solver's program that found_whole uses, and all that
//                  they need
//   Turns.lean     turnsVersion: the reply of the program, as its proofs speak of it, and the types of the
//                  three proofs that found_whole uses, as the book has them

// imports

import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { dirname, relative } from "node:path/posix";
import { getArgs, getLake, REPO, run } from "../Shared/shared.ts";

// constants

// the files of the laws of the program, and of their proofs (paths in src/)
const SPEC = "Solver/Program/spec";
const PROOF = "Solver/Program/proofs/main";
// the files whose names lose their prefix. solver_laws.bend has a Def.name, as laws.bend has: it loses more of
// its name, so that the two names differ
const SOLVER = "Solver/spec";
const LAWS = "Solver/Core/laws";
const FILES = [
  "Shared/shared",
  "Book/impl",
  "Eval/impl",
  "Theory/impl",
  "Theory/live",
  "solver_contract/spec",
  SOLVER,
  "Solver/Core/impl",
  LAWS,
  "Solver/Core/solver_laws",
  "Solver/Program/protocol",
  SPEC,
];
// the defs that the proofs of src/Solver/Sound name, with all that they need (Defs.keep for src/Solver/Gate.lean)
const THEORY = [
  [SOLVER, ["Proven", "Def.Good", "Defs.Good", "Defs.fill", "Defs.keep"]],
  [LAWS, ["Defs.Distinct"]],
  ["Shared/shared", ["Byte.to__u32"]],
] as const;
const BASE = ["U32.is__eq", "U32.to__nat"];
const TURNS = ["Session.reply", "Live.reply", "Live.said"];
const GENERATED = "src/Solver/Generated";
const VERSION = join(GENERATED, "Version.lean");
const WHOLE = join(GENERATED, "Whole.lean");
const REPLY = join(GENERATED, "Turns.lean");

// functions

// a path in the names of `bend -o`, and what it puts before the names of the file at this path
const getPrefix = (path: string): string =>
  `${path.replaceAll("_", "__").replace(/^\./, "_2e_").replaceAll("/", "_2f_")}_3a_`;

// the same in the book of the file `root`
const getPrefixIn = (root: string, file: string): string => getPrefix(relative(dirname(root), file));

// the prefixes that the names of the book of `root` lose
const getStrip = (root: string): string =>
  [`${getPrefixIn(root, "Solver/Core/solver_laws")}Def.`, ...FILES.map((from) => getPrefixIn(root, from))].join(",");

const getText = (file: string): string => (existsSync(file) ? readFileSync(file, "utf8") : "");

// writes the defs of a book, as Defs.lean does with these variables
const writeDefs = (path: string, book: string, root: string, vars: Record<string, string>): void =>
  run(
    getLake(["lean", "src/Shared/scripts/Defs.lean", "--", "--tstack=4194304"], {
      BOOK: resolve(book),
      SOURCE: `src/${root}.bend (src/Solver/generate.ts)`,
      OUTPUT: join(REPO, path),
      ...vars,
    }),
  );

// side effects

const [specArg, programArg] = getArgs("SPEC", "PROGRAM");
const outputs = [VERSION, WHOLE, REPLY].map((path) => ({ path, before: getText(join(REPO, path)) }));

writeDefs(VERSION, specArg, SPEC, {
  NAME: "theoryVersion",
  ROOTS: [...THEORY.flatMap(([from, names]) => names.map((name) => getPrefixIn(SPEC, from) + name)), ...BASE].join(","),
  STRIP: getStrip(SPEC),
});
writeDefs(WHOLE, specArg, SPEC, {
  NAME: "wholeVersion",
  ROOTS: "Law.Found,Law.Whole",
  STRIP: getStrip(SPEC),
});
writeDefs(REPLY, programArg, PROOF, {
  NAME: "turnsVersion",
  ONLY: ["reply", ...TURNS.map((name) => getPrefixIn(PROOF, "Solver/Program/proofs/turns") + name)].join(","),
  TYPES: ["law__found", "readable", `${getPrefixIn(PROOF, "Solver/Program/proofs/whole")}whole`].join(","),
  STRIP: `${getStrip(PROOF)},_2e_._2f_`,
});

outputs.forEach(({ path, before }) =>
  console.log(`${path}: ${getText(join(REPO, path)) === before ? "the same" : "changed"}`),
);
