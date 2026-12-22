// generate.ts BOOK: writes the files of src/Joining/Generated, all but Exists.lean, from BOOK, the
// .bendtt file that `bend -o` writes for src/main.bend: the defs that the theorems of src/Joining
// speak of, and the types of the laws. A theorem holds for a book that has these defs exactly, which
// src/Joining/scripts/Trusted.lean checks. So run this when Trusted.lean says that main.bend's book
// holds another def, then look at what changed: src/statements.txt says which theorems it changes.
//
//   bend src/main.bend -o main.bendtt
//   bun src/Joining/generate.ts main.bendtt

// imports

import { readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { getArgs, getLake, REPO, run } from "../Shared/shared.ts";

// types

// a Lean file, and the name of its list of defs: of each file of these (its path in src/), all defs
// but its laws, or the ones named; and the defs of which it has only the types, as laws. main is
// for Trusted.lean, whose names are those of our code's own books (src/Joining/Impl.lean)
type Version = {
  readonly file: string;
  readonly name: string;
  readonly files?: readonly string[];
  readonly defs: Readonly<Record<string, readonly string[]>>;
  readonly types: Readonly<Record<string, readonly string[]>>;
  readonly main?: boolean;
};

// constants

// Base's defs have no file before their names
const BASE = "";
const VERSIONS: readonly Version[] = [
  {
    file: "Trusted",
    name: "trustedVersion",
    defs: {
      [BASE]: ["Nat.is_le", "Empty", "Either.arms", "Either", "Or", "main"],
      "Program/impl": ["Program.frames"],
      "Wasm/impl": ["Wasm.Outcome", "Wasm.Engine.arms", "Wasm.Engine", "Wasm.holds", "Wasm.run"],
    },
    types: {
      "Compiler/impl": ["Compiler.compile"],
      "Compiler/spec": ["no_wrong_result", "no_other_failure", "enough_memory", "in_subset"],
    },
    main: true,
  },
  {
    file: "Sessions",
    name: "sessionVersion",
    files: ["Session/impl", "Session/spec"],
    defs: {},
    types: {
      "Compiler/spec": [
        "no_wrong_trace",
        "no_other_failure_in_sessions",
        "enough_memory_in_sessions",
        "in_subset_in_sessions",
      ],
    },
  },
  {
    file: "Build",
    name: "buildVersion",
    files: ["Compiler/Link/numbers", "Compiler/Build/spec"],
    defs: { [BASE]: ["Pair"] },
    types: {
      "Compiler/Build/spec": ["the_log_is_the_truth", "every_function_has_the_right_origin"],
    },
  },
  {
    file: "Incremental",
    name: "incrementalVersion",
    files: ["Incremental/Engine/spec", "Incremental/impl"],
    defs: { "Compiler/Build/impl": ["Own.arms", "Own"] },
    types: { "Incremental/Engine/spec": ["incremental_equals_fresh"] },
  },
  {
    file: "Compile",
    name: "compileVersion",
    defs: { "Compiler/impl": ["Compiler.compile"] },
    types: { "Compiler/impl": ["Compiler.fuel"] },
  },
];
// the files whose names Trusted.lean has without their prefix
const STRIPPED = ["Shared/shared", "Book/impl", "Eval/impl", "Wasm/impl", "Program/impl", "Compiler/impl"];

// functions

// what `bend -o` puts before the names of a file's defs
const getPrefix = (file: string): string => (file === BASE ? "" : `${file.replaceAll("/", "_2f_")}_3a_`);

// the names in the book of the defs that a record gives for each file
const getNames = (defs: Version["defs"]): readonly string[] =>
  Object.entries(defs).flatMap(([file, names]) =>
    names.map((name) => getPrefix(file) + name.replaceAll("_", "__")),
  );

// side effects

const [bookArg] = getArgs("BOOK");
const book = resolve(bookArg);
const all = [...readFileSync(book, "utf8").matchAll(/^(?:opaque )?(\S+) : /gm)].map(([, name = ""]) => name);

VERSIONS.forEach(({ file, name, files = [], defs, types, main = false }) => {
  const laws = files.flatMap((f) =>
    [...readFileSync(join(REPO, "src", `${f}.bend`), "utf8").matchAll(/^law (\w+):/gm)].flatMap(
      ([, law = ""]) => getNames({ [f]: [law] }),
    ),
  );
  const only = [
    ...getNames(defs),
    ...all.filter((n) => files.some((f) => n.startsWith(getPrefix(f))) && !laws.includes(n)),
  ];
  const typed = getNames(types);
  const missing = [...only, ...typed].filter((n) => !all.includes(n));
  if (missing.length > 0) {
    console.error(`${book} has no ${missing.join(", ")}`);
    process.exit(1);
  }
  run(
    getLake(["lean", "src/Shared/scripts/Defs.lean", "--", "--tstack=4194304"], {
      BOOK: book,
      NAME: name,
      SOURCE: "src/main.bend (src/Joining/generate.ts)",
      OUTPUT: join(REPO, "src/Joining/Generated", `${file}.lean`),
      ONLY: only.join(","),
      TYPES: typed.join(","),
      ...(main ? { NAMES: "1", STRIP: STRIPPED.map(getPrefix).join(",") } : {}),
    }),
  );
});
