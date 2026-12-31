// generate.ts BOOK: writes the files of src/Joining/Generated, all but Exists.lean, from BOOK, the
// .bendtt file that `bend -o` writes for src/main.bend: the defs that the theorems of src/Joining
// speak of, and the types of the laws. A theorem holds for a book that has these defs exactly, which
// src/Joining/scripts/Trusted.lean checks. So run this when Trusted.lean says that main.bend's book
// holds another def, then look at what changed: frozen/statements.txt says which theorems it changes.
//
//   bend src/main.bend -o main.bendtt
//   bun src/Joining/generate.ts main.bendtt

// imports

import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { getArgs, getLake, REPO, run } from "../Shared/shared.ts";

// types

// a Lean file, and the name of its list of defs: of each file of these (its path in src/), all defs
// but its laws, or the ones named; and the defs of which it has only the types, as laws. main is
// for Trusted.lean, whose names are those of our code's own books (src/Joining/Impl.lean). apart: what
// it needs of Base and Base.lean lacks is in its own file, since a new def in Base.lean changes the
// fingerprint of each frozen statement that speaks of baseVersion
type Version = {
  readonly file: string;
  readonly name: string;
  readonly files?: readonly string[];
  readonly defs: Readonly<Record<string, readonly string[]>>;
  readonly types: Readonly<Record<string, readonly string[]>>;
  readonly main?: boolean;
  readonly apart?: boolean;
};

// a Lean file to write, and what Defs.lean takes for it
type Output = {
  readonly output: string;
  readonly NAME: string;
  readonly ONLY: string;
  readonly TYPES?: string;
  readonly NAMES?: string;
  readonly STRIP?: string;
};

// constants

// Base's defs have no file before their names
const BASE = "";
const VERSIONS: readonly Version[] = [
  {
    file: "Trusted",
    name: "trustedVersion",
    defs: {
      [BASE]: ["Nat.is_le", "Empty", "Either.arms", "Either", "main"],
      "Program/impl": ["Program.frames"],
      "Targets/Wasm/Model/impl": ["Wasm.Engine.arms", "Wasm.Engine", "Wasm.holds"],
    },
    types: { "Targets/Wasm/impl": ["Compiler.compile"] },
    main: true,
  },
  {
    file: "Sessions",
    name: "sessionVersion",
    files: ["Targets/shared/outcome", "Session/impl", "Targets/shared/target", "Targets/Wasm/spec"],
    defs: {},
    types: {
      "Targets/Wasm/spec": ["right", "incremental_is_right", "a_client_has_a_right_module"],
    },
  },
  {
    file: "Spirv",
    name: "spirvVersion",
    files: ["Targets/Spirv/spec"],
    defs: { "Targets/Spirv/Model/impl": ["Spirv.Round.arms", "Spirv.Round", "Spirv.Driver.arms", "Spirv.Driver", "Spirv.Driver.is_open", "Spirv.grants", "Spirv.memory"] },
    types: { "Targets/Spirv/spec": ["right"] },
    apart: true,
  },
  {
    file: "Build",
    name: "buildVersion",
    files: ["Targets/Wasm/Link/numbers", "Targets/Wasm/Build/spec"],
    defs: {},
    types: {
      "Targets/Wasm/Build/spec": ["the_log_is_the_truth", "every_function_has_the_right_origin"],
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
    defs: {
      "Targets/Wasm/impl": ["Compiler.compile"],
      "Targets/Wasm/Build/impl": ["Bytes.build", "Book.build"],
      "Targets/shared/build": ["Bytes.build.qvvvvvvv_1", "Bytes.build.read.qvvvvvvv_1", "Bytes.build.of.qvvvvvvv_1"],
      "Compiler/Build/impl": ["Bytes.are_few", "Bytes.few.go"],
    },
    types: { "Targets/Wasm/impl": ["Compiler.fuel"] },
  },
  {
    // with how the server reads a request and writes a reply, and what trusted_server asks
    // (src/Joining/Server.lean)
    file: "Server",
    name: "serverVersion",
    files: ["Session/Server/spec"],
    defs: {
      [BASE]: ["U32.lit4294967295"],
      "Shared/shared": ["Byte.to_u32", "Word.pad"],
      "Compiler/Native/impl": ["Nat.fits"],
      "Targets/Wasm/Build/impl": ["Known.fresh"],
      "Shared/ctrl": ["If.qv_3"],
      "Session/Server/impl": ["Cmd.read", "Made.arms", "Made", "Made.put", "Mades.put", "Reply.put", "Live.run", "Server.session.qvvv_1"],
      "Session/Server/core": [
        "Cmd.arms", "Cmd", "Cmd.log.read", "Cmd.of", "Cmd.read", "Side.read",
        "Reply.arms", "Reply", "Reply.put.qvv_2", "Choices.put", "Made.put.fields", "Mades.put.qvv_2", "Side.byte",
        "Live.arms", "Live", "Live.run.qvvvvv_1",
      ],
      "Shared/wire": ["Put", "Put.u32", "PutLp.arms", "PutLp", "Put.lp.rev", "Put.lp.cat", "Put.lp.fin", "Put.lp", "Bool.byte", "Put.bool"],
      "Session/Server/proofs/after": ["List.of"],
    },
    types: {
      "Session/Server/spec": [
        "a_client_has_the_fresh_module",
        "a_module_has_a_last_part",
        "the_server_tells_the_log",
        "an_untouched_group_is_not_optimized_again",
      ],
      "Session/Server/proof": ["serves.same"],
    },
  },
  {
    file: "Gate",
    name: "gateVersion",
    files: ["Front/Gate/spec"],
    defs: {
      "Front/Gate/impl": ["Written.arms", "Written"],
      "Front/Text/impl": ["Bytes", "Bytes.of"],
      "Program/impl": ["Program.name.main"],
      "Shared/shared": ["Byte.from_u32", "Byte.to_u32", "Word.low", "Word.pad"],
    },
    types: { "Front/Gate/spec": ["a_module_comes_from_a_good_part"] },
    apart: true,
  },
  {
    // what trusted_pair takes from the book (src/Solver/Pair.lean): the laws of the pair that ships, for both helpers, and what
    // the main of its coordinator says
    file: "Pair",
    name: "pairVersion",
    files: ["Targets/Pair/live"],
    defs: {
      pair: ["Part.write", "main"],
      "Targets/shared/target": ["Bytes"],
      "Targets/Pair/talk": ["After"],
      "Targets/Pair/Model/follows": ["Said.arms", "Said"],
      "Targets/Pair/Model/shipped": ["words", "asks"],
      "Targets/Pair/proofs/said": ["Bs", "Said", "Live.said", "Main.said", "Session.said", "Module.said", "Book.gives"],
      "Targets/Pair/proofs/trusted": [
        ...["Bs", "Pairs"],
        ...["Wasm", "Spirv"].flatMap((side) => ["One", "Two", "Three", "Four", "Ships"].map((name) => `${side}.${name}`)),
      ],
    },
    types: {
      "Targets/Wasm/Model/impl": ["Wasm.run_session"],
      "Targets/Pair/proofs/trusted": [
        "pairs_are_right",
        ...["Wasm", "Spirv"].flatMap((side) => ["answered", "heard", "enough"].map((name) => `${side}.${name}`)),
      ],
    },
    apart: true,
  },
];
// the files whose names Trusted.lean has without their prefix, as the Lean versions of our code have them
const STRIPPED = ["Shared/shared", "Book/impl", "Eval/impl", "Targets/Wasm/Model/impl", "Program/impl", "Targets/Wasm/impl"];
const OWN = ["Eval/Generated/Eval", "Book/Generated/Reader", "Program/Generated/Program", "Program/Generated/Need"];
const NAME = /\w[\w.]*/g;

// functions

// what `bend -o` puts before the names of a file's defs
const getPrefix = (file: string): string => (file === BASE ? "" : `${file.replaceAll("/", "_2f_")}_3a_`);

// the names in the book of the defs that a record gives for each file. A name that ends in .qv.. and maybe a number is a copy
// that our parser makes of a def for what it is given with ~, and the number counts the copies in the order in which it meets
// them
const getNames = (defs: Version["defs"]): readonly string[] =>
  Object.entries(defs).flatMap(([file, names]) =>
    names.map((name) => getPrefix(file) + name.replace(/(?<!\.qv+)_/g, "__")),
  );

// the names of a version's defs, and of its laws, in the book whose defs have these names and texts;
// and what it uses: the texts of the defs, and the types of the laws
const getChosen = ({ files = [], defs, types }: Version, texts: ReadonlyMap<string, string>) => {
  const laws = files.flatMap((f) =>
    [...readFileSync(join(REPO, "src", `${f}.bend`), "utf8").matchAll(/^law (\w+):/gm)].flatMap(
      ([, law = ""]) => getNames({ [f]: [law] }),
    ),
  );
  const all = [...texts.keys()].filter(
    (name) => files.some((f) => name.startsWith(getPrefix(f))) && !laws.includes(name),
  );
  const only = [...getNames(defs), ...all];
  const typed = getNames(types);
  const uses = [...only, ...typed].map((name) => {
    const text = texts.get(name) ?? "";
    return typed.includes(name) ? text.slice(0, text.indexOf("\n")) : text;
  });
  return { only, typed, uses };
};

// the names in the book, with a prefix, that these Lean versions or these texts have
const getUsed = (book: string, uses: readonly string[]): readonly string[] => {
  const prefixes = STRIPPED.map(getPrefix);
  const own = new Set(
    OWN.flatMap((file) =>
      [...readFileSync(join(REPO, "src", `${file}.lean`), "utf8").matchAll(/"([^"]+)"/g)].map(([, name]) => name),
    ),
  );
  const used = new Set(uses.flatMap((text) => text.match(NAME) ?? []));
  return [...new Set(book.match(new RegExp(`(?:${prefixes.join("|")})[\\w.]+`, "g")))]
    .filter((name) => used.has(name) || prefixes.some((p) => name.startsWith(p) && own.has(name.slice(p.length))))
    .sort();
};

// seen, and the defs of Base that these texts need
const getBase = (
  uses: readonly string[],
  texts: ReadonlyMap<string, string>,
  seen: ReadonlySet<string> = new Set(),
): ReadonlySet<string> => {
  const next = new Set(
    uses
      .flatMap((text) => text.match(NAME) ?? [])
      .filter((name) => texts.has(name) && !name.includes("_3a_") && !seen.has(name)),
  );
  return next.size === 0
    ? seen
    : getBase([...next].map((name) => texts.get(name) ?? ""), texts, new Set([...seen, ...next]));
};

// side effects

const [bookArg] = getArgs("BOOK");
const file = resolve(bookArg);
const book = readFileSync(file, "utf8");
// a def is two lines: its name and its type, and its body
const texts = new Map(
  [...book.matchAll(/^(?:opaque )?(\S+) : .*\n.*$/gm)].map(([text, name = ""]) => [name, text]),
);
const chosen = VERSIONS.map((version) => ({ version, ...getChosen(version, texts) }));
const base = getBase(
  chosen.filter(({ version }) => !version.main && !version.apart).flatMap(({ uses }) => uses),
  texts,
);
const missing = chosen.flatMap(({ only, typed }) => [...only, ...typed]).filter((name) => !texts.has(name));
if (missing.length > 0) {
  console.error(`${file} has no ${missing.join(", ")}`);
  process.exit(1);
}

const outputs: readonly Output[] = [
  ...chosen.map(({ version, only, typed, uses }) => ({
    output: version.file,
    NAME: version.name,
    ONLY: [
      ...only,
      ...(version.apart ? [...getBase(uses, texts)].filter((name) => !base.has(name)) : []),
    ].join(","),
    TYPES: typed.join(","),
    ...(version.main
      ? { NAMES: getUsed(book, uses).join(","), STRIP: STRIPPED.map(getPrefix).join(",") }
      : {}),
  })),
  // what the defs of the others need of Base, all of it: what they say depends on it
  { output: "Base", NAME: "baseVersion", ONLY: [...base].join(",") },
];

// Lean reads the defs of an output from a book of only these: the whole one takes it minutes
const folder = mkdtempSync(join(tmpdir(), "joining-"));
const part = join(folder, "part.bendtt");
outputs.forEach(({ output, ...env }) => {
  const names = [env.ONLY, env.TYPES ?? ""].flatMap((list) => list.split(",")).filter((name) => name !== "");
  writeFileSync(part, [...new Set(names)].map((name) => `${texts.get(name)}\n`).join(""));
  run(
    getLake(["lean", "src/Shared/scripts/Defs.lean", "--", "--tstack=4194304"], {
      BOOK: part,
      SOURCE: "src/main.bend (src/Joining/generate.ts)",
      OUTPUT: join(REPO, "src/Joining/Generated", `${output}.lean`),
      ...env,
    }),
  );
});
rmSync(folder, { recursive: true });
