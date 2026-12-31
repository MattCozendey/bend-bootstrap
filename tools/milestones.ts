// milestones.ts WORK: checks that the milestones of README sections 2 and 3 still hold, and stops
// at the first check that fails. WORK is a folder for what the checks write. It needs the bend
// submodule, the Lean toolchain (lake), and the tools that src/Targets/Wasm/Model/tests/spec.ts pins.
//
//   1. `lake build`: each theorem of the Lean library checks, with no axiom but Lean's own
//      (src/Bootstrap.lean's guard). README 2.1 to 2.3 and 2.5.
//   2. src/Joining/scripts/Trusted.lean on the books of src/main.bend, src/server.bend, src/front.bend,
//      src/coordinator.bend and src/pair.bend:
//      the first holds the Bend versions that the theorems are about, exactly, and the programs of the
//      others are made of its defs. README 2.2, 2.3 and 2.5.
//      src/Solver/scripts/MissingWhole.lean does the same for the laws of the solver, and its program.
//      src/Joining/scripts/BendLaws.lean: the laws of frozen/laws.txt are as they were frozen.
//      A book that an earlier run, or tools/verdict.ts, left in WORK is kept when what it was lowered
//      from is the same.
//   3. src/Targets/Wasm/Model/scripts/WasmTests.lean on src/Targets/Wasm/Model/tests/bin: no assertion fails or runs out of
//      fuel, each unsupported one has a cause outside the subset, and passing assertions run each
//      form of instruction, module part and encoding that the compiler emits (README
//      3.1). README 2.4.
//      Two runs of it must give this: on each script, with the model compiled by bin/seed.wasm
//      (src/Targets/Wasm/Model/tests/model.ts), and on each script but those of SLOW, with the model run by the
//      Lean interpreter; and on each script of both, they must give the same counts and causes. With
//      LEAN_ALL=1 the interpreter runs those of SLOW too.
//      What a script gives by the interpreter depends only on its bytes, the model's book and the
//      Lean code that runs it. So a script in which nothing failed leaves a record in WORK/kept,
//      named by the hash of all these, and does not run again while they are the same. The totals
//      are counted anew each time.
//   4. src/Targets/Wasm/Model/tests/agree.ts: the model's Host section and a real host give the same outcome on
//      each of its cases (README 1.6), and on engines that refuse some grows, the model
//      gives the spec's outcome, fixed in agree.ts (1.6). README 2.4.
//   5. src/Targets/Wasm/Model/tests/differential.ts: on modules inside the subset that seeds generate, the model
//      gives what the spec's reference interpreter gives (README 3.1). README 2.4.
//
//   [BEND=1] opam exec --switch=wasm-spec -- bun tools/milestones.ts WORK
//
// BEND=1 is src/Front/lower.ts's: `bend -o` makes the books, and not our own parser.

// imports

import { createHash } from "node:crypto";
import {
  existsSync,
  mkdirSync,
  readdirSync,
  readFileSync,
  renameSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { join, resolve } from "node:path";
import { writeBooks } from "../src/Compiler/bench/books.ts";
import { getMain, getPart, getReached } from "../src/Front/lower.ts";
import {
  getArgs,
  getFileHash,
  getLake,
  getStamp,
  isKept,
  REPO,
  run,
  runModule,
  SEED,
} from "../src/Shared/shared.ts";
import { writeRunner } from "../src/Targets/Wasm/Model/tests/model.ts";

// constants

// the lines of WasmTests.lean's report that check 3 reads
const ALL = /^ALL: \d+ passed, (\d+) failed, \d+ unsupported, (\d+) not done$/m;
const FORMS = /^FORMS: \d+ that the compiler emits, not run by a passing test: \[(.*)\]$/m;
const UNSUPPORTED = /^UNSUPPORTED \d+: (.*)$/gm;
const KEPT = /^KEPT: (.*)$/m;
// a script's name, its counts without its time, and the causes under them
const SCRIPT = /^\S.*?([^\\/]+)\.bin\.wast: (\d+ passed, .* not done), \d+ s((?:\n  \d+ unsupported: .*)*)$/gm;

// the causes of unsupported assertions that are outside the subset (README 1.6): imports, which
// the host of README 3.1 does not give, and Wasm GC
const OUTSIDE = ["imports", "Wasm GC"];

const TESTS = join(REPO, "src/Targets/Wasm/Model/tests/bin");
// the scripts that took the Lean interpreter more than 5 seconds each: 149 of its 150 minutes
const SLOW = [
  "br_table",
  "bulk-memory-bulk",
  "bulk-memory-memory_copy",
  "bulk-memory-memory_fill",
  "bulk-memory-table_copy",
  "bulk-memory-table_init",
  "call",
  "call_indirect",
  "call_ref",
  "conversions",
  "f32",
  "f32_cmp",
  "f64",
  "f64_cmp",
  "float_exprs",
  "float_misc",
  "loop",
  "memory64-bulk64",
  "memory64-memory_copy64",
  "memory64-memory_fill64",
  "memory64-memory_grow64",
  "memory64-table_copy64",
  "memory64-table_init64",
  "memory_grow",
  "multi-memory-float_exprs1",
  "multi-memory-memory_fill0",
  "names",
  "return_call_ref",
  "simd-simd_f32x4",
  "simd-simd_f32x4_arith",
  "simd-simd_f32x4_cmp",
  "simd-simd_f32x4_pmin_pmax",
  "simd-simd_f64x2",
  "simd-simd_f64x2_arith",
  "simd-simd_f64x2_cmp",
  "simd-simd_f64x2_pmin_pmax",
  "skip-stack-guard-page",
];
const HARNESS = "src/Targets/Wasm/Model/scripts/WasmTests.lean";
// what decides, with the Lean files, the code that Lean runs (lakefile.lean)
const LEAN_SETUP = ["lean-toolchain", "lakefile.lean", "lake-manifest.json"];
// an import of a Lean file; the folders of lakefile.lean's libraries; and the libraries that come
// with the toolchain
const IMPORT = /^(?:(?:public|meta) )*import (?:all )?(\S+)/gm;
const LEAN_DIRS = ["src", "bend/bend2"];
const TOOLCHAIN = ["Init", "Lean", "Std"];

// functions

// these Lean files of the repo, and each one that they import, directly or not
const getLeanFiles = (files: readonly string[]): readonly string[] => {
  const imported = files
    .flatMap((file) => [...readFileSync(join(REPO, file), "utf8").matchAll(IMPORT)])
    .map(([, name = ""]) => name)
    .filter((name) => !TOOLCHAIN.includes(name.split(".")[0] ?? ""))
    .map((name) => {
      const paths = LEAN_DIRS.map((dir) => `${dir}/${name.replaceAll(".", "/")}.lean`);
      const path = paths.find((p) => existsSync(join(REPO, p)));
      if (path === undefined) throw new Error(`no Lean file for the import ${name}`);
      return path;
    });
  const all = [...new Set([...files, ...imported])];
  return all.length === files.length ? all : getLeanFiles(all);
};

// one hash of these texts, in this order
const getHash = (texts: readonly string[]): string =>
  createHash("sha256").update(JSON.stringify(texts)).digest("hex");

// the report of a run of the harness with these variables, which it writes to file. The report that
// an earlier run left there orders the scripts, slowest first, among the threads
const getReport = (file: string, vars: Record<string, string>): string => {
  const prior = `${file}.prior`;
  if (existsSync(file)) renameSync(file, prior);
  run(getLake(["lean", HARNESS], { TESTS, OUT: file, PRIOR: prior, ...vars }));
  return readFileSync(file, "utf8");
};

// why the report is not one of a run in which all is well; nothing when it is
const getFaults = (report: string): readonly string[] => {
  const [, failed = "?", notDone = "?"] = report.match(ALL) ?? [];
  const inside = [...report.matchAll(UNSUPPORTED)]
    .map(([, why = ""]) => why)
    .filter((why) => !OUTSIDE.includes(why));
  return [
    ...(failed === "0" ? [] : [`${failed} failed`]),
    ...(notDone === "0" ? [] : [`${notDone} not done`]),
    ...inside.map((why) => `unsupported for a cause inside the subset: ${why}`),
  ];
};

// the counts and causes that the report gives of each script, by its name
const getScripts = (report: string): ReadonlyMap<string, string> =>
  new Map([...report.matchAll(SCRIPT)].map(([, name = "", counts, causes]) => [name, `${counts}${causes}`]));

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
const at = (file: string) => join(work, file);
mkdirSync(work, { recursive: true });

run(getLake(["build"]));
console.log("1. ok: the Lean library checks, with no axiom but Lean's own");

const { book, origin } = getMain(work);
if (!isKept(book, origin)) {
  rmSync(getStamp(book), { force: true });
  run(getPart(join(REPO, "src/main.bend"), book));
  writeFileSync(getStamp(book), origin);
}
run(getPart(join(REPO, "src/server.bend"), at("server.bendtt")));
run(getPart(join(REPO, "src/front.bend"), at("front.bendtt")));
run(getReached(join(REPO, "src/coordinator.bend"), at("coordinator.bendtt")));
run(getReached(join(REPO, "src/pair.bend"), at("pair.bendtt")));
run(
  getLake(["lean", "src/Joining/scripts/Trusted.lean", "--", "--tstack=4194304"], {
    BOOK: book,
    SERVER: at("server.bendtt"),
    FRONT: at("front.bendtt"),
    COORDINATOR: at("coordinator.bendtt"),
    PAIR: at("pair.bendtt"),
  }),
);
run(getPart(join(REPO, "src/Solver/Program/main.bend"), at("solver.bendtt")));
run(
  getLake(["lean", "src/Solver/scripts/MissingWhole.lean", "--", "--tstack=4194304"], {
    BOOK: book,
    PROGRAM: at("solver.bendtt"),
  }),
);
run(getLake(["lean", "src/Joining/scripts/BendLaws.lean", "--", "--tstack=4194304"], { BOOK: book }));
console.log(
  "2. ok: main.bend's book holds the proven Bend versions exactly, and server.bend, front.bend, coordinator.bend, pair.bend and the solver's program are made of them",
);

run(getPart(join(REPO, "src/Targets/Wasm/Model/impl.bend"), at("wasm.bendtt")));
writeBooks([join(REPO, "src/Compiler/tests/forms.bend")], work);
runModule(SEED, at("forms.book"), at("forms.wasm"));
// the program gives the same modules on each input
runModule(at("forms.wasm"), at("forms.book"), at("forms.bin"));
mkdirSync(at("kept"), { recursive: true });
const hash = getHash([
  getFileHash(at("wasm.bendtt")),
  ...[...getLeanFiles([HARNESS]), ...LEAN_SETUP].map((file) => getFileHash(join(REPO, file))),
  // the engine's choices (WasmTests.lean)
  process.env.BITS ?? "",
]);
const scripts = readdirSync(TESTS)
  .filter((file) => file.endsWith(".bin.wast"))
  .map((file) => file.replace(/\.bin\.wast$/, ""));
const leanScripts = scripts.filter((name) => process.env.LEAN_ALL === "1" || !SLOW.includes(name));
writeFileSync(
  at("wasm.jobs"),
  leanScripts
    .map((name) => {
      const files = [`${name}.bin.wast`, `${name}.facts`].map((file) => getFileHash(join(TESTS, file)));
      return `${name}.bin.wast\t${at(join("kept", getHash([hash, ...files])))}\n`;
    })
    .join(""),
);
const runner = writeRunner(at("kept"));
const compiled = getReport(at("kept/compiled.log"), { ...runner, FORMS: at("forms.bin") });
const lean = getReport(at("wasm.log"), {
  BOOK: at("wasm.bendtt"),
  ONLY: leanScripts.join(","),
  JOBS: at("wasm.jobs"),
  THREADS: process.env.THREADS ?? "3",
});
const byCompiled = getScripts(compiled);
const byLean = getScripts(lean);
const [, notRun = "?"] = compiled.match(FORMS) ?? [];
const faults = [
  ...getFaults(compiled).map((fault) => `compiled: ${fault}`),
  ...getFaults(lean).map((fault) => `Lean: ${fault}`),
  ...(notRun === "" ? [] : [`forms not run: ${notRun}`]),
  ...scripts
    .filter((name) => !byCompiled.has(name))
    .map((name) => `compiled: no result of ${name}`),
  ...leanScripts
    .filter((name) => byLean.get(name) !== byCompiled.get(name))
    .map((name) => `the two runs differ on ${name}`),
];
if (faults.length > 0) {
  console.error(`3. failed (see ${at("kept/compiled.log")} and ${at("wasm.log")}):\n${faults.join("\n")}`);
  process.exit(1);
}
console.log(
  "3. ok: no WASM test fails or runs out of fuel or is unsupported inside the subset; passing " +
    `tests run each emitted form. The compiled model ran ${scripts.length} scripts, and the Lean ` +
    `interpreter gives the same on ${leanScripts.length} of them. Kept: ${lean.match(KEPT)?.[1] ?? "?"}`,
);

run({ cmd: [process.execPath, join(REPO, "src/Targets/Wasm/Model/tests/agree.ts"), at("agree")] });
console.log("4. ok: the model's Host section and a real host agree on each case; engine cases ok");

run({
  cmd: [process.execPath, join(REPO, "src/Targets/Wasm/Model/tests/differential.ts"), at("differential")],
  env: { ...process.env, ...runner },
});
console.log(
  "5. ok: the model gives what the spec's reference interpreter gives on generated modules",
);
