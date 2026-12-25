// milestones.ts WORK: checks that the milestones of README sections 2 and 3 still hold, and stops
// at the first check that fails. WORK is a folder for what the checks write. It needs the bend
// submodule, the Lean toolchain (lake), and the tools that src/Wasm/tests/spec.ts pins.
//
//   1. `lake build`: each theorem of the Lean library checks, with no axiom but Lean's own
//      (src/Bootstrap.lean's guard). README 2.1 to 2.3 and 2.5.
//   2. src/Joining/scripts/Trusted.lean on the books of src/main.bend and src/server.bend: the
//      first holds the Bend versions that the theorems are about, exactly, and the program of the
//      second is made of its defs. README 2.2, 2.3 and 2.5.
//      A book that an earlier run, or src/verdict.ts, left in WORK is kept when what it was lowered
//      from is the same.
//   3. src/Wasm/scripts/WasmTests.lean on src/Wasm/tests/bin: no assertion fails or runs out of
//      fuel, each unsupported one has a cause outside the subset, and passing assertions run each
//      form of instruction, module part and encoding that the compiler emits (README
//      3.1). README 2.4.
//      What a script gives depends only on its bytes, the model's book and the Lean code that runs
//      it. So a script in which nothing failed leaves a record in WORK/kept, named by the hash of
//      all these, and does not run again while they are the same. The totals and the forms are
//      counted anew each time.
//   4. src/Wasm/tests/agree.ts: the model's Host section and a real host give the same outcome on
//      each of its cases (README 1.6), and on engines that refuse some grows, the model
//      gives the spec's outcome, fixed in agree.ts (1.6). README 2.4.
//   5. src/Wasm/tests/differential.ts: on modules inside the subset that seeds generate, the model
//      gives what the spec's reference interpreter gives (README 3.1). README 2.4.
//
//   opam exec --switch=wasm-spec -- bun src/milestones.ts WORK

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
import { writeBooks } from "./Compiler/bench/books.ts";
import {
  getArgs,
  getBend,
  getFileHash,
  getInputsHash,
  getLake,
  getStamp,
  isKept,
  MAIN,
  REPO,
  run,
  runModule,
} from "./Shared/shared.ts";

// constants

// the lines of WasmTests.lean's report that check 3 reads
const ALL = /^ALL: \d+ passed, (\d+) failed, \d+ unsupported, (\d+) not done$/m;
const FORMS = /^FORMS: \d+ that the compiler emits, not run by a passing test: \[(.*)\]$/m;
const UNSUPPORTED = /^UNSUPPORTED \d+: (.*)$/gm;
const KEPT = /^KEPT: (.*)$/m;

// the causes of unsupported assertions that are outside the subset (README 1.6): imports, which
// the host of README 3.1 does not give, and Wasm GC
const OUTSIDE = ["imports", "Wasm GC"];

const TESTS = join(REPO, "src/Wasm/tests/bin");
const HARNESS = "src/Wasm/scripts/WasmTests.lean";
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

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
const at = (file: string) => join(work, file);
mkdirSync(work, { recursive: true });

run(getLake(["build"]));
console.log("1. ok: the Lean library checks, with no axiom but Lean's own");

const book = at("main.bendtt");
const inputs = getInputsHash();
if (!isKept(book, inputs)) {
  rmSync(getStamp(book), { force: true });
  run(getBend(join(REPO, "src/main.bend"), book));
  writeFileSync(getStamp(book), inputs);
}
run(getBend(join(REPO, "src/server.bend"), at("server.bendtt")));
run(getLake(["lean", "src/Joining/scripts/Trusted.lean"], { BOOK: book, SERVER: at("server.bendtt") }));
console.log("2. ok: main.bend's book holds the proven Bend versions exactly, and server.bend is made of them");

run(getBend(join(REPO, "src/Wasm/impl.bend"), at("wasm.bendtt")));
writeBooks([join(REPO, "src/Compiler/tests/forms.bend")], work);
runModule(MAIN, at("forms.book"), at("forms.wasm"));
// the program gives the same modules on each input
runModule(at("forms.wasm"), at("forms.book"), at("forms.bin"));
mkdirSync(at("kept"), { recursive: true });
const runner = getHash([
  getFileHash(at("wasm.bendtt")),
  ...[...getLeanFiles([HARNESS]), ...LEAN_SETUP].map((file) => getFileHash(join(REPO, file))),
  // the engine's choices (WasmTests.lean)
  process.env.BITS ?? "",
]);
writeFileSync(
  at("wasm.jobs"),
  readdirSync(TESTS)
    .filter((file) => file.endsWith(".bin.wast"))
    .map((file) => {
      const script = join(TESTS, file);
      const facts = script.replace(/\.bin\.wast$/, ".facts");
      const record = getHash([runner, getFileHash(script), getFileHash(facts)]);
      return `${file}\t${at(join("kept", record))}\n`;
    })
    .join(""),
);
// an earlier run's report orders the scripts, slowest first, among the threads
if (existsSync(at("wasm.log"))) renameSync(at("wasm.log"), at("wasm.prior.log"));
run({
  ...getLake(["lean", HARNESS], {
    BOOK: at("wasm.bendtt"),
    FORMS: at("forms.bin"),
    TESTS,
    JOBS: at("wasm.jobs"),
    OUT: at("wasm.log"),
    PRIOR: at("wasm.prior.log"),
    THREADS: process.env.THREADS ?? "3",
  }),
});
const report = readFileSync(at("wasm.log"), "utf8");
const [, failed, notDone] = report.match(ALL) ?? [];
const [, notRun] = report.match(FORMS) ?? [];
const inside = [...report.matchAll(UNSUPPORTED)]
  .map(([, why = ""]) => why)
  .filter((why) => !OUTSIDE.includes(why));
if (failed !== "0" || notDone !== "0" || notRun !== "" || inside.length > 0) {
  console.error(
    `3. failed: ${failed ?? "?"} failed, ${notDone ?? "?"} not done, forms not run: ` +
      `[${notRun ?? "?"}], unsupported for causes inside the subset: [${inside.join(", ")}] ` +
      `(see ${at("wasm.log")})`,
  );
  process.exit(1);
}
console.log(
  "3. ok: no WASM test fails or runs out of fuel or is unsupported inside the subset; passing " +
    `tests run each emitted form. Kept: ${report.match(KEPT)?.[1] ?? "?"}`,
);

run({ cmd: [process.execPath, join(REPO, "src/Wasm/tests/agree.ts"), at("agree")] });
console.log("4. ok: the model's Host section and a real host agree on each case; engine cases ok");

run({ cmd: [process.execPath, join(REPO, "src/Wasm/tests/differential.ts"), at("differential")] });
console.log(
  "5. ok: the model gives what the spec's reference interpreter gives on generated modules",
);
