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
//   4. src/Wasm/tests/agree.ts: the model's Host section and a real host give the same outcome on
//      each of its cases (README 1.6), and on engines that refuse some grows, the model
//      gives the spec's outcome, fixed in agree.ts (1.6). README 2.4.
//   5. src/Wasm/tests/differential.ts: on modules inside the subset that seeds generate, the model
//      gives what the spec's reference interpreter gives (README 3.1). README 2.4.
//
//   opam exec --switch=wasm-spec -- bun src/milestones.ts WORK

// imports

import { existsSync, mkdirSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { writeBooks } from "./Compiler/bench/books.ts";
import {
  getArgs,
  getBend,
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

// the causes of unsupported assertions that are outside the subset (README 1.6): imports, which
// the host of README 3.1 does not give, and Wasm GC
const OUTSIDE = ["imports", "Wasm GC"];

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
// an earlier run's report orders the scripts, slowest first, among the threads
if (existsSync(at("wasm.log"))) renameSync(at("wasm.log"), at("wasm.prior.log"));
run({
  ...getLake(["lean", "src/Wasm/scripts/WasmTests.lean"], {
    BOOK: at("wasm.bendtt"),
    FORMS: at("forms.bin"),
    TESTS: join(REPO, "src/Wasm/tests/bin"),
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
    "tests run each emitted form",
);

run({ cmd: [process.execPath, join(REPO, "src/Wasm/tests/agree.ts"), at("agree")] });
console.log("4. ok: the model's Host section and a real host agree on each case; engine cases ok");

run({ cmd: [process.execPath, join(REPO, "src/Wasm/tests/differential.ts"), at("differential")] });
console.log(
  "5. ok: the model gives what the spec's reference interpreter gives on generated modules",
);
