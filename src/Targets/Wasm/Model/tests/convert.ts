// convert.ts WORK: the binary scripts of the official WebAssembly tests that the Bend version of
// WASM is tested with (README 3.1), made by cut.ml, which reads each test script with the
// spec's own reference interpreter and writes it as wasm -d x.wast -o x.bin.wast does, with what
// it finds of each module in x.facts. The tests are those of test/core and its folders, but the
// ones of which no module is inside the subset (OUTSIDE). It runs with the spec and the tools that
// spec.ts pins. WORK is a folder for the spec's clone and the build. The license, the tests
// (wast/), and their binary scripts and facts (bin/) go next to this script, with the same bytes on
// every system; a test of a folder takes its folder's name before its own (simd/simd_lane is
// simd-simd_lane). Our own tests (own/, README 3.1) become binary scripts there too, as
// own-x.bin.wast, once the spec's reference interpreter passes them; each module of agree.ts,
// host/x.wat, becomes host/x.wasm.
//
//   opam exec --switch=wasm-spec -- bun convert.ts WORK

// imports

import { mkdirSync, rmSync } from "node:fs";
import { join, resolve } from "node:path";
import { getArgs, run } from "../../../../Shared/shared.ts";
import { COMMIT, getExe, getSpec } from "./spec.ts";

// constants

// the tests of test/core of which each module has imports or uses Wasm GC (cut.ml), or that
// hold no module of the binary format
const OUTSIDE = [
  "exceptions/cast", "gc/array", "gc/array_copy", "gc/array_fill", "gc/array_init_data",
  "gc/array_init_elem", "gc/array_new_data", "gc/array_new_elem", "gc/binary-gc",
  "gc/br_on_cast", "gc/br_on_cast_fail", "gc/extern", "gc/ref_cast", "gc/ref_eq", "gc/ref_test",
  "gc/struct", "gc/type-subtyping", "multi-memory/imports1", "obsolete-keywords", "ref_null",
  "type-canon", "utf8-import-field", "utf8-import-module",
];
const OWN = [
  "stores", "loads", "branches", "invalid", "results", "encodings", "types", "names", "relaxed_trunc",
  "modules", "words", "tail",
];
const HOST = ["cases", "init", "nomemory"];
const CORE = "test/core/";
const HERE = import.meta.dir;

// functions

// cut.exe's binary script and facts of the test script wast, as bin/name.bin.wast and
// bin/name.facts
const writeBinary = (cutExe: string, wast: string, name: string): void =>
  run({
    cmd: [cutExe, wast, join(HERE, "bin", `${name}.facts`)],
    stdout: Bun.file(join(HERE, "bin", `${name}.bin.wast`)),
  });

// side effects

const [workArg] = getArgs("WORK");
const spec = getSpec(resolve(workArg));
const git = getExe("git");

// each file of the spec as git holds it, whatever the system's line endings
rmSync(join(HERE, "wast"), { recursive: true, force: true });
rmSync(join(HERE, "bin"), { recursive: true, force: true });
mkdirSync(join(HERE, "wast"));
mkdirSync(join(HERE, "bin"));
run({
  cmd: [git, "-C", spec.clone, "cat-file", "blob", `${COMMIT}:test/LICENSE`],
  stdout: Bun.file(join(HERE, "LICENSE")),
});
const tree = Bun.spawnSync([git, "-C", spec.clone, "ls-tree", "-r", "--name-only", COMMIT, CORE]);
if (!tree.success) process.exit(tree.exitCode || 1);
tree.stdout
  .toString()
  .split("\n")
  .filter((path) => path.endsWith(".wast"))
  .map((path) => path.slice(CORE.length, -".wast".length))
  .filter((test) => !OUTSIDE.includes(test))
  .forEach((test) => {
    const name = test.replace("/", "-");
    const wast = join(HERE, "wast", `${name}.wast`);
    run({
      cmd: [git, "-C", spec.clone, "cat-file", "blob", `${COMMIT}:${CORE}${test}.wast`],
      stdout: Bun.file(wast),
    });
    writeBinary(spec.cut, wast, name);
  });
OWN.forEach((test) => {
  const wast = join(HERE, "own", `${test}.wast`);
  run({ cmd: [spec.wasm, wast] });
  writeBinary(spec.cut, wast, `own-${test}`);
});
HOST.forEach((module) => {
  const at = join(HERE, "host", module);
  run({ cmd: [spec.wasm, "-d", `${at}.wat`, "-o", `${at}.wasm`] });
});
