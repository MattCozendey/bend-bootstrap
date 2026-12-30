// gate.ts WORK [SEED]: the part of the gate of a pair that needs no host of a pair. It makes a second book of work.bend,
// where a leaf counts as 2, and its modules. When the first module is main and the second one its helper, the count of the
// result, less the number of leaves, is the number of leaves that the helper did and that main used. Here each module runs
// alone, on WASM, and must give its count and the same mix.
//
//   bun src/Targets/Pair/tests/gate.ts WORK [SEED]

// imports

import { randomInt } from "node:crypto";
import { copyFileSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { stop } from "../../../Compiler/bench/programs.ts";
import { getArgs, getOutcome, REPO } from "../../../Shared/shared.ts";
import { type Case, type End, getWasm, getWorkCase, getWrong } from "../../shared/tests/gates.ts";

// constants

// work.bend and all that it imports. The second book needs them at the same places, one from another: a book has the names of
// its defs from the paths
const WORK_FILE = "src/Targets/shared/tests/progs/work.bend";
const FILES = [
  WORK_FILE,
  "src/Targets/shared/tests/progs/shared.bend",
  "src/Compiler/bench/shared.bend",
  "src/Shared/shared.bend",
];

const DEPTH = 6;
const SIZE = 100;
const ONE = "def one() -> U32:\n  1\n";
const TWO = "def one() -> U32:\n  2\n";

// functions

// how the program of the file ends on WASM, built in the folder
const getWasmEnd = (folder: string, file: string, { input }: Case): End => {
  const [inputFile, output] = [join(folder, "input"), join(folder, "output")];
  writeFileSync(inputFile, input);
  const outcome = getOutcome(getWasm(folder, file).wasm, inputFile, output);
  return outcome === "result" ? { kind: "result", bytes: readFileSync(output) } : { kind: "other", detail: outcome };
};

// side effects

const [workArg, seedArg] = process.argv.length > 3 ? getArgs("WORK", "SEED") : [...getArgs("WORK"), `${randomInt(2 ** 32)}`];
const work = resolve(workArg);
console.log(`seed ${seedArg}`);

const test = getWorkCase("even", DEPTH, SIZE, Number(seedArg));
const [mix, leaves] = new Uint32Array(test.want.buffer) as unknown as [number, number];
const twoTest: Case = {
  ...test,
  label: `${test.label}, a leaf counts as 2`,
  want: new Uint8Array(Uint32Array.of(mix, 2 * leaves).buffer),
};

const [oneFolder, twoFolder] = [join(work, "one"), join(work, "two")];
[oneFolder, twoFolder].forEach((folder) => mkdirSync(folder, { recursive: true }));
FILES.forEach((file) => {
  mkdirSync(dirname(join(twoFolder, file)), { recursive: true });
  copyFileSync(join(REPO, file), join(twoFolder, file));
});
const twoFile = join(twoFolder, WORK_FILE);
const text = readFileSync(twoFile, "utf8").replaceAll("\r\n", "\n");
if (text.split(ONE).length !== 2) stop(`${WORK_FILE} has not one def one`);
writeFileSync(twoFile, text.replace(ONE, TWO));

const failures = [
  ...getWrong(test, "WASM", getWasmEnd(oneFolder, test.file, test)),
  ...getWrong(twoTest, "WASM", getWasmEnd(twoFolder, twoFile, twoTest)),
];
failures.forEach((line) => console.error(line));
console.log(`2 books of work.bend; ${failures.length} failures. No pair ran`);
process.exit(failures.length === 0 ? 0 : 1);
