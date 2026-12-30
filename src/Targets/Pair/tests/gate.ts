// gate.ts WORK [SEED]: the part of the gate of a pair that needs no host of a pair. It makes a second book of work.bend,
// where a leaf counts as 2, and its modules. When the first module is main and the second one its helper, the count of the
// result, less the number of leaves, is the number of leaves that the helper did and that main used. Here each module runs
// alone, on WASM, and must give its count and the same mix.
//
//   bun src/Targets/Pair/tests/gate.ts WORK [SEED]

// imports

import { randomInt } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, relative, resolve } from "node:path";
import { stop } from "../../../Compiler/bench/programs.ts";
import { getArgs, getOutcome, getPosixPath } from "../../../Shared/shared.ts";
import { type Case, type End, getWasm, getWorkCase, getWrong } from "../../shared/tests/gates.ts";

// constants

const DEPTH = 6;
const SIZE = 100;
const ONE = "def one() -> U32:\n  1\n";
const TWO = "def one() -> U32:\n  2\n";

// functions

// the source of a program where a leaf counts as 2, for a file in another folder
const getTwoText = (file: string, folder: string): string => {
  const text = readFileSync(file, "utf8").replaceAll("\r\n", "\n");
  if (text.split(ONE).length !== 2) stop(`${file} has not one def one`);
  return text
    .replace(ONE, TWO)
    .replaceAll(/^import (\.\S+)/gm, (_, path: string) => `import ${getPosixPath(relative(folder, join(dirname(file), path)))}`);
};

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
const twoFile = join(twoFolder, "work.bend");
writeFileSync(twoFile, getTwoText(test.file, twoFolder));

const failures = [
  ...getWrong(test, "WASM", getWasmEnd(oneFolder, test.file, test)),
  ...getWrong(twoTest, "WASM", getWasmEnd(twoFolder, twoFile, twoTest)),
];
failures.forEach((line) => console.error(line));
console.log(`2 books of work.bend; ${failures.length} failures. No pair ran`);
process.exit(failures.length === 0 ? 0 : 1);
