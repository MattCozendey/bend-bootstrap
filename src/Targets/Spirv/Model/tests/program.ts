// program.ts WORK: runs a whole program, echo.spvasm, on the model (Spirv.run of ../impl.bend), with
// drivers that have other numbers of lanes, orders and answers to a request for memory. Khronos'
// assembler makes the module, and its validator must accept it.
//
//   bun src/Targets/Spirv/Model/tests/program.ts WORK

// imports

import { readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { getArgs, run } from "../../../../Shared/shared.ts";
import { tryRunner } from "./cases.ts";
import { getModel, getPrograms } from "./spec.ts";

// constants

// the first byte of the output of program.bend
const HALT = 0;
const UNSUPPORTED = 5;
// the input's first three bytes for program.bend: the groups less 1, the seed of the order, and the
// driver's answer to a request for memory (0 a page as asked, 1 a page more, 2 none). After none, the
// program still has the host put a text in the memory that it does not have
const DRIVERS = [[0, 0, 0], [0, 7, 0], [6, 3, 1], [30, 9, 0], [0, 0, 2]] as const;
const NONE = 2;
const TEXTS = ["hello, spir-v", ""];

// functions

const getWord = (value: number): Buffer => {
  const word = Buffer.alloc(4);
  word.writeUInt32LE(value);
  return word;
};

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
const programs = getPrograms(work, "spirv-as", "spirv-val");
const file = join(work, "echo.spv");
run({ cmd: [join(programs, "spirv-as"), "--target-env", "spv1.5", join(import.meta.dir, "echo.spvasm"), "-o", file] });
run({ cmd: [join(programs, "spirv-val"), "--target-env", "vulkan1.2", file] });

const runner = new WebAssembly.Module(readFileSync(getModel(work, "program")));
const module = readFileSync(file);
// one module, and no code
const program = Buffer.concat([getWord(1), getWord(module.length / 4), module]);
const failures = DRIVERS.flatMap((driver) =>
  TEXTS.flatMap((text) => {
    const input = Buffer.concat([Buffer.from(driver), getWord(program.length / 4), program, Buffer.from(text)]);
    const [outcome, ...said] = tryRunner(runner, input) ?? [];
    const isLost = driver[2] === NONE && text !== "";
    const isRight = isLost ? outcome === UNSUPPORTED : outcome === HALT && Buffer.from(said).toString() === text;
    return isRight ? [] : [`FAILED driver ${driver.join(" ")}, input "${text}": outcome ${outcome}, "${Buffer.from(said)}"`];
  }),
);
failures.forEach((failure) => console.log(failure));
console.log(`${DRIVERS.length * TEXTS.length} runs of echo.spvasm; ${failures.length} failures`);
const widthsFile = join(work, "widths.spv");
run({ cmd: [join(programs, "spirv-as"), "--target-env", "spv1.5", join(import.meta.dir, "widths.spvasm"), "-o", widthsFile] });
run({ cmd: [join(programs, "spirv-val"), "--target-env", "vulkan1.2", widthsFile] });
const widthsModule = readFileSync(widthsFile);
const widths = Buffer.concat([getWord(1), getWord(widthsModule.length / 4), widthsModule]);
const schedules = [
  { groups: 1, rounds: 3, words: [1, 2, 0, 0, 5, 0, 7, 8, 9, 0] },
  { groups: 0, rounds: 4, words: [1, 0, 0, 0, 5, 6, 7, 0, 9, 10] },
];
const widthFailures = schedules.flatMap(({ groups, rounds, words }) =>
  [0, 7].flatMap((seed) => {
    const input = Buffer.concat([Buffer.from([groups, seed, rounds]), getWord(widths.length / 4), widths]);
    const output = tryRunner(runner, input);
    const expected = Buffer.concat([Buffer.from([HALT]), ...words.map(getWord)]);
    return output && expected.equals(Buffer.from(output)) ? [] : [`FAILED widths ${rounds}, seed ${seed}, got ${output}`];
  }),
);
widthFailures.forEach((failure) => console.log(failure));
console.log(`${schedules.length * 2} runs of widths.spvasm, ${widthFailures.length} failures`);
process.exit(failures.length === 0 && widthFailures.length === 0 ? 0 : 1);
