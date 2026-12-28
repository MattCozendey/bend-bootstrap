// random.ts WORK: runs random shaders whose outputs are known on the model (README 3.2):
//
//   race     small shaders of several lanes, in random orders: the model finds a data race exactly when
//            the definition of one does, and else the same memory at the end (khronos/race.cpp)
//   numbers  each operation on integers that our compiler uses, on random numbers and those at the edges:
//            Khronos' own code gives the results (khronos/numbers.cpp)
//
// COUNT=n makes n shaders of each, not as many as SETS says, and SEED=n makes others.
//
//   bun src/Spirv/tests/random.ts WORK

// imports

import { mkdirSync, readFileSync, rmSync } from "node:fs";
import { join, resolve } from "node:path";
import { getArgs, run } from "../../Shared/shared.ts";
import { runCases } from "./cases.ts";
import { getModel, getPrograms } from "./spec.ts";

// constants

const SETS = [
  { name: "race", count: "10000" },
  { name: "numbers", count: "200" },
];

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
const programs = getPrograms(work, ...SETS.map(({ name }) => name));
const runner = getModel(work, "runner");

const failures = await Array.fromAsync(SETS, async ({ name, count }) => {
  const folder = join(work, name);
  rmSync(folder, { recursive: true, force: true });
  mkdirSync(folder);
  run({ cmd: [join(programs, name), folder, process.env.SEED ?? "1", process.env.COUNT ?? count] });
  const said = await runCases(runner, folder);
  const wrong = said.filter(({ path, out }) => !out || !readFileSync(`${path}.want`).equals(out));
  // the first byte that the model gives is not 0 when it does not cover the shader, as for a race
  const refused = said.filter(({ path }) => readFileSync(`${path}.want`)[0] !== 0);
  console.log(`${name}: ${said.length} shaders, ${refused.length} with a race; ${wrong.length} mismatches`);
  return [
    ...(said.length > 0 ? [] : [`${name}: no shaders`]),
    ...wrong.map(({ path, out }) => `${path}: the model gives ${out?.toHex() ?? "nothing"}`),
  ];
});
failures.flat().forEach((failure) => console.log(`FAILED ${failure}`));
process.exit(failures.flat().length === 0 ? 0 : 1);
