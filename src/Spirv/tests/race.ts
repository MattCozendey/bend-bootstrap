// race.ts WORK: whether the model finds a data race exactly when the definition of one does (README
// 3.2), and else the same memory at the end, on random small shaders in random orders of the lanes
// (khronos/race.cpp). COUNT=n makes n shaders, not COUNT, and SEED=n makes others.
//
//   bun src/Spirv/tests/race.ts WORK

// imports

import { mkdirSync, readFileSync, rmSync } from "node:fs";
import { join, resolve } from "node:path";
import { getArgs, run } from "../../Shared/shared.ts";
import { runCases } from "./cases.ts";
import { getModel, getPrograms } from "./spec.ts";

// constants

const COUNT = "10000";

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
const folder = join(work, "race");
const program = join(getPrograms(work, "race"), "race");
rmSync(folder, { recursive: true, force: true });
mkdirSync(folder);
run({ cmd: [program, folder, process.env.SEED ?? "1", process.env.COUNT ?? COUNT] });

const said = await runCases(getModel(work, "runner"), folder);
const wrong = said.filter(({ path, out }) => !out || !readFileSync(`${path}.want`).equals(out));
const races = said.filter(({ path }) => readFileSync(`${path}.want`)[0] !== 0);
wrong.forEach(({ path, out }) => console.log(`FAILED ${path}: the model gives ${out?.toHex() ?? "nothing"}`));
console.log(`${said.length} shaders, ${races.length} with a race; ${wrong.length} mismatches`);
process.exit(said.length > 0 && wrong.length === 0 ? 0 : 1);
