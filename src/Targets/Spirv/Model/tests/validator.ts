// validator.ts WORK: whether the model's validator (README 3.2) refuses each module that Khronos'
// spirv-val rejects: the modules of Khronos' own tests of spirv-val (khronos/validator.cpp), and those
// of the official tests with random faults (khronos/mutate.cpp). It may refuse valid ones, as its rules
// are narrower, but accepts at least as many as SETS says. COUNT=n makes n modules with faults, not
// COUNT, and SEED=n makes others.
//
//   bun src/Targets/Spirv/Model/tests/validator.ts WORK

// imports

import { mkdirSync, rmSync } from "node:fs";
import { join, resolve } from "node:path";
import { getArgs } from "../../../../Shared/shared.ts";
import { MODE, readCases, runCases, type Said, VALIDATE, writeCase } from "./cases.ts";
import { getModel, getPrograms, runAll } from "./spec.ts";
import { getOfficial } from "./suite.ts";

// constants

const COUNT = "20000";
const TESTS = ["abcde", "capability", "limits", "fghijklmnop", "rstuvw"].map((part) => `test_val_${part}`);
// the status of runner.bend for a module that the validator accepts
const VALID = 0;
const SETS = [
  { name: "tests", files: TESTS, least: 10 },
  { name: "faults", files: ["mutate"], least: 281 },
];

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
const folder = join(work, "validator");
const at = (name: string) => join(folder, `${name}.cases`);
const programs = getPrograms(work, "mutate", ...TESTS);
const runner = getModel(work, "runner");
const official = await getOfficial(work, runner);
rmSync(folder, { recursive: true, force: true });
mkdirSync(folder);
await runAll([
  ...TESTS.map((test) => ({ cmd: [join(programs, test), "--gtest_brief=1"], env: { ...process.env, CASES: at(test) } })),
  {
    cmd: [join(programs, "mutate"), join(official.folder, "fast"), at("mutate"), process.env.SEED ?? "1", process.env.COUNT ?? COUNT],
  },
]);

const failures = await Array.fromAsync(SETS, async ({ name, files, least }) => {
  const said = await runCases(runner, readCases(...files.map(at)), { [MODE]: VALIDATE });
  const [bad, good] = [true, false].map((isBad) => said.filter(({ parts }) => "bad" in parts === isBad)) as [Said[], Said[]];
  const isAccepted = ({ out }: Said) => out?.[0] === VALID;
  const wrong = bad.filter(isAccepted);
  const stopped = said.filter(({ out }) => out === undefined);
  const accepted = good.filter(isAccepted).length;
  console.log(
    `${name}: accepts ${wrong.length} of ${bad.length} modules that spirv-val rejects, and ${accepted} of ${good.length} others`,
  );
  return [
    ...wrong.map((one) => `${writeCase(join(folder, name), one)}: accepted, but ${one.parts.bad?.toString().split("\n")[0]}`),
    ...stopped.map((one) => `${writeCase(join(folder, name), one)}: the runner stopped`),
    ...(bad.length > 0 && accepted >= least ? [] : [`${name}: expected ${least} accepted modules or more`]),
  ];
});
failures.flat().forEach((failure) => console.log(`FAILED ${failure}`));
process.exit(failures.flat().length === 0 ? 0 : 1);
