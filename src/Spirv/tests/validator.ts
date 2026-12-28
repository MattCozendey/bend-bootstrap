// validator.ts WORK: whether the model's validator (README 3.2) refuses each module that Khronos'
// spirv-val rejects: the modules of Khronos' own tests of spirv-val (khronos/validator.cpp), and those
// of the official tests with random faults (khronos/mutate.cpp). It may refuse valid ones, as its rules
// are narrower, but accepts at least as many as SETS says. COUNT=n makes n modules with faults, not
// COUNT, and SEED=n makes others.
//
//   bun src/Spirv/tests/validator.ts WORK

// imports

import { existsSync, mkdirSync, readFileSync, rmSync } from "node:fs";
import { join, resolve } from "node:path";
import { getArgs, run } from "../../Shared/shared.ts";
import { MODE, runCases, type Said, VALIDATE } from "./cases.ts";
import { getModel, getPrograms } from "./spec.ts";
import { getOfficial } from "./suite.ts";

// constants

const COUNT = "20000";
// the status of runner.bend for a module that the validator accepts
const VALID = 0;
const SETS = [
  { name: "tests", least: 10 },
  { name: "faults", least: 281 },
];
const TESTS = ["abcde", "capability", "limits", "fghijklmnop", "rstuvw"].map((part) => `test_val_${part}`);

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
const at = (name: string) => join(work, "validator", name);
const programs = getPrograms(work, "mutate", ...TESTS);
const runner = getModel(work, "runner");
const official = await getOfficial(work, runner);
rmSync(join(work, "validator"), { recursive: true, force: true });
SETS.forEach(({ name }) => mkdirSync(at(name), { recursive: true }));
TESTS.forEach((test) =>
  run({
    cmd: [join(programs, test), "--gtest_brief=1"],
    env: { ...process.env, CASES: at("tests") },
    stdout: "ignore",
    stderr: "ignore",
  }),
);
run({
  cmd: [join(programs, "mutate"), join(official.folder, "fast"), at("faults"), process.env.SEED ?? "1", process.env.COUNT ?? COUNT],
});

const failures = await Array.fromAsync(SETS, async ({ name, least }) => {
  const said = await runCases(runner, at(name), { [MODE]: VALIDATE });
  const [bad, good] = [true, false].map((isBad) => said.filter(({ path }) => existsSync(`${path}.bad`) === isBad)) as [Said[], Said[]];
  const isAccepted = ({ out }: Said) => out?.[0] === VALID;
  const wrong = bad.filter(isAccepted);
  const stopped = said.filter(({ out }) => out === undefined);
  const accepted = good.filter(isAccepted).length;
  console.log(
    `${name}: accepts ${wrong.length} of ${bad.length} modules that spirv-val rejects, and ${accepted} of ${good.length} others`,
  );
  return [
    ...wrong.map(({ path }) => `${path}: accepted, but ${readFileSync(`${path}.bad`, "utf8").split("\n")[0]}`),
    ...stopped.map(({ path }) => `${path}: the runner stopped`),
    ...(bad.length > 0 && accepted >= least ? [] : [`${name}: expected ${least} accepted modules or more`]),
  ];
});
failures.flat().forEach((failure) => console.log(`FAILED ${failure}`));
process.exit(failures.flat().length === 0 ? 0 : 1);
