// official.ts WORK: runs Khronos' official compute tests of SPIR-V assembly on the model (README 3.2).
// Khronos' own code makes each test and checks what the model gives (khronos/official.cpp). As many
// must pass, and as many be refused, as RUNS says, none may fail, and each must have the same verdict
// when the lanes take their steps in a random order. ORDERS=n tries n such orders, not ORDERS. SLOW=1
// also runs the tests of 65,535 groups, each of which takes half a minute.
//
//   bun src/Targets/Spirv/Model/tests/official.ts WORK

// imports

import { writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { getArgs } from "../../../../Shared/shared.ts";
import { AS_ASKED, EXACT, MODE, readFolder, runCases, SEED } from "./cases.ts";
import { getModel } from "./spec.ts";
import { getOfficial, type Official } from "./suite.ts";

// types

// the verdict of each test of a folder
type Verdicts = ReadonlyMap<string, string>;

// constants

const ORDERS = 2;
// how many tests of a folder have each verdict. With the floats as the module asks for them, the model
// refuses each result that Vulkan leaves open
const RUNS = [
  { part: "fast", mode: AS_ASKED, tally: "418 pass, 8 pass by its own check, 44 unsupported" },
  { part: "fast", mode: EXACT, tally: "432 pass, 25 pass by its own check, 13 unsupported" },
  ...(process.env.SLOW === "1" ? [{ part: "slow", mode: AS_ASKED, tally: "21 pass" }] : []),
];

// functions

const getVerdicts = async (
  { folder, program }: Official,
  runner: string,
  part: string,
  words: Readonly<Record<number, number>>,
): Promise<Verdicts> => {
  const said = await runCases(runner, readFolder(join(folder, part)), words);
  said.forEach(({ name, out }) => writeFileSync(join(folder, part, `${name}.out`), out ?? ""));
  const judged = Bun.spawnSync([program, "judge", folder], { stderr: "inherit" });
  return new Map(
    judged.stdout
      .toString()
      .split(/\r?\n/)
      .filter((line) => line.startsWith(`${part}/`))
      .map((line) => line.split("\t") as [string, string]),
  );
};

const getTally = (verdicts: Verdicts): string =>
  [...Map.groupBy(verdicts.values(), (verdict) => verdict)]
    .map(([verdict, all]) => `${all.length} ${verdict}`)
    .sort((a, b) => a.slice(a.indexOf(" ")).localeCompare(b.slice(b.indexOf(" "))))
    .join(", ");

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
const runner = getModel(work, "runner");
const official = await getOfficial(work, runner);
const orders = Array.from({ length: Number(process.env.ORDERS ?? ORDERS) }, (_, k) => k + 1);

const failures = await Array.fromAsync(RUNS, async ({ part, mode, tally }) => {
  const verdicts = await getVerdicts(official, runner, part, { [SEED]: 0, [MODE]: mode });
  const found = getTally(verdicts);
  console.log(`${part} tests, ${mode === EXACT ? "exact floats" : "floats as asked"}: ${found}`);
  const wrong = [...verdicts].filter(([, verdict]) => !verdict.startsWith("pass") && verdict !== "unsupported");
  const changed = await Array.fromAsync(orders, async (seed) => {
    const others = await getVerdicts(official, runner, part, { [SEED]: seed, [MODE]: mode });
    const names = [...verdicts.keys()].filter((test) => others.get(test) !== verdicts.get(test));
    console.log(`  in the random order ${seed}: ${names.length} other verdicts`);
    return names.map((test) => `${test}: ${verdicts.get(test)}, but ${others.get(test)} in the order ${seed}`);
  });
  return [
    ...(found === tally ? [] : [`${part} tests: expected ${tally}`]),
    ...wrong.map(([test, verdict]) => `${test}: ${verdict}`),
    ...changed.flat(),
  ];
});
failures.flat().forEach((failure) => console.log(`FAILED ${failure}`));
process.exit(failures.flat().length === 0 ? 0 : 1);
