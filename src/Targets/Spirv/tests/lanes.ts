// lanes.ts WORK [SEED]: whether a program on SPIR-V gets real work done by many lanes, and loses nothing by it. The work
// of a run is its number of dispatches, each with the same number of turns for each lane, so it has no noise.
//
//   [SPV_ICD=driver.so] [SPV_DEVICE=name] [SPVHOST=bin] [TIMES=1] bun src/Targets/Spirv/tests/lanes.ts WORK [SEED]
//
// SEED picks the inputs, and another run with it has the same ones. TIMES=1 adds the limits of time, for a real GPU with
// nothing beside it. On SwiftShader, only the results and the runs with little memory count.

// imports

import { createHash, randomInt } from "node:crypto";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { getWorker } from "../../../Compiler/bench/causes.ts";
import { stop } from "../../../Compiler/bench/programs.ts";
import { getArgs } from "../../../Shared/shared.ts";
import {
  type Built,
  type Case,
  type End,
  getArraysCase,
  getBitonicCase,
  getBuilt,
  getKeepCase,
  getLeafCount,
  getLeast,
  getLengthCase,
  getShareCase,
  getSpirvCompiler,
  getSpirvEnd,
  getSpirvHost,
  getWorkCase,
  getWrong,
  type Shape,
} from "../../shared/tests/gates.ts";

// types

type Round = { readonly turns: number; readonly groups: number };

// what a run asks of spvhost, as its options --turns, --groups, --rounds and --max-pages. What is not here, the product
// chooses. The host starts the rounds again at their end
type Options = {
  readonly turns?: number;
  readonly groups?: number;
  readonly rounds?: readonly Round[];
  readonly maxPages?: number;
};

// the last line that spvhost --stats says, as JSON. ms: the time of the run, without the start of the driver and the
// compiler of the driver; pages: of each buffer; collections: those that a lane makes alone; stops: those that stop all
// lanes; both are null when the program offers no work to other lanes. What else the host says, the report shows
type Stats = {
  readonly device: string;
  readonly ms: number;
  readonly dispatches: readonly Round[];
  readonly pages: readonly number[];
  readonly collections: number | null;
  readonly stops: number | null;
};

// wrong: what is wrong with the end. There are no stats without a result
type Run = { readonly name: string; readonly end: End; readonly wrong: readonly string[]; readonly stats?: Stats };

// what picks the inputs
type Picks = { readonly seed: string };

// what each run needs. resultCases: with the inputs that the seed picks; built: the programs, by their files
type Bench = Picks & {
  readonly work: string;
  readonly host: readonly string[];
  readonly resultCases: readonly Case[];
  readonly built: ReadonlyMap<string, Built>;
};

// constants

const PAGE = 65536;
const WORD = 8;

const COUNTS = [1, 2, 8, 32, 128];
// the lanes of a run whose number of lanes changes at each dispatch
const CHANGING = [1, 8, 1, 128, 2, 32];
const TURNS = [500, 2000];
const [SHORT, LONG] = [500, 2000];

// a tree of 2^6 leaves, whose one lane takes about this many dispatches
const DEPTH = 6;
const DISPATCHES = 1024;
// the size of the leaves in the run that finds the right one
const PILOT = 100;

// half of the ideal is enough. A fork may cost a dispatch to give a call away, and one to take its result
const SLACK = 2;
const FORK = 2;

const KEEP_DEPTH = 13;
// the pages that 8 lanes get beside the ones that one lane needs
const NURSERIES = 96;
// the program makes this many times the memory that it has
const FILLS = 2;

const SHARE_STEPS = 200;
const SHARE_ROUNDS = [4, 20] as const;
const SHARE_LIMIT = 2;

const COLLECTIONS_LIMIT = 3;
const STOPS_LIMIT = 2;

// the programs that no fork helps
const SINGLE = [getLengthCase("deep", 20_000), getLengthCase("count", 2_000)];

const PAIRS = 11;
const LEAST_MS = 100;
const GAIN_LIMIT = 0.5;
const LOSS_LIMIT = 1.02;

// functions

const getMedian = (values: readonly number[]): number =>
  values.toSorted((a, b) => a - b)[Math.floor(values.length / 2)] as number;

// what the host said as its stats
const tryStats = (said: string): Stats | undefined => {
  try {
    const stats = JSON.parse(said.split("\n").at(-1) ?? "") as Partial<Stats>;
    return Array.isArray(stats.dispatches) ? (stats as Stats) : undefined;
  } catch {
    return undefined;
  }
};

const getDispatches = ({ stats }: Run): number => stats?.dispatches.length ?? NaN;

const getReport = ({ name, stats }: Run): string => {
  if (stats === undefined) return `${name}: no result`;
  const { dispatches, ...rest } = stats;
  const last = dispatches.at(-1)?.groups;
  const settled = dispatches.findLastIndex(({ groups }) => groups !== last) + 1;
  return `${name}: ${dispatches.length} dispatches, ${last} lanes from dispatch ${settled} on, ${JSON.stringify(rest)}`;
};

// a line when the value is not at most the limit, also when it is no number
const getOver = (what: string, value: number, limit: number): readonly string[] =>
  value <= limit ? [] : [`FAIL ${what}: ${value.toFixed(2)}, limit ${limit.toFixed(2)}`];

// the most dispatches for work that one lane does in alone, on so many lanes. path: the dispatches of the longest chain of
// calls where each waits for the one before
const getLimit = (alone: number, lanes: number, path: number): number => SLACK * (alone / lanes + path);

// a number from low to high, by the seed and what it is for
const getPick = ({ seed }: Picks, what: string, low: number, high: number): number =>
  low + (createHash("sha256").update(`${seed} ${what}`).digest().readUInt32LE() % (high - low + 1));
const getPickedSeed = (picks: Picks, what: string): number => getPick(picks, what, 0, 2 ** 32 - 1);

// a run of a case. Each run has a cache folder of its own, so that the product knows nothing of an earlier one
const getRun = ({ work, host, built }: Bench, test: Case, { turns, groups, rounds, maxPages }: Options): Run => {
  const options = [
    ...(turns === undefined ? [] : ["--turns", `${turns}`]),
    ...(groups === undefined ? [] : ["--groups", `${groups}`]),
    ...(rounds === undefined ? [] : ["--rounds", rounds.map((round) => `${round.turns}:${round.groups}`).join(",")]),
    ...(maxPages === undefined ? [] : ["--max-pages", `${maxPages}`]),
  ];
  const cache = mkdtempSync(join(work, "cache-"));
  const input = join(work, "input");
  writeFileSync(input, test.input);
  const how = options.join(" ") || "no option";
  const { end, said } = getSpirvEnd([...host, "--stats", ...options, (built.get(test.file) as Built).spirv, input], {
    ...process.env,
    XDG_CACHE_HOME: cache,
    LOCALAPPDATA: cache,
  });
  rmSync(cache, { recursive: true });
  const name = `${test.label}, ${how}`;
  const stats = end.kind === "result" ? tryStats(said) : undefined;
  if (end.kind === "result" && stats === undefined) stop(`${name}: the host gave no stats as JSON, but: ${said}`);
  return { name, end, wrong: getWrong(test, how, end), stats };
};

// the smallest --max-pages with which one lane gives the result
const getLeastPages = (bench: Bench, test: Case, turns: number): number =>
  getLeast(
    0,
    Math.max(...(getRun(bench, test, { turns, groups: 1 }).stats?.pages ?? [0])),
    (maxPages) => getRun(bench, test, { turns, groups: 1, maxPages }).wrong.length === 0,
  );

// each case gives its result on each number of lanes
const getResultFailures = (bench: Bench): readonly string[] =>
  bench.resultCases.flatMap((test) =>
    TURNS.flatMap((turns) =>
      [
        ...COUNTS.map((groups): Options => ({ turns, groups })),
        { rounds: CHANGING.map((groups) => ({ turns, groups })) },
      ].flatMap((options) => getRun(bench, test, options).wrong),
    ),
  );

// with as little memory as one lane needs, more lanes give the same result; with less, that or out of memory
const getMemoryFailures = (bench: Bench): readonly string[] => {
  const test = getKeepCase(8, 6, getPickedSeed(bench, "little"));
  const least = getLeastPages(bench, test, SHORT);
  console.log(`${test.label}: one lane needs ${least} pages`);
  return COUNTS.flatMap((groups) => {
    const less = getRun(bench, test, { turns: SHORT, groups, maxPages: least - 1 });
    return [
      ...getRun(bench, test, { turns: SHORT, groups, maxPages: least }).wrong,
      ...(less.end.kind === "other" && less.end.detail === "out_of_memory" ? [] : less.wrong),
    ];
  });
};

// many lanes share the work, in each shape
const getSpreadFailures = (bench: Bench, size: number): readonly string[] => {
  // levels: the forks one after another on the longest path
  const getShapeFailures = (shape: Shape, depth: number, levels: number, counts: readonly number[]): readonly string[] => {
    const test = getWorkCase(shape, depth, size, getPickedSeed(bench, `spread ${shape}`));
    const alone = getRun(bench, test, { turns: LONG, groups: 1 });
    const runs = counts.map((groups) => ({ groups, run: getRun(bench, test, { turns: LONG, groups }) }));
    [alone, ...runs.map(({ run }) => run)].forEach((run) => console.log(getReport(run)));
    const path = getDispatches(alone) / getLeafCount(shape, depth) + FORK * levels;
    return [
      ...alone.wrong,
      ...runs.flatMap(({ groups, run }) => [
        ...run.wrong,
        ...(groups === 8 || groups === 32
          ? getOver(`dispatches of ${run.name}`, getDispatches(run), getLimit(getDispatches(alone), groups, path))
          : []),
      ]),
    ];
  };
  return [
    ...getShapeFailures("even", DEPTH, DEPTH, [2, 8, 32, 128]),
    ...getShapeFailures("chain", 2 ** DEPTH - 1, 2 ** DEPTH - 1, [2, 8, 32, 128]),
    ...getShapeFailures("pair", DEPTH, DEPTH, [8]),
    ...getShapeFailures("constructor", DEPTH, DEPTH, [8]),
    ...getShapeFailures("argument", DEPTH, DEPTH, [8]),
    // four calls are three forks
    ...getShapeFailures("four", DEPTH / 2, (3 * DEPTH) / 2, [8]),
  ];
};

// lanes go on together after a collection
const getTogetherFailures = (bench: Bench): readonly string[] => {
  const seed = getPickedSeed(bench, "together");
  const getTest = (rounds: number): Case => getKeepCase(KEEP_DEPTH, rounds, seed);
  const getMade = (rounds: number): number => {
    const test = getTest(rounds);
    return getWorker(readFileSync((bench.built.get(test.file) as Built).wasm), ({ name }) => name)(test.input).work.made * WORD;
  };
  const least = getLeastPages(bench, getTest(3), LONG);
  const maxPages = least + NURSERIES;
  const [made2, made4] = [getMade(2), getMade(4)];
  const rounds = 4 + Math.max(0, Math.ceil((FILLS * maxPages * PAGE - made4) / ((made4 - made2) / 2)));
  const test = getTest(rounds);
  const [alone, together] = [1, 8].map((groups) => getRun(bench, test, { turns: LONG, groups, maxPages })) as [Run, Run];
  [alone, together].forEach((run) => console.log(getReport(run)));
  // each round, the build and the fold go down the tree and up again
  const path = getDispatches(alone) / 2 ** KEEP_DEPTH + FORK * KEEP_DEPTH * (rounds + 2);
  const limit = getLimit(getDispatches(alone), 8, path);
  // 8 lanes until the memory is full once, then one
  const early = (maxPages * PAGE) / getMade(rounds);
  const cheat = getDispatches(alone) * (1 - (7 / 8) * early);
  if (!(limit < cheat)) stop(`${test.label}: a limit of ${limit} lets one lane after a collection pass, with ${cheat}`);
  return [
    ...alone.wrong,
    ...together.wrong,
    ...getOver(`dispatches of ${together.name}`, getDispatches(together), limit),
  ];
};

// a later round costs what it makes, and not the size of the value that its calls get
const getSharingFailures = (bench: Bench): readonly string[] => {
  const seed = getPickedSeed(bench, "sharing");
  const getDepthCost = (depth: number): { readonly cost: number; readonly wrong: readonly string[] } => {
    const runs = SHARE_ROUNDS.map((rounds) =>
      getRun(bench, getShareCase("rounds", depth, rounds, SHARE_STEPS, seed), { turns: SHORT, groups: 8 }),
    ) as [Run, Run];
    const cost = (getDispatches(runs[1]) - getDispatches(runs[0])) / (SHARE_ROUNDS[1] - SHARE_ROUNDS[0]);
    console.log(`share, depth ${depth}: ${cost} dispatches for a later round`);
    return { cost, wrong: runs.flatMap(({ wrong }) => wrong) };
  };
  const [low, high] = [getDepthCost(8), getDepthCost(12)];
  return [
    ...low.wrong,
    ...high.wrong,
    ...getOver("cost of a later round, depth 12 against depth 8", high.cost / low.cost, SHARE_LIMIT),
  ];
};

// more garbage means more collections of one lane, and not more stops of all
const getStopFailures = (bench: Bench, size: number): readonly string[] => {
  const [small, large] = [size, 4 * size].map((n) =>
    getRun(bench, getWorkCase("even", DEPTH, n, getPickedSeed(bench, "stops")), { turns: LONG, groups: 8 }),
  ) as [Run, Run];
  [small, large].forEach((run) => console.log(getReport(run)));
  const [few, many] = [small.stats?.collections ?? NaN, large.stats?.collections ?? NaN];
  return [
    ...small.wrong,
    ...large.wrong,
    ...(few > 0 && many >= COLLECTIONS_LIMIT * few
      ? []
      : [`FAIL collections of ${large.name}: ${many}, and ${few} for a quarter`]),
    ...getOver(`more stops of ${large.name}`, (large.stats?.stops ?? NaN) - (small.stats?.stops ?? NaN), STOPS_LIMIT),
  ];
};

// the product tries many lanes where they help, and stays with one where they do not
const getDefaultFailures = (bench: Bench, size: number): readonly string[] => {
  const free = getRun(bench, getWorkCase("even", DEPTH, size, getPickedSeed(bench, "default")), {});
  const single = SINGLE.map((test) => getRun(bench, test, {}));
  [free, ...single].forEach((run) => console.log(getReport(run)));
  return [
    ...[free, ...single].flatMap(({ wrong }) => wrong),
    ...(free.stats?.dispatches.some(({ groups }) => groups > 1) ? [] : [`FAIL ${free.name}: one lane in each dispatch`]),
    ...single.flatMap(({ name, stats }) =>
      stats?.dispatches.every(({ groups }) => groups === 1) ? [] : [`FAIL ${name}: more than one lane`],
    ),
  ];
};

// the time without an option against the one of one lane
const getTimeFailures = (bench: Bench, size: number): readonly string[] => {
  // the case, larger until one lane takes long enough
  const getLong = (getTest: (scale: number) => Case, scale = 1): Case =>
    (getRun(bench, getTest(scale), { groups: 1 }).stats?.ms ?? Infinity) >= LEAST_MS
      ? getTest(scale)
      : getLong(getTest, 2 * scale);
  const getPairFailures = (test: Case, limit: number): readonly string[] => {
    const pairs = Array.from({ length: PAIRS }, (_, k) => {
      const order: readonly Options[] = k % 2 === 0 ? [{ groups: 1 }, {}] : [{}, { groups: 1 }];
      const runs = order.map((options) => ({ options, run: getRun(bench, test, options) }));
      const getMs = (isFree: boolean): number =>
        runs.find(({ options }) => (options.groups === undefined) === isFree)?.run.stats?.ms ?? NaN;
      return { alone: getMs(false), free: getMs(true), wrong: runs.flatMap(({ run }) => run.wrong) };
    });
    const [alone, free] = [getMedian(pairs.map((pair) => pair.alone)), getMedian(pairs.map((pair) => pair.free))];
    console.log(`${test.label}: ${free} ms, ${alone} ms with one lane`);
    return [
      ...pairs.flatMap(({ wrong }) => wrong),
      ...getOver(`time of ${test.label} against one lane`, free / alone, limit),
    ];
  };
  return [
    ...getPairFailures(getLong((scale) => getWorkCase("even", DEPTH, scale * size, 1)), GAIN_LIMIT),
    ...getPairFailures(getLong((scale) => getLengthCase("deep", scale * 20_000)), LOSS_LIMIT),
    ...getPairFailures(getLong((scale) => getLengthCase("count", scale * 2_000)), LOSS_LIMIT),
    ...getPairFailures(getLong((scale) => getWorkCase("even", 10 + Math.log2(scale), 0, 1)), LOSS_LIMIT),
  ];
};

const getLaneFailures = (bench: Bench): readonly string[] => {
  const pilot = getRun(bench, getWorkCase("even", DEPTH, PILOT, 1), { turns: LONG, groups: 1 });
  // the size of a leaf with which one lane takes about DISPATCHES
  const size = Math.round((PILOT * DISPATCHES) / getDispatches(pilot));
  if (!Number.isFinite(size)) stop(pilot.wrong.join("\n"));
  const bitonic = [1, 8, 128].map((groups) => getRun(bench, getBitonicCase(8), { turns: LONG, groups }));
  bitonic.forEach((run) => console.log(getReport(run)));
  return [
    ...pilot.wrong,
    ...bitonic.flatMap(({ wrong }) => wrong),
    ...getSpreadFailures(bench, size),
    ...getTogetherFailures(bench),
    ...getSharingFailures(bench),
    ...getStopFailures(bench, size),
    ...getDefaultFailures(bench, size),
    ...(process.env.TIMES === "1" ? getTimeFailures(bench, size) : []),
  ];
};

// side effects

const [workArg, seedArg] = process.argv.length > 3 ? getArgs("WORK", "SEED") : [...getArgs("WORK"), `${randomInt(2 ** 32)}`];
const work = resolve(workArg);
mkdirSync(work, { recursive: true });
console.log(`seed ${seedArg}`);

const picks = { seed: seedArg };
const compiler = getSpirvCompiler(work);
const getOne = (what: string, low: number, high: number): number => getPick(picks, what, low, high);
const resultCases = [
  getWorkCase("even", getOne("even depth", 3, 6), getOne("even size", 10, 60), getPickedSeed(picks, "even")),
  getWorkCase("chain", getOne("chain depth", 5, 40), getOne("chain size", 10, 60), getPickedSeed(picks, "chain")),
  getKeepCase(getOne("keep depth", 4, 8), getOne("keep rounds", 3, 8), getPickedSeed(picks, "keep")),
  getShareCase(
    "rounds",
    getOne("share depth", 4, 8),
    getOne("share rounds", 4, 20),
    getOne("share steps", 0, 99),
    getPickedSeed(picks, "share"),
  ),
  getShareCase("given", 30, 0, getOne("given steps", 0, 99), getPickedSeed(picks, "given")),
  getShareCase("taken", 30, 0, getOne("taken steps", 0, 99), getPickedSeed(picks, "taken")),
  // enough arrays that the first lane frees some, beside a call that keeps an array, or cells from before the first one
  getArraysCase("kept", 20_000, 20, 50, getPickedSeed(picks, "kept")),
  getArraysCase("held", 20_000, 20, 50, getPickedSeed(picks, "held")),
  getBitonicCase(getOne("bitonic depth", 4, 7)),
];
const built: ReadonlyMap<string, Built> = new Map(
  Array.from(new Set([...resultCases, ...SINGLE].map(({ file }) => file)), (file) => [file, getBuilt(work, compiler, file)]),
);
// the first run says whether the host has what this script needs
const bench: Bench = { ...picks, work, host: getSpirvHost(), resultCases, built };
const first = getRun(bench, getLengthCase("count", 5), { rounds: [{ turns: SHORT, groups: 1 }] });
if (first.stats === undefined) stop(`the host does not run with --rounds. ${first.wrong.join("\n")}`);
const device = first.stats?.device ?? "";
console.log(`device ${device}`);

const failures = [
  ...getResultFailures(bench),
  ...getMemoryFailures(bench),
  ...(device.includes("SwiftShader") ? [] : getLaneFailures(bench)),
];
failures.forEach((line) => console.error(line));
console.log(`lanes on ${device}, seed ${seedArg}: ${failures.length} failures`);
process.exit(failures.length === 0 ? 0 : 1);
