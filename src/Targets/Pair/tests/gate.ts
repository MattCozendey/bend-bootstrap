// gate.ts WORK [SEED]: the gate of a pair on its real host. Main is split.bend on WASM, and the helper is work.bend on SPIR-V, or on
// WASM as well. The helper comes from a second book, where a leaf counts as 2: so the count of the result, less the number of
// leaves, says how many leaves the helper did and main used. The mix, and what the user gets, must be those of the sequential
// run of rounds.bend: for each list of offers, and when a machine is not there, is refused, gets lost or has no memory left.
//
//   [SPV_DEVICE=name] bun src/Targets/Pair/tests/gate.ts WORK [SEED]

// imports

import { randomInt } from "node:crypto";
import { copyFileSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { basename, dirname, join, resolve } from "node:path";
import { stop } from "../../../Compiler/bench/programs.ts";
import { getArgs, getOutcome as getHostOutcome, REPO, run, runModule, SEED } from "../../../Shared/shared.ts";
import { getBook, getDefs } from "../../../Solver/scripts/bytes.ts";
import { type Case, type End, type Built, getBuilt, getLeast, getMix, getNext, getSpirvCompiler, getSpirvHost, getWasm, getWorkCase, getWrong } from "../../shared/tests/gates.ts";
import { getSpirvMachine } from "../../Spirv/Model/host.ts";
import { getWasmMachine } from "../../Wasm/Model/host.ts";
import { chooseAll, type Choice, getListed } from "../Model/choice.ts";
import type { Bytes, End as Stop, Machine } from "../Model/machine.ts";
import { getOutcome, type Outcome } from "../Model/raw.ts";
import { COPY, getCoordinator, getPacketed, getScripted, HALT, OPEN, PART, RUN, type Seen, WAIT } from "./coordinator.ts";
import { getManyCoordinator, getPlaced, type Work } from "./many.ts";
import { getFailing, getFixed, getLimited } from "./modules.ts";

// types

// what a user got, and how the run ended
type Session = { readonly said: readonly string[]; readonly end: Outcome | Stop };

type Roles = {
  readonly coordinate?: (coordinator: Machine) => Machine;
  readonly main?: () => Machine;
  readonly helper?: () => Machine;
  readonly ordinary?: () => Machine;
  readonly choose?: Choice;
  readonly isPatient?: boolean;
  // how many responses the user has
  readonly responses?: number;
};

// delivered: how many results main must have used, when that is known. ended: how many coordinators ended without a result, so that
// the ordinary program ran in their place. replays: any when both ways are right
type Want = { readonly delivered?: number; readonly falls?: string; readonly replays?: number | "any"; readonly ended?: number; readonly session?: Session };

// constants

const WORK_FILE = "src/Targets/shared/tests/progs/work.bend";

const DEPTH = 6;
const SIZE = 100;
const ONE = "def one() -> U32:\n  1\n";
const TWO = "def one() -> U32:\n  2\n";

const ROUNDS_FILE = join(REPO, "src/Targets/Pair/tests/progs/rounds.bend");
const SPLIT_FILE = join(REPO, "src/Targets/Pair/tests/progs/split.bend");
const MANY_FILE = join(REPO, "src/Targets/Pair/tests/progs/many.bend");
const MANY = 1000;
const ROUNDS = 3;
const CALL_DEPTH = 3;
const LEAVES = 2 ** CALL_DEPTH;
const JUNK = new Uint8Array(Buffer.from("junk"));
const PAGE = 65536;

// functions

// a file of the repo and all that it imports, one from another
const getFiles = (file: string, seen: ReadonlySet<string> = new Set()): ReadonlySet<string> => {
  if (seen.has(file)) return seen;
  const imports = Array.from(readFileSync(join(REPO, file), "utf8").matchAll(/^import (\.\S+)/gm), ([, path = ""]) => join(dirname(file), path));
  return imports.reduce<ReadonlySet<string>>((files, next) => getFiles(next, files), new Set([...seen, file]));
};

// how the program of the file ends on WASM, built in the folder
const getWasmEnd = (folder: string, file: string, { input }: Case): End => {
  const [inputFile, output] = [join(folder, "input"), join(folder, "output")];
  writeFileSync(inputFile, input);
  const outcome = getHostOutcome(getWasm(folder, file).wasm, inputFile, output);
  return outcome === "result" ? { kind: "result", bytes: readFileSync(output) } : { kind: "other", detail: outcome };
};

// the modules of a session, built in the folder. Its book gets the labels of a turn that Session/impl.bend knows: a program of ours
// cannot name its own constructors so, since Base has Con and Nil
const getSessionBuilt = (folder: string, compiler: string, file: string): Built => {
  const [text = "", book = "", wasm = "", spirv = ""] = ["bendtt", "book", "wasm", "spirv"].map((end) => join(folder, `${basename(file, ".bend")}.${end}`));
  run({ cmd: [process.execPath, join(REPO, "tools/compile.ts"), file, text], env: { ...process.env, UNCHECKED: "1" } });
  writeFileSync(book, getBook(getDefs(Buffer.from(readFileSync(text, "utf8").replace(/\bLive\.(Do|Con|Nil)\b/g, "$1")))));
  runModule(SEED, book, wasm);
  runModule(compiler, book, spirv);
  return { wasm, spirv };
};

const getModule = (file: string): Bytes => new Uint8Array(readFileSync(file));

// a user whose responses are numbers, and what it got
const getUser = (responses: number): { readonly said: string[]; readonly ask: (request: Uint8Array) => Bytes | undefined } => {
  const said: string[] = [];
  return {
    said,
    ask: (request) => {
      said.push(Buffer.from(request).toString("hex"));
      return said.length > responses ? undefined : new Uint8Array(Uint32Array.of(said.length * 1000).buffer);
    },
  };
};

// the run of a program by itself
const getAlone = (machine: Machine, input: Bytes, responses = Infinity): Session => {
  const { said, ask } = getUser(responses);
  let next: Bytes | undefined = input;
  while (next !== undefined) {
    machine.step([next]);
    const end = machine.collect();
    if (end.kind !== "reply") {
      machine.stop();
      return { said, end };
    }
    next = ask(end.bytes);
  }
  machine.stop();
  return { said, end: { kind: "yield" } };
};

const getNumbers = (end: Session["end"]): readonly number[] =>
  end.kind === "halt" && end.bytes.length === 8 ? [...new Uint32Array(end.bytes.slice().buffer)] : [];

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
// at the same places, one from another: a book has the names of its defs from the paths
getFiles(WORK_FILE).forEach((file) => {
  mkdirSync(dirname(join(twoFolder, file)), { recursive: true });
  copyFileSync(join(REPO, file), join(twoFolder, file));
});
const twoFile = join(twoFolder, WORK_FILE);
const text = readFileSync(twoFile, "utf8").replaceAll("\r\n", "\n");
if (text.split(ONE).length !== 2) stop(`${WORK_FILE} has not one def one`);
writeFileSync(twoFile, text.replace(ONE, TWO));

const oneEnd = getWrong(test, "WASM", getWasmEnd(oneFolder, test.file, test));
const twoEnd = getWrong(twoTest, "WASM", getWasmEnd(twoFolder, twoFile, twoTest));

getSpirvHost();
const compiler = getSpirvCompiler(work);
const [rounds, split] = [ROUNDS_FILE, SPLIT_FILE].map((file) => getSessionBuilt(work, compiler, file)) as [Built, Built];
const helper = getBuilt(twoFolder, compiler, twoFile);
const [roundsModule, splitModule, helperModule] = [rounds.wasm, split.wasm, helper.wasm].map(getModule) as [Bytes, Bytes, Bytes];
const [helperProgram, roundsProgram] = [getModule(helper.spirv), getModule(rounds.spirv)];
const device = process.env.SPV_DEVICE ?? "";
const getGpu = (options = {}, program = helperProgram): Machine => getSpirvMachine(program, { device, maxPages: 0, lose: -1, ...options });

const input = new Uint8Array(Uint32Array.of(ROUNDS, CALL_DEPTH, SIZE, Number(seedArg)).buffer);
const right = getAlone(getWasmMachine(roundsModule), input);
const [rightMix, rightLeaves = 0] = getNumbers(right.end);
let cases = 0;
const failures = [...oneEnd, ...twoEnd];
const check = (label: string, isRight: boolean, more: string): void => {
  cases += 1;
  console.log(`${isRight ? "ok  " : "FAIL"} ${label}: ${more}`);
  if (!isRight) failures.push(`FAIL ${label}: ${more}`);
};
// all that follows is compared with it
if (rightLeaves !== ROUNDS * 2 * LEAVES || right.said.length !== ROUNDS) stop(`the sequential run is wrong: ${right.end.kind}, ${rightLeaves} leaves`);

const runPair = (label: string, roles: Roles, want: Want): void => {
  const {
    coordinate = (coordinator: Machine) => coordinator,
    main = () => getWasmMachine(splitModule),
    helper: getHelper = () => getGpu(),
    ordinary = () => getWasmMachine(roundsModule),
    choose = chooseAll,
    isPatient = true,
    responses = Infinity,
  } = roles;
  const seen: Seen = { started: 0, delivered: 0, falls: [], replays: 0 };
  const { said, ask } = getUser(responses);
  let ended = 0;
  const end = getOutcome({
    coordinator: () => coordinate(getCoordinator({ helpers: ROUNDS, isPatient }, seen)),
    onFall: () => (ended += 1),
    roles: [() => getPacketed(main()), ...Array.from({ length: ROUNDS }, () => getHelper)],
    ordinary,
    input,
    ask,
    choose,
  });
  const { session = right, falls, replays = 0 } = want;
  const [mix, leaves = 0] = getNumbers(end);
  const delivered = (leaves - rightLeaves) / LEAVES;
  const isRight =
    said.join() === session.said.join() &&
    end.kind === session.end.kind &&
    (end.kind !== "halt" || (mix === rightMix && delivered === (seen.replays + ended > 0 ? 0 : seen.delivered))) &&
    (want.delivered ?? seen.delivered) === seen.delivered &&
    (falls ?? seen.falls.join()) === seen.falls.join() &&
    (replays === "any" || seen.replays === replays) &&
    ended === (want.ended ?? 0);
  check(label, isRight, `${end.kind}, ${seen.started} calls started, ${seen.delivered} delivered, falls: ${seen.falls.join() || "none"}, replays ${seen.replays}, ends of the coordinator ${ended}`);
};

// each list of offers
Array.from({ length: 2 ** ROUNDS }, (_, bits) => Array.from({ length: ROUNDS }, (_, k) => ((bits >> k) & 1) === 1)).forEach((list) => {
  const delivered = list.filter(Boolean).length;
  runPair(`offers ${list.map(Number).join("")}`, { choose: getListed(list) }, { delivered, falls: "" });
});
runPair("a helper on WASM", { helper: () => getWasmMachine(helperModule) }, { delivered: ROUNDS, falls: "" });
runPair("main waits as long as it ran", { isPatient: false }, {});

// the helper fails
runPair("no GPU", { helper: () => getGpu({ device: "no such device" }) }, { delivered: 0, falls: "no machine" });
runPair("a lost GPU", { helper: () => getGpu({ lose: 2 }) }, { delivered: 0, falls: "lost" });
runPair("a refused helper", { helper: () => getWasmMachine(JUNK) }, { delivered: 0, falls: "refused" });
runPair("a helper without memory", { helper: () => getGpu({ maxPages: 1 }) }, { delivered: 0, falls: "out_of_memory" });

// main fails, and the ordinary program runs
const full = { kind: "out_of_memory" } as const;
runPair("a refused main", { main: () => getWasmMachine(JUNK) }, { replays: 1 });
// a round of split.bend is three steps, so this is in the middle of the second one
runPair("main without memory after a request to the user", { main: () => getFailing(getWasmMachine(splitModule), 5, full) }, { replays: 1 });
const isEnough = (pages: number): boolean => getAlone(getWasmMachine(getLimited(roundsModule, pages)), input).end.kind === "halt";
const least = getLeast(0, 65536, isEnough);
const small = (module: Bytes) => () => getWasmMachine(getLimited(module, least));
// split.bend may need more than rounds.bend, and then the ordinary program gives the result
runPair(`main in the least memory of the sequential run, ${least} pages`, { main: small(splitModule), ordinary: small(roundsModule) }, { replays: "any" });
runPair(
  "a replay that ends badly after new requests",
  { main: () => getWasmMachine(JUNK), ordinary: () => getFixed([{ kind: "reply", bytes: Uint8Array.of(1) }, { kind: "reply", bytes: Uint8Array.of(2) }, { kind: "no_result" }]) },
  { replays: 1, session: { said: ["01", "02"], end: { kind: "no_result" } } },
);
// in the middle of the run, after a request to the user
runPair("a coordinator without memory", { coordinate: (coordinator) => getFailing(coordinator, 6, full) }, { ended: 1 });
runPair("a coordinator without memory at its start", { coordinate: (coordinator) => getFailing(coordinator, 0, full) }, { ended: 1 });
runPair("a user that leaves", { responses: 1 }, { session: getAlone(getWasmMachine(roundsModule), input, 1) });

// copies: the first request of rounds.bend, found in the first pages that have it, stays the same while the machine goes on
const getCopied = (getMachine: () => Machine, at: number, size: number): Uint8Array => {
  const script = getScripted(function* (length) {
    yield [OPEN, 0, PART, 0, 0, length, RUN, 0, WAIT, 0, COPY, 0, at, size, RUN, 0, WAIT, 0];
    return [HALT, 1, 0, size];
  });
  const end = getOutcome({ coordinator: () => script, roles: [getMachine], ordinary: getMachine, input, ask: () => undefined, choose: chooseAll });
  return end.kind === "halt" ? end.bytes : new Uint8Array();
};
([["WASM", () => getWasmMachine(roundsModule)], ["SPIR-V", () => getGpu({}, roundsProgram)]] as const).forEach(([name, getMachine]) => {
  const request = Buffer.from(right.said[0]!, "hex");
  // 1 page, 2, 4 and so on, up to 64 MiB
  const at = Array.from({ length: 11 }, (_, k) => PAGE * 2 ** k).reduce(
    (found, size) => (found >= 0 ? found : Buffer.from(getCopied(getMachine, 0, size)).indexOf(request)),
    -1,
  );
  const copy = Buffer.from(getCopied(getMachine, at, request.length));
  check(`a copy from ${name}`, at >= 0 && copy.equals(request), `${copy.length} bytes from ${at}`);
});

// many calls in one step (many.bend). Steps and requests must be those of a few calls, and a step of the helper must take fewer
// dispatches than it has calls. most: how many calls the helper gets in a step
const many = getSessionBuilt(work, compiler, MANY_FILE);
const [manyModule, manyProgram] = [getModule(many.wasm), getModule(many.spirv)];
const getMany = (count: number, most: number): Work & { readonly isRight: boolean; readonly dispatches: number } => {
  const done: Work = { steps: [0, 0], requests: 0 };
  const helperMachine = getSpirvMachine(manyProgram, { device, maxPages: 0, lose: -1 });
  const end = getOutcome({
    coordinator: () => getManyCoordinator(most, done),
    roles: [() => getPlaced(getWasmMachine(manyModule)), () => getPlaced(helperMachine)],
    ordinary: () => getFixed([]),
    input: new Uint8Array(Uint32Array.of(count, Number(seedArg)).buffer),
    ask: () => undefined,
    choose: chooseAll,
  });
  const sum = Array.from({ length: count }, (_, k) => k + 1).reduce((all, t) => (all + getMix(t, getNext(getMix(Number(seedArg), t)))) >>> 0, 0);
  const isRight = end.kind === "halt" && Buffer.from(end.bytes).equals(Buffer.from(Uint32Array.of(sum).buffer));
  return { ...done, isRight, dispatches: helperMachine.getDispatches() };
};
const few = getMany(10, 10);
const all = getMany(MANY, MANY);
[few, all].forEach(({ isRight, steps, requests, dispatches }, k) =>
  check(
    `${[10, MANY][k]} calls in one step`,
    isRight && steps.join() === "2,1" && requests === 3 && dispatches < MANY,
    `steps of main and helper ${steps.join(" and ")}, ${requests} requests, ${dispatches} dispatches`,
  ),
);

console.log(`${cases} cases of a pair on ${device || "the first device"}; ${failures.length} failures`);
failures.forEach((line) => console.error(line));
process.exit(failures.length === 0 ? 0 : 1);
