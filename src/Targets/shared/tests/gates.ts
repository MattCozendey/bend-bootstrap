// What the gates of the targets share: the programs of progs/ with the results that they must give, and how a program is
// built and run. The results come from plain arithmetic on arrays, and from nothing of our compiler.

// imports

import { existsSync } from "node:fs";
import { basename, join } from "node:path";
import { getOutcome, REPO, run, runModule, SEED } from "../../../Shared/shared.ts";

// types

export type Bytes = Uint8Array<ArrayBuffer>;

// a program, by its file, with an input and what it must give
export type Case = { readonly label: string; readonly file: string; readonly input: Bytes; readonly want: Bytes };

export type Shape = (typeof SHAPES)[number];

// a program on each target, by the files
export type Built = { readonly wasm: string; readonly spirv: string };

// how a run ended
export type End =
  | { readonly kind: "result"; readonly bytes: Uint8Array }
  | { readonly kind: "other"; readonly detail: string };

// constants

export const PROGS = join(import.meta.dirname, "progs");
const OLD_PROGS = join(REPO, "src/Compiler/tests/progs");
const COMPILE_BEND = join(REPO, "src/Targets/Spirv/tests/compile.bend");
const HOST_DIR = join(REPO, "src/Targets/Spirv/Model/host");
const HOST_BIN = join(HOST_DIR, "target/release", process.platform === "win32" ? "spvhost.exe" : "spvhost");

// the ends without a result: the exit code of the host, how its last line starts, and the name of the end. The code alone is not
// enough: on Windows, a driver that crashes ends the host with 0xC0000005, and bun gives the last byte of that, which is 5
const OTHERS = [
  [4, /^(\{"end":")?out of memory\b/, "out_of_memory"],
  [5, /^(\{"end":")?no result\b/, "no_result"],
  [7, /^spvhost: refused\b/, "refused"],
] as const;

// the bytes of a frame of the host before its content
const FRAME = 5;

// the shapes of work.bend, by their numbers
const SHAPES = ["even", "chain", "pair", "constructor", "argument", "four"] as const;
// the modes of share.bend, by their numbers
const MODES = ["rounds", "given", "taken"] as const;
// those of arrays.bend
const KEEPERS = ["kept", "held"] as const;

// functions

const getBytes = (...numbers: readonly number[]): Bytes => new Uint8Array(Uint32Array.from(numbers).buffer);

export const getNext = (x: number): number => (Math.imul(x, 1664525) + 1) >>> 0;

export const getMix = (a: number, b: number): number => (Math.imul(a, 2654435761) + b) >>> 0;

const getStirred = (steps: number, x: number): number => Array.from({ length: steps }).reduce<number>(getNext, x);

// the numbers of 2^depth leaves, from the left
const getLeaves = (depth: number, seed: number): readonly number[] =>
  Array.from({ length: 2 ** depth }, (_, k) => (Math.imul(seed, 2 ** depth) + k) >>> 0);

// the mix of a full tree with these leaves
const getTreeMix = (leaves: readonly number[]): number =>
  leaves.length === 1
    ? (leaves[0] as number)
    : getTreeMix(leaves.flatMap((x, k) => (k % 2 === 0 ? [getMix(x, leaves[k + 1] as number)] : [])));

export const getLeafCount = (shape: Shape, depth: number): number =>
  shape === "chain" ? depth + 1 : 2 ** (shape === "four" ? 2 * depth : depth);

// work.bend. size: the length of the list that each leaf makes
export const getWorkCase = (shape: Shape, depth: number, size: number, seed: number): Case => {
  const getLeaf = (i: number): number =>
    Array.from({ length: size }).reduce<readonly [number, number]>(
      ([sum, x]) => [(Math.imul(sum, 31) + x) >>> 0, getNext(x)],
      [0, i],
    )[0];
  const mix =
    shape === "chain"
      ? Array.from({ length: depth }, (_, p) => getLeaf((seed + p + 1) >>> 0)).reduce(
          (rest, leaf) => getMix(leaf, rest),
          getLeaf(seed),
        )
      : getTreeMix(getLeaves(shape === "four" ? 2 * depth : depth, seed).map(getLeaf));
  return {
    label: `work ${shape}, depth ${depth}, size ${size}, seed ${seed}`,
    file: join(PROGS, "work.bend"),
    input: getBytes(SHAPES.indexOf(shape), depth, size, seed),
    want: getBytes(mix, getLeafCount(shape, depth)),
  };
};

export const getKeepCase = (depth: number, rounds: number, seed: number): Case => ({
  label: `keep, depth ${depth}, ${rounds} rounds, seed ${seed}`,
  file: join(PROGS, "keep.bend"),
  input: getBytes(depth, rounds, seed),
  want: getBytes(
    getTreeMix(
      Array.from({ length: rounds })
        .reduce<readonly (readonly number[])[]>(
          (leaves) => leaves.toReversed().map(([a, ...rest]) => [...rest, ((a as number) + 1) >>> 0]),
          getLeaves(depth, seed).map((x) => Array.from({ length: 8 }, (_, k) => getStirred(k, x))),
        )
        .map((leaf) => leaf.reduce((sum, x) => getMix(sum, x))),
    ),
  ),
});

// share.bend. steps: the work of each call beside its way through the value
export const getShareCase = (
  mode: (typeof MODES)[number],
  depth: number,
  rounds: number,
  steps: number,
  seed: number,
): Case => {
  // the leaf that the bits lead to, the low one first
  const getPlace = (bits: number): number =>
    Array.from({ length: depth }, (_, k) => (bits >>> k) & 1).reduce((place, bit) => 2 * place + bit, 0);
  const getRounds = (): number =>
    getTreeMix(
      Array.from({ length: rounds }).reduce<{ readonly leaves: readonly number[]; readonly x: number }>(
        ({ leaves, x }) => {
          const i = getNext(x);
          const j = getNext(i);
          const k = getNext(j);
          const [a, b] = [i, j].map((bits) => getStirred(steps, leaves[getPlace(bits >>> 16)] as number)) as [number, number];
          return { leaves: leaves.with(getPlace(k >>> 16), (a + b) >>> 0), x: k };
        },
        { leaves: getLeaves(depth, seed), x: seed },
      ).leaves,
    );
  const getPath = (bits: number): number =>
    Array.from({ length: depth }, (_, k) => getStirred(depth - 1 - k, seed)).reduce(
      (sum, number, k) => (getMix(sum, number) + ((bits >>> k) & 1)) >>> 0,
      0,
    );
  const getResult = {
    rounds: getRounds,
    given: () => getMix(getStirred(steps, getPath(seed)), getStirred(steps, getPath(getNext(seed)))),
    taken: () => getMix(getStirred(steps, seed), getPath(seed)),
  }[mode];
  return {
    label: `share ${mode}, depth ${depth}, ${rounds} rounds, ${steps} steps, seed ${seed}`,
    file: join(PROGS, "share.bend"),
    input: getBytes(MODES.indexOf(mode), depth, rounds, steps, seed),
    want: getBytes(getResult()),
  };
};

// arrays.bend. spins: the steps before the first array of the rounds, steps: those of the call beside them
export const getArraysCase = (
  keeper: (typeof KEEPERS)[number],
  spins: number,
  rounds: number,
  steps: number,
  seed: number,
): Case => {
  const getFold = (depth: number, from: number): number =>
    getTreeMix(
      getLeaves(depth, from).map((x) =>
        Array.from({ length: 8 }, (_, k) => getStirred(k, x)).reduce((sum, y) => getMix(sum, y)),
      ),
    );
  const x = Array.from({ length: rounds }).reduce<number>((y) => getMix(y, getFold(12, y)), getStirred(spins, seed));
  return {
    label: `arrays ${keeper}, ${spins} spins, ${rounds} rounds, ${steps} steps, seed ${seed}`,
    file: join(PROGS, "arrays.bend"),
    input: getBytes(KEEPERS.indexOf(keeper), spins, rounds, steps, seed),
    want: getBytes(getMix(getMix(x, getStirred(steps, seed)), keeper === "kept" ? seed : getFold(8, seed))),
  };
};

export const getBitonicCase = (depth: number): Case => {
  const keys = Uint32Array.from({ length: 2 ** depth }, (_, i) => {
    const a = Math.imul(i + 1, 2654435761);
    const b = a ^ (a << 13);
    const c = b ^ (b >>> 17);
    return c ^ (c << 5);
  }).toSorted();
  const [low, high] = [keys.at(0) as number, keys.at(-1) as number];
  return {
    label: `bitonic, depth ${depth}`,
    file: join(PROGS, "bitonic.bend"),
    input: getBytes(depth),
    want: getBytes(
      (Math.imul(getTreeMix(Array.from(keys)), 2654435761) ^ (high + Math.imul(low, 340573321))) + 2246822519,
    ),
  };
};

// deep.bend and count.bend, which have no parallel let: both give the number of bytes, in decimal
export const getLengthCase = (name: "deep" | "count", length: number): Case => ({
  label: `${name}, ${length} bytes`,
  file: join(OLD_PROGS, `${name}.bend`),
  input: new Uint8Array(length).fill(120),
  want: new Uint8Array(Buffer.from(String(length))),
});

// the compiler for SPIR-V, built in the folder work
export const getSpirvCompiler = (work: string): string => {
  const compiler = join(work, "spirv-compile.wasm");
  run({ cmd: [process.execPath, join(REPO, "tools/compile.ts"), COMPILE_BEND, compiler] });
  return compiler;
};

// the module of a program for WASM, built in the folder work, and its book
export const getWasm = (work: string, file: string): { readonly book: string; readonly wasm: string } => {
  const [book, wasm] = ["book", "wasm"].map((end) => join(work, `${basename(file, ".bend")}.${end}`)) as [string, string];
  run({ cmd: [process.execPath, join(REPO, "tools/compile.ts"), file, book], env: { ...process.env, UNCHECKED: "1" } });
  runModule(SEED, book, wasm);
  return { book, wasm };
};

export const getBuilt = (work: string, compiler: string, file: string): Built => {
  const { book, wasm } = getWasm(work, file);
  const spirv = join(work, `${basename(file, ".bend")}.spirv`);
  runModule(compiler, book, spirv);
  return { wasm, spirv };
};

// the host of SPIR-V, built when it is missing, with the driver and the device that the env asks for
export const getSpirvHost = (): readonly string[] => {
  const host = process.env.SPVHOST ?? HOST_BIN;
  if (!existsSync(host)) {
    run({ cmd: ["cargo", "build", "--manifest-path", join(HOST_DIR, "Cargo.toml"), "--release", "--locked"] });
  }
  const { SPV_ICD, SPV_DEVICE } = process.env;
  return [host, ...(SPV_ICD ? ["--icd", SPV_ICD] : []), ...(SPV_DEVICE ? ["--device", SPV_DEVICE] : [])];
};

// how a command of the host of SPIR-V ends, and what it says beside the result
export const getSpirvEnd = (
  cmd: readonly string[],
  env: Readonly<Record<string, string | undefined>> = process.env,
): { readonly end: End; readonly said: string } => {
  const [host = "", ...args] = cmd;
  const { exitCode, stdout, stderr } = Bun.spawnSync([host, "--framed", ...args], { env, stdout: "pipe", stderr: "pipe" });
  const said = `${stderr}`.trim();
  // our programs make no request, so all that a run writes is the frame of its result: 2, the length and the bytes
  const isFrame = exitCode === 0 && stdout[0] === 2 && stdout.length >= FRAME && stdout.length === FRAME + stdout.readUInt32LE(1);
  const last = said.split("\n").at(-1) ?? "";
  const detail = OTHERS.find(([code, start]) => code === exitCode && start.test(last))?.[2] ?? `exit ${exitCode}: ${said}`;
  return { end: isFrame ? { kind: "result", bytes: new Uint8Array(stdout.subarray(FRAME)) } : { kind: "other", detail }, said };
};

// what is wrong with the end of a case: nothing, or one line
export const getWrong = ({ label, want }: Case, how: string, end: End): readonly string[] => {
  if (end.kind === "result" && Buffer.from(want).equals(end.bytes)) return [];
  const got = end.kind === "result" ? Buffer.from(end.bytes).toString("hex") : end.detail;
  return [`FAIL ${label}, ${how}: ${got}, not ${Buffer.from(want).toString("hex")}`];
};

// the least number above low, and up to high, that is enough, when high is
export const getLeast = (low: number, high: number, isEnough: (value: number) => boolean): number => {
  if (high - low <= 1) return high;
  const middle = Math.floor((low + high) / 2);
  return isEnough(middle) ? getLeast(low, middle, isEnough) : getLeast(middle, high, isEnough);
};
