// How bench.ts, for WASM modules, and js.ts, for the JS of `bend -o`, time runs.

// imports

import { isDeepStrictEqual } from "node:util";

// types

type Bytes = Uint8Array<ArrayBuffer>;

// a program, or a compiler, with its host: its name in the tables, and a run of it on an input,
// which the host times. memory is the size of its memory after the run, or 0 when the host does not
// know it. A run without an output throws.
export type Runner = {
  readonly label: string;
  readonly run: (input: Bytes) => {
    readonly output: Bytes;
    readonly ms: number;
    readonly memory: number;
  };
};

// the runs of a runner on one input: the output of each of them, or why there is none
export type Cell = {
  readonly label: string;
  readonly output: Bytes | string;
  readonly times: readonly number[];
  readonly memory: number;
};

// how many rounds of runs an input gets: after the least, no new round starts once there was
// ROUNDS_MS for each runner
export type Rounds = { readonly least: number; readonly most: number };

// constants

export const IS_BUN = process.versions.bun !== undefined;

// how long a runner runs before its times count, so that the engine has compiled its code
const WARMUP_MS = 250;
const ROUNDS_MS = 2000;

// functions

const tryRun = ({ label, run }: Runner, input: Bytes): Cell => {
  try {
    const { output, ms, memory } = run(input);
    return { label, output, times: [ms], memory };
  } catch (error) {
    return { label, output: String(error), times: [], memory: 0 };
  }
};

// runs each runner on the first of its inputs
export const warmUp = (runners: readonly Runner[], [input]: readonly Bytes[]): void =>
  runners.forEach((runner) => {
    const end = performance.now() + WARMUP_MS;
    while (input !== undefined && performance.now() < end) tryRun(runner, input);
  });

// the cell of each runner on the input. The runners take turns in a round, so what else slows the
// machine down slows them all down.
export const getCells = (
  runners: readonly Runner[],
  input: Bytes,
  { least, most }: Rounds,
): readonly Cell[] => {
  const end = performance.now() + ROUNDS_MS * runners.length;
  const getRound = (): readonly Cell[] => runners.map((runner) => tryRun(runner, input));
  const first = getRound();
  const others = Array.from({ length: most - 1 }).reduce<readonly (readonly Cell[])[]>(
    (done, _, k) => (k + 1 >= least && performance.now() > end ? done : [...done, getRound()]),
    [],
  );
  return first.map(({ label, output }, k) => {
    const runs = [first, ...others].flatMap((round) => round.slice(k, k + 1));
    return {
      label,
      output: runs.every((run) => isDeepStrictEqual(run.output, output))
        ? output
        : "its runs differ",
      times: runs.flatMap(({ times }) => times),
      memory: Math.max(...runs.map(({ memory }) => memory)),
    };
  });
};
