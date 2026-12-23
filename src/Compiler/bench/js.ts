// js.ts: the benchmark's reference, the JS that `bend -o` writes for a program. That JS recurses on
// lists, so getJsCells times it in a child with a large stack, which runs this file as a script: it
// writes the cells of the inputs (measure.ts), as node:v8 serializes them, to stdout. Speed is a
// priority in this file (AGENTS.md 2.5.1): it reads the output with a mutating loop.
//
//   bun|node js.ts PROGRAM.mjs LEAST MOST INPUT...

// imports

import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { deserialize, serialize } from "node:v8";
import { type Cell, getCells, IS_BUN, type Rounds, type Runner, warmUp } from "./measure.ts";

// types

// the list of bytes of README 1.3
type List<T> =
  | { readonly $: "Nil" }
  | { readonly $: "Con"; readonly head: T; readonly tail: List<T> };
type Word =
  | { readonly $: "WNil" }
  | { readonly $: "WCon"; readonly head: boolean; readonly tail: Word };

// constants

const LABEL = "js";

// the size of the child's stack in KiB, of which node may use all but 50 MiB
const STACK = 1_953_125;
const STACK_FLAGS = IS_BUN ? [] : [`--stack-size=${STACK - 51_200}`];
const STACK_ENV = { ...process.env, BUN_JSC_maxPerThreadStackUsage: String(STACK * 1024) };

// functions

const getWord = (b: number, n: number): Word =>
  n === 0 ? { $: "WNil" } : { $: "WCon", head: (b & 1) === 1, tail: getWord(b >> 1, n - 1) };

const getByte = (w: Word): number =>
  w.$ === "WNil" ? 0 : (w.head ? 1 : 0) | (getByte(w.tail) << 1);

// the cell of the JS file on each input, a file too
export const getJsCells = (
  js: string,
  { least, most }: Rounds,
  inputs: readonly string[],
): readonly Cell[] => {
  const { status, stdout } = spawnSync(
    "sh",
    [
      "-c",
      `ulimit -s ${STACK} && exec "$0" "$@"`,
      process.execPath,
      ...STACK_FLAGS,
      import.meta.filename,
      js,
      String(least),
      String(most),
      ...inputs,
    ],
    { stdio: ["ignore", "pipe", "inherit"], env: STACK_ENV, maxBuffer: Infinity },
  );
  return status === 0
    ? deserialize(stdout)
    : inputs.map(() => ({ label: LABEL, output: "js.ts failed", times: [], memory: 0 }));
};

// side effects

if (import.meta.main) {
  const [js = "", least, most, ...files] = process.argv.slice(2);
  const { default: program } = await import(pathToFileURL(js).href);
  const words = Array.from({ length: 256 }, (_, b) => getWord(b, 8));
  const runner: Runner = {
    label: LABEL,
    run: (input) => {
      const start = performance.now();
      const list = input.reduceRight<List<Word | undefined>>(
        (tail, b) => ({ $: "Con", head: words[b], tail }),
        { $: "Nil" },
      );
      const bytes: number[] = [];
      for (let r: List<Word> = program.main(list); r.$ === "Con"; r = r.tail)
        bytes.push(getByte(r.head));
      const output = Uint8Array.from(bytes);
      return { output, ms: performance.now() - start, memory: 0 };
    },
  };
  const rounds: Rounds = { least: Number(least), most: Number(most) };
  const inputs = files.map((file) => readFileSync(file));
  warmUp([runner], inputs);
  process.stdout.write(serialize(inputs.flatMap((input) => getCells([runner], input, rounds))));
}
