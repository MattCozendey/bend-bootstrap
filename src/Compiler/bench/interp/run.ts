// run.ts: does the optimizer gain from an argument that it knows? The two programs of this folder
// run the same script on each byte of 1 MB: script_input.bend reads the script from its input, and
// script_const.bend has it in its source. The script prints the median time of 7 runs of each
// module, and stops when their results differ.
//
//   bun|node run.ts SCRIPT_INPUT.wasm SCRIPT_CONST.wasm

// imports

import { readFileSync } from "node:fs";
import { basename } from "node:path";

// types

// what a module exports to its host (src/Targets/Wasm/Model/impl.bend, Host)
type Exports = {
  readonly memory: WebAssembly.Memory;
  readonly alloc: (size: number) => number;
  readonly run: (address: number, size: number) => number;
};

type Run = { readonly time: number; readonly out: string };

// constants

// x, 31, *, 7, +, x, ^, 17, *, x, +, 99, ^, x: a number n of the script is the byte n + 4
const SCRIPT = [0, 35, 2, 11, 1, 0, 3, 21, 2, 0, 1, 103, 3, 0];
const SIZE = 1_000_000;
const RUNS = 7;

// functions

const getInput = (): Uint8Array =>
  Uint8Array.from({ length: SCRIPT.length + SIZE }, (_, i) => SCRIPT[i] ?? (Math.imul(i, 0x9e3779b1) >>> 13) & 255);

const getRun = (module: WebAssembly.Module, input: Uint8Array): Run => {
  const { memory, alloc, run } = new WebAssembly.Instance(module, {}).exports as Exports;
  const address = alloc(input.length) >>> 0;
  new Uint8Array(memory.buffer).set(input, address);
  const start = performance.now();
  const status = run(address, input.length);
  const time = performance.now() - start;
  const [at, size] = new Uint32Array(memory.buffer, 0, 2);
  return { time, out: `status ${status}, ${Buffer.from(memory.buffer, at, size).toString("hex")}` };
};

const getMedian = (times: readonly number[]): number => times.toSorted((a, b) => a - b)[Math.floor(times.length / 2)] ?? NaN;

// side effects

const input = getInput();
const outs = process.argv.slice(2).map((path) => {
  const module = new WebAssembly.Module(readFileSync(path));
  const runs = Array.from({ length: RUNS }, () => getRun(module, input));
  console.log(`${basename(path)}: ${getMedian(runs.map(({ time }) => time)).toFixed(1)} ms, ${runs[0]?.out}`);
  return runs[0]?.out;
});
if (new Set(outs).size !== 1) throw new Error("the results differ");
