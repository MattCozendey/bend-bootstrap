// run.ts: the exact instructions (src/Compiler/bench/counters.ts) that the module of each file runs on the input
// bytes, and its output bytes. A .bend file is compiled by FRONT (command M); a .book file, by the compiler module
// COMPILER (as measure/fastdefs/compiler.bend, with tools/compile.ts).
//
//   [COMPILER=compiler.wasm] bun measure/fastdefs/run.ts INPUT_HEX FILE...

// imports

import { readFileSync } from "node:fs";
import { getCounted, getCounts } from "../../src/Compiler/bench/counters.ts";
import { FRONT, getResult, tryOutcome } from "../../src/Front/host.ts";

// types

type Exports = {
  readonly memory: WebAssembly.Memory;
  readonly alloc: (size: number) => number;
  readonly run: (at: number, size: number) => number;
};

// functions

const getRun = (wasm: Uint8Array, input: Uint8Array): { readonly total: number; readonly output: string } => {
  const counted = getCounted(new Uint8Array(wasm));
  const instance = new WebAssembly.Instance(new WebAssembly.Module(counted.wasm), {});
  const { memory, alloc, run } = instance.exports as Exports;
  const at = alloc(input.length) >>> 0;
  new Uint8Array(memory.buffer).set(input, at);
  const status = run(at, input.length);
  if (status !== 0) throw Error(`status ${status}`);
  const [from = 0, size = 0] = new Uint32Array(memory.buffer, 0, 2);
  const output = Buffer.from(new Uint8Array(memory.buffer, from, size)).toString("hex");
  const counts = getCounts(instance, counted);
  return { total: counted.runs.reduce((sum, { all }, k) => sum + all * (counts[k] ?? 0), 0), output };
};

// side effects

const [hex = "", ...files] = process.argv.slice(2);
const input = new Uint8Array(Buffer.from(hex, "hex"));
const front = new WebAssembly.Module(readFileSync(FRONT));
const compiler = process.env.COMPILER === undefined ? undefined : new WebAssembly.Module(readFileSync(process.env.COMPILER));
files.forEach((file) => {
  const outcome = file.endsWith(".book") && compiler !== undefined ? getResult(compiler, readFileSync(file)) : tryOutcome(front, "M", file);
  if ("refused" in outcome) throw Error(`${file}: refused ${outcome.refused.slice(0, 300)}`);
  const { total, output } = getRun(outcome.bytes, input);
  console.log(`${file}\t${total.toLocaleString()} instructions\toutput ${output}`);
});
