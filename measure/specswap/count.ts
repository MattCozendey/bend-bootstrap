// count.ts: the exact instructions (src/Compiler/bench/counters.ts) that each one-shot module runs on inputs of the
// given sizes, random (a fixed seed), sorted and reversed, with a hash of each output so that two modules can be
// compared.
//
//   bun measure/specswap/count.ts SIZE,SIZE... MODULE.wasm...

// imports

import { readFileSync } from "node:fs";
import { getCounted, getCounts } from "../../src/Compiler/bench/counters.ts";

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
  const output = Bun.hash(new Uint8Array(memory.buffer, from, size)).toString(16);
  const counts = getCounts(instance, counted);
  return { total: counted.runs.reduce((sum, { all }, k) => sum + all * (counts[k] ?? 0), 0), output };
};

// the bytes of a linear congruential generator from a fixed seed
const getRandom = (n: number): Uint8Array =>
  Uint8Array.from({ length: n }, (_, i) => Number((BigInt(i + 1) * 6364136223846793005n + 1442695040888963407n) >> 56n & 255n));

// side effects

const [sizes = "", ...files] = process.argv.slice(2);
sizes.split(",").map(Number).forEach((n) => {
  const random = getRandom(n);
  const inputs = { random, sorted: random.toSorted(), reversed: random.toSorted().reverse() };
  Object.entries(inputs).forEach(([kind, input]) => {
    const runs = files.map((file) => ({ file, ...getRun(readFileSync(file), input) }));
    console.log(`${String(n).padStart(6)} ${kind.padEnd(8)} ${runs.map(({ file, total, output }) => `${file.replace(/^.*\//, "")} ${total.toLocaleString()} (${output})`).join("  ")}`);
  });
});
