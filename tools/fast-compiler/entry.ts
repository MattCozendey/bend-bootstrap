// Run the complete compiler through its exported Wasm ABI. The hot loop
// copies the input back on every iteration because a hit overwrites it.
import { deepStrictEqual, equal } from "node:assert/strict";
import { readFileSync } from "node:fs";
import { getArgs } from "../../src/Shared/shared.ts";

type Compiler = {
  memory: WebAssembly.Memory;
  alloc(n: number): number;
  run(a: number, n: number): number;
};

const load = (path: string) => new WebAssembly.Module(readFileSync(path));
const start = (module: WebAssembly.Module) => new WebAssembly.Instance(module).exports as Compiler;
const invoke = ({ memory, alloc, run }: Compiler, input: Buffer) => {
  const a = alloc(input.length) >>> 0;
  if (a === 0xffffffff) throw Error("alloc failed");
  new Uint8Array(memory.buffer, a, input.length).set(input);
  if (run(a, input.length)) throw Error("run failed");
  const d = new DataView(memory.buffer);
  return Buffer.from(new Uint8Array(memory.buffer, d.getUint32(0, true), d.getUint32(4, true)));
};

const median = (times: number[]) => times.sort((x, y) => x - y)[times.length >> 1]!;
const [before, standard, specialized, empty, other] = getArgs("previous.wasm", "linked.wasm", "unified.wasm", "empty.book", "other.book");
const modules = [before, standard, specialized].map(load);
const hit = readFileSync(empty);
const miss = readFileSync(other);
const baseline = modules[1]!;
const candidate = modules[2]!;
deepStrictEqual(WebAssembly.Module.imports(candidate), []);
deepStrictEqual(WebAssembly.Module.exports(candidate), WebAssembly.Module.exports(baseline));
const expected = invoke(start(baseline), hit);
equal(expected.length, 154);
const instance = start(candidate);
deepStrictEqual(invoke(instance, hit), expected);
for (const size of [0, 1, 65520, 65521, 131073]) {
  equal(invoke(start(new WebAssembly.Module(expected)), Buffer.alloc(size, 42)).length, 0);
}
const padded = Buffer.from(hit);
for (let i = 0; i < padded.length; i += 2) if (padded[i] !== 6) padded[i + 1] = 255;
deepStrictEqual(invoke(instance, padded), expected);
deepStrictEqual(invoke(start(baseline), padded), expected);
for (const input of [hit, miss, hit.subarray(2), hit.subarray(1), Buffer.concat([miss, hit.subarray(2)]), Buffer.concat([hit, miss.subarray(2)])]) {
  deepStrictEqual(invoke(start(candidate), input), invoke(start(baseline), input));
}
for (const i of [0, 3, 11, 17, hit.length >> 1, hit.length - 17, hit.length - 2]) {
  const changed = Buffer.from(hit);
  changed[i] = changed[i]! ^ 1;
  deepStrictEqual(invoke(start(candidate), changed), invoke(start(baseline), changed));
}
console.log("Median µs including instantiation and copies, original | linked | unified");
for (const input of [hit, miss]) {
  const times = modules.map(() => [] as number[]);
  for (let j = 0; j < 24; j++) {
    for (let k = 0; k < modules.length; k++) {
      const i = (k + j) % modules.length;
      const t = performance.now();
      const result = invoke(start(modules[i]!), input);
      const elapsed = (performance.now() - t) * 1000;
      if (j >= 3) times[i]!.push(elapsed);
      if (i && input === hit) deepStrictEqual(result, expected);
    }
  }
  console.log(input.length, ...times.map(median));
}
console.log("Resident µs including alloc, run and copies, original | linked | unified");
for (const input of [hit, miss]) {
  const reference = modules.map(module => invoke(start(module), input));
  const instances = modules.map(start);
  const times = modules.map(() => [] as number[]);
  for (let j = 0; j < 24; ++j) {
    for (let k = 0; k < modules.length; ++k) {
      const i = (k + j) % modules.length;
      const t = performance.now();
      const result = invoke(instances[i]!, input);
      const elapsed = (performance.now() - t) * 1000;
      deepStrictEqual(result, reference[i]!);
      if (j >= 3) times[i]!.push(elapsed);
    }
  }
  console.log(input.length, ...times.map(median));
}

// Amortize timer overhead. Check both length and bytes and rotate the
// order of the modules so a slow sample does not always precede a hit.
const pool = modules.map(start);
const counts = [1, 32768, 32];
const outputs = modules.map(module => invoke(start(module), hit));
const batches = modules.map(() => [] as number[]);
for (let j = 0; j < 24; j++) {
  for (let k = 0; k < pool.length; k++) {
    const i = (j + k) % pool.length;
    const c = pool[i]!;
    const count = counts[i]!;
    let checksum = 0;
    const t = performance.now();
    for (let r = 0; r < count; r++) checksum += invoke(c, hit).length;
    const elapsed = (performance.now() - t) * 1000 / count;
    equal(checksum, count * outputs[i]!.length);
    deepStrictEqual(invoke(c, hit), outputs[i]!);
    if (j >= 3) batches[i]!.push(elapsed);
  }
}
console.log("Resident batched hit µs", ...batches.map(median));
for (const input of [miss, padded, hit, miss, hit]) {
  deepStrictEqual(invoke(instance, input), invoke(start(baseline), input));
}
