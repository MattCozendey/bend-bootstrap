// exact instructions and allocated words of one front compiler on inputs CMD=FILE...; linear in the module
import { readFileSync } from "node:fs";
import { join, resolve } from "node:path";
const S = import.meta.dir, tree = join(S, "now");
const { getCounted, getCounts } = await import(join(tree, "src/Compiler/bench/counters.ts"));
const { getSources } = await import(join(tree, "src/Front/sources.ts"));
const [which, ...args] = process.argv.slice(2) as [string, ...string[]];
const t0 = performance.now();
const counted = getCounted(new Uint8Array(readFileSync(join(S, which, "bin/front.wasm"))));
const module = new WebAssembly.Module(counted.wasm);
console.log(which, "counters placed", Math.round(performance.now() - t0), "ms");
for (const arg of args) {
  const [cmd, file] = arg.split("=") as [string, string];
  const input = getSources(cmd, resolve(tree, file));
  const instance = new WebAssembly.Instance(module, {}); const { memory, alloc, run } = instance.exports as any;
  const at = alloc(input.length) >>> 0; new Uint8Array(memory.buffer).set(input, at);
  const status = run(at, input.length);
  const counts = getCounts(instance, counted); let all = 0, words = 0;
  counts.forEach((n: number, k: number) => { const r = counted.runs[k]; all += n * r.all; for (const c of Object.values(r.cells) as number[]) words += n * c; });
  console.log(which, arg, "status", status, "instructions", all.toLocaleString("en-US"), "words", words.toLocaleString("en-US"), Math.round(performance.now() - t0), "ms");
}
