// counts the instructions and the allocated words of each turn of a session: bun coord-turns.ts MODULE TURNS [INPUT BYTES]
import { readFileSync } from "node:fs";
const { getCounted, getCounts } = await import(`${process.cwd()}/src/Compiler/bench/counters.ts`);
const [file, turns, size = "3"] = process.argv.slice(2) as [string, string, string?];
const counted = getCounted(new Uint8Array(readFileSync(file)));
const x = new WebAssembly.Instance(new WebAssembly.Module(counted.wasm), {}); const e = x.exports as any;
const total = () => { let all = 0, words = 0; getCounts(x, counted).forEach((n: number, k: number) => { const r = counted.runs[k]; all += n * r.all; for (const c of Object.values(r.cells) as number[]) words += n * c; }); return [all, words]; };
const input = new Uint8Array(Number(size)).fill(7);
let [a0, w0] = total(); const costs = new Map<string, number[]>(); const show = new Set([1, 2, 3, 10, 100, 1000, 10000, 100000, 1000000]);
for (let k = 1; k <= Number(turns); k += 1) {
  const at = e.alloc(input.length) >>> 0; new Uint8Array(e.memory.buffer).set(input, at);
  const status = e.run(at, input.length);
  if (status !== 3) { console.log("turn", k, "status", status); break; }
  if (show.has(k) || k === Number(turns)) { const [a, w] = total(); const before = [a0, w0]; console.log("turn", k, "all so far", a, "words", w, "memory pages", e.memory.buffer.byteLength / 65536, "since the last line, per turn", ((a - before[0]) / (k - ((globalThis as any).last ?? 0))).toFixed(1)); [a0, w0] = [a, w]; (globalThis as any).last = k; }
}
