// time.ts INPUT RUNS MODULE...: the median and the least time in ms of run() of each module on INPUT, in turn
import { readFileSync } from "node:fs";
const [input = "", runs = "7", ...modules] = process.argv.slice(2);
const data = readFileSync(input);
const times = new Map<string, number[]>(modules.map((m) => [m, []]));
for (let r = 0; r < Number(runs); r++) {
  for (const m of modules) {
    const { instance } = await WebAssembly.instantiate(readFileSync(m), {});
    const { memory, alloc, run } = instance.exports as any;
    const at = alloc(data.length) >>> 0;
    new Uint8Array(memory.buffer).set(data, at);
    const t = performance.now();
    const s = run(at, data.length);
    times.get(m)!.push(performance.now() - t);
    if (s !== 0) throw new Error(`${m}: status ${s}`);
  }
}
for (const [m, ts] of times) {
  const s = [...ts].sort((a, b) => a - b);
  console.log(m.split("/").pop(), "median", s[s.length >> 1]!.toFixed(0), "min", s[0]!.toFixed(0), "all", s.map((x) => x.toFixed(0)).join(" "));
}
