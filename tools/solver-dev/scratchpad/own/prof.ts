// sums a .cpuprofile by function name: self time share
import { readFileSync } from "node:fs";
const [path = "", top = "25"] = process.argv.slice(2);
const p = JSON.parse(readFileSync(path, "utf8"));
const self = new Map<number, number>();
const dts: number[] = p.timeDeltas;
p.samples.forEach((id: number, i: number) => self.set(id, (self.get(id) ?? 0) + (dts[i] ?? 0)));
const by = new Map<string, number>();
let total = 0;
for (const n of p.nodes) {
  const t = self.get(n.id) ?? 0;
  total += t;
  const name = n.callFrame.functionName || "(anon)";
  by.set(name, (by.get(name) ?? 0) + t);
}
const rows = [...by].sort((a, b) => b[1] - a[1]);
console.log("total ms", (total / 1000).toFixed(0));
const gc = rows.filter(([n]) => /rt\((9|10|11|12|15|17|13|14|16|8)\)|collect/.test(n));
console.log("collector:", gc.map(([n, t]) => `${n} ${(100 * t / total).toFixed(1)}%`).join(", "), "sum", (100 * gc.reduce((a, [, t]) => a + t, 0) / total).toFixed(1) + "%");
for (const [n, t] of rows.slice(0, Number(top))) console.log((100 * t / total).toFixed(1).padStart(5) + "%", n.slice(0, 90));
