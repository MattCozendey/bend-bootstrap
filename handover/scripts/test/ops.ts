// judge.ts MODULE MODE FROM COUNT : 0 a pair with main, 1 a pair of helpers. One seed after the other, until the time is over
import { readFileSync } from "node:fs";
import { getSession, getStop } from "../src/Session/host.ts";
const [, , file, mode, from, count] = process.argv;
const module = new WebAssembly.Module(readFileSync(file!));
const names = ["bad", "bad_a", "bad_b", "steps", "na", "nb", "calls", "shapes", "val_a", "loc_a", "sub_a", "can_a", "val_b", "loc_b", "sub_b", "can_b"];
const sums = names.map(() => 0), kinds = new Map<string, number>(), firsts = new Map<string, string>();
const clauses: string[] = JSON.parse(readFileSync(".cache/names.json", "utf8"));
const start = performance.now();
let runs = 0;
for (let s = Number(from); s < Number(from) + Number(count) && performance.now() - start < 50000; s++) {
  runs++;
  let row: number[], kind: string;
  try {
    const { bytes } = getStop(getSession(module), new Uint8Array([Number(mode), s & 255, (s >> 8) & 255, (s >> 16) & 255]));
    row = names.map((_, i) => bytes[2 * i]! + 256 * bytes[2 * i + 1]!);
    kind = `out ${row[0]! > 1100 ? `op ${Math.floor((row[0]! - 100) / 1000)} ${clauses[(row[0]! - 101) % 1000] ?? row[0]}` : row[0]} a ${row[1]} b ${row[2]}`;
  } catch (error) { row = names.map(() => 0); kind = String(error).slice(0, 80); }
  row.forEach((n, i) => (sums[i]! += n));
  kinds.set(kind, (kinds.get(kind) ?? 0) + 1);
  if (!firsts.has(kind)) firsts.set(kind, `${s}: ${names.map((n, i) => `${n} ${row[i]}`).join(", ")}`);
}
console.log(`mode ${mode}: ${runs} runs, ${((performance.now() - start) / 1000).toFixed(1)} s`);
for (const [k, n] of kinds) console.log(`  ${n} x ${k}   first ${firsts.get(k)}`);
console.log(`  sums ${names.map((n, i) => `${n} ${sums[i]}`).join(", ")}`);
