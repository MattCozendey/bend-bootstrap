// the wasm instructions that each compiler runs for a book
import { readFileSync } from "node:fs";
import { getWorker } from "../../src/Compiler/bench/causes.ts";
const D = `${import.meta.dir}/`;
const [one, many] = ["spirv", "group"].map((c) => getWorker(new Uint8Array(readFileSync(`${D}${c}-compile.wasm`)), ({ name }) => name));
for (const p of process.argv.slice(2)) {
  const book = new Uint8Array(readFileSync(`${D}${p}.book`));
  const [a, b] = [one, many].map((w) => w!(book));
  console.log(`${p}: book ${book.length} bytes | today ${a!.work.all} steps, ${a!.output.length} bytes | lanes ${b!.work.all} steps, ${b!.output.length} bytes | ${(100 * (b!.work.all / a!.work.all - 1)).toFixed(1)}% more steps`);
}
if (process.env.WHY) {
  const book = new Uint8Array(readFileSync(`${D}count.book`));
  const [a, b] = [one, many].map((w) => new Map(w!(book).work.causes));
  const ks = [...new Set([...a!.keys(), ...b!.keys()])].map((k) => [k, a!.get(k) ?? 0, b!.get(k) ?? 0] as const);
  ks.toSorted((x, y) => y[2] - y[1] - (x[2] - x[1])).slice(0, 25).forEach(([k, x, y]) => console.log(`${((y - x) / 1e6).toFixed(1)} M more: ${k} (${(x / 1e6).toFixed(1)} -> ${(y / 1e6).toFixed(1)})`));
  console.log("today's largest"); ks.toSorted((x, y) => y[1] - x[1]).slice(0, 12).forEach(([k, x]) => console.log(`${(x / 1e6).toFixed(1)} M ${k}`));
}
