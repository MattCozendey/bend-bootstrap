// counts frames with a fork, and both faults, from the marks that the scratch compiler writes into the headers
import { readdirSync, readFileSync, existsSync } from "node:fs";
import { runModule } from "../../src/Shared/shared.ts";
const D = `${import.meta.dir}/`;
const total = { programs: 0, withForks: 0, frames: 0, a: 0, b: 0, pa: 0, pb: 0 };
for (const f of readdirSync(`${D}books`).filter((n) => n.endsWith(".book"))) {
  const out = `${D}books/${f.replace(".book", ".spirv")}`;
  try { runModule(`${D}v/forks.wasm`, `${D}books/${f}`, out); } catch (e) { console.log(`${f}: ${String(e).slice(0, 120)}`); continue; }
  const b = readFileSync(out); const w = new Uint32Array(b.buffer.slice(b.byteOffset, b.byteOffset + b.length)); const code = w.subarray(2 + w[1]!);
  const seen = new Map<number, number>();
  for (let i = 0; i + 1 < code.length; i++) { const x = code[i + 1]!; if ((x & 0x1f80) === 1920 && x > 8191 && x & 16 && (x & 0x63) === 0 && code[i]! < code.length) seen.set(code[i]!, x & 12); }
  const [a, c] = [4, 8].map((m) => [...seen.values()].filter((x) => x & m).length) as [number, number];
  total.programs++; total.withForks += +(seen.size > 0); total.frames += seen.size; total.a += a; total.b += c; total.pa += +(a > 0); total.pb += +(c > 0);
  console.log(`${f.replace(".book", "")}: ${seen.size} frames with a fork, A ${a}, B ${c}`);
}
console.log(total);
