// a one-off look: how the work of the helper of many.bend grows with the number of calls, by its parts
import { readFileSync } from "node:fs";
import { getFieldBytes } from "./win/src/Targets/Pair/Model/fields.ts";
import { getWasmMachine } from "./win/src/Targets/Wasm/Model/host.ts";
const D = `${import.meta.dirname}/win/.cache/pair-Intel`;
const wasm = new Uint8Array(readFileSync(`${D}/many.wasm`));
const row = (n: number) => { const parts: Uint8Array[] = [getFieldBytes([1])]; for (let t = 1; t <= n; t++) parts.push(getFieldBytes([3, t, t, 1, t, 0, 8]), new Uint8Array(Uint32Array.of(Math.imul(t, 2654435761) >>> 0, 8).buffer)); parts.push(getFieldBytes([0])); return Buffer.concat(parts); };
for (const n of [250, 500, 1000, 2000, 4000]) {
  const input = new Uint8Array(row(n)); const m = getWasmMachine(wasm); m.isDone(0); Bun.sleepSync(200);
  const t = performance.now(); m.step([input]); const e = m.collect(); const ms = performance.now() - t; const second = performance.now(); m.stop();
  console.log(`WASM ${n} calls, ${input.length} bytes in, ${e.kind} ${"bytes" in e ? e.bytes.length : 0} bytes, ${ms.toFixed(1)} ms`);
  await Bun.write(`${D}/row.${n}`, input);
}
process.exit(0);
