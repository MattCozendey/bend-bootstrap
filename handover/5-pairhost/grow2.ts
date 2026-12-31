// a one-off check: memory of this process while it opens machines one after the other
import { readFileSync } from "node:fs";
import { getSpirvMachine } from "./win/src/Targets/Spirv/Model/host.ts";
const device = process.argv[2]!; const gen = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(`${import.meta.dirname}/roles/scratch/spirv.wasm`)), {}).exports as never as { memory: WebAssembly.Memory; alloc: (n: number) => number; run: (a: number, n: number) => number };
const at = gen.alloc(1) >>> 0; new Uint8Array(gen.memory.buffer)[at] = 0; if (gen.run(at, 1) !== 0) throw Error("gen"); const v = new DataView(gen.memory.buffer);
const program = new Uint8Array(gen.memory.buffer, v.getUint32(0, true), v.getUint32(4, true)).slice(); const row = new Uint8Array(new Uint32Array([...Array(100).fill([1, 7]).flat(), 0, 12, ...Array(100).fill([0, 13]).flat()]).buffer);
const state = () => `${Bun.spawnSync(["pwsh", "-NoProfile", "-Command", `$p=Get-Process -Id ${process.pid}; "$([math]::Round($p.PrivateMemorySize64/1MB)) MB, $($p.HandleCount) handles, $($p.Threads.Count) threads"`]).stdout}`.trim();
console.log(device, "start", state());
for (let k = 1; k <= 100; k++) { const m = getSpirvMachine(program, { device, maxPages: 0, lose: -1 }); m.step([row]); const e = m.collect(); m.stop(); if (e.kind !== "halt") throw Error(e.kind); if (k === 1 || k % 25 === 0) console.log(k, state()); }
process.exit(0);
