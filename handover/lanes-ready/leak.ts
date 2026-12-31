// leak.ts DEVICE KIND: handles after each 10 machines of one kind, in one process. echo: no module 1. done: module 1 is ready before the stop. stop: it is not
import { dlopen, FFIType, ptr } from "bun:ffi"; import { readFileSync } from "node:fs"; import { join } from "node:path";
import { getSpirvMachine } from "REPOS/bb-merge/lanes-ready/src/Targets/Spirv/Model/host.ts";
import { asker, jumper, laborer, program, value, worker } from "./progs.ts"; import { assemble } from "./asm.ts";
const [device, mode] = process.argv.slice(2) as [string, string?]; const o = { device, maxPages: 0, lose: -1 };
let seed = Math.floor(Date.now() / 1000) % 1e8 * 20 ; const next = () => ++seed;
const echo = program(assemble(readFileSync(join(import.meta.dir, "../echo.spvasm"), "utf8")));
const cold = (n: number) => program(asker(5000), worker(n, next()));
const k = dlopen("kernel32.dll", { GetCurrentProcess: { args: [], returns: FFIType.ptr }, GetProcessHandleCount: { args: [FFIType.i64, FFIType.ptr], returns: FFIType.i32 }, K32GetProcessMemoryInfo: { args: [FFIType.i64, FFIType.ptr, FFIType.u32], returns: FFIType.i32 }, }).symbols;
const seen = () => { const h = new Uint32Array(1), b = new Uint8Array(80); new DataView(b.buffer).setUint32(0, 80, true); k.GetProcessHandleCount(-1n, ptr(h)); k.K32GetProcessMemoryInfo(-1n, ptr(b), 80);
  const gpu = Bun.spawnSync(["pwsh", "-NoProfile", "-Command", `$x=0; [Diagnostics.PerformanceCounterCategory]::new('GPU Process Memory').GetInstanceNames() | ? { $_ -like 'pid_${process.pid}_*' } | % { $x+=[Diagnostics.PerformanceCounter]::new('GPU Process Memory','Total Committed',$_).NextValue() }; $x`]).stdout.toString().trim();
  return { handles: h[0], privateMiB: Math.round(Number(new DataView(b.buffer).getBigUint64(72, true)) / 2 ** 20), gpuMiB: Math.round(Number(gpu || 0) / 2 ** 20) }; };
const base = seen(); { const m = getSpirvMachine(echo, o); m.isOpen(); m.step([Buffer.from("x")]); m.collect(); console.log(device, mode, "one machine open", JSON.stringify(seen())); m.stop(); }
const marks: number[] = [], ms: number[] = [], stops: number[] = [];
// echo: ends before the stop. busy: stopped while module 0 runs. done: module 1 was built, and used, before the stop. warm: the same from the cache. stop: stopped while module 1 is being built
const warm = program(jumper(), worker(20, 4242));
const kinds: Record<string, () => Uint8Array> = { echo: () => echo, busy: () => program(laborer(3000, 60000, false)), done: () => program(jumper(), worker(20, next())), warm: () => warm, stop: () => cold(1000) };
for (let r = 0; r < 5; r++) { for (let i = 0; i < 12; i++) { const m = getSpirvMachine(kinds[mode!]!(), o); m.isOpen(); m.step([Buffer.from("x")]); if (mode === "stop" || mode === "busy") m.isDone(60); else { const e = m.collect(); if (e.kind !== "halt") throw Error(e.kind); } const t = performance.now(); m.stop(); stops.push(performance.now() - t); }
  Bun.sleepSync(mode === "stop" ? 3000 : 500); const x = seen(); marks.push(x.handles!); ms.push(x.privateMiB); }
stops.sort((a, b) => a - b);
console.log(device, mode!.padEnd(4), process.env.WHICH!.padEnd(3), "handles", base.handles, marks.join(" "), "| MiB", ms.join(" "), "| handles per machine", ((marks[4]! - marks[1]!) / 36).toFixed(2), "| stop ms middle", stops[30]!.toFixed(1), "most", stops.slice(-3).map((x) => x.toFixed(0)).join(" ")); process.exit(0);
