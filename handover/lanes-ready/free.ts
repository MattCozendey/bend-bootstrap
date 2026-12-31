// free.ts DEVICE [exit]: stops machines while their module 1 is still being built, and starts a new one at once, in one process
import { dlopen, FFIType, ptr } from "bun:ffi"; import { readFileSync } from "node:fs"; import { join } from "node:path";
import { getSpirvMachine } from "REPOS/bb-merge/lanes-ready/src/Targets/Spirv/Model/host.ts";
import { asker, jumper, program, value, worker } from "./progs.ts"; import { assemble } from "./asm.ts";
const [device, mode] = process.argv.slice(2) as [string, string?]; const o = { device, maxPages: 0, lose: -1 };
let seed = Math.floor(Date.now() / 1000) % 1e8 * 20 + (mode ? 20 + Number(mode) : 0); const next = () => ++seed;
const echo = program(assemble(readFileSync(join(import.meta.dir, "../echo.spvasm"), "utf8")));
const cold = (n: number) => program(asker(5000), worker(n, next()));
if (mode) { const m = getSpirvMachine(cold(8000), o); m.isOpen(); m.step([]); Bun.sleepSync(60); if (Number(mode) % 2) m.stop(); console.log("leaves", m && "while it builds"); process.exit(0); }
const k = dlopen("kernel32.dll", { GetCurrentProcess: { args: [], returns: FFIType.ptr }, GetProcessHandleCount: { args: [FFIType.i64, FFIType.ptr], returns: FFIType.i32 }, K32GetProcessMemoryInfo: { args: [FFIType.i64, FFIType.ptr, FFIType.u32], returns: FFIType.i32 }, }).symbols;
const seen = () => { const h = new Uint32Array(1), b = new Uint8Array(80); new DataView(b.buffer).setUint32(0, 80, true); k.GetProcessHandleCount(-1n, ptr(h)); k.K32GetProcessMemoryInfo(-1n, ptr(b), 80);
  const gpu = Bun.spawnSync(["pwsh", "-NoProfile", "-Command", `$x=0; [Diagnostics.PerformanceCounterCategory]::new('GPU Process Memory').GetInstanceNames() | ? { $_ -like 'pid_${process.pid}_*' } | % { $x+=[Diagnostics.PerformanceCounter]::new('GPU Process Memory','Total Committed',$_).NextValue() }; $x`]).stdout.toString().trim();
  return { handles: h[0], privateMiB: Math.round(Number(new DataView(b.buffer).getBigUint64(72, true)) / 2 ** 20), gpuMiB: Math.round(Number(gpu || 0) / 2 ** 20) }; };
let n = 0, bad = 0; const check = (what: string, ok: boolean, more: unknown) => { n++; if (!ok) bad++; console.log(ok ? "ok  " : "FAIL", what, JSON.stringify(more)); };
const said = (bytes: Uint8Array) => [...new Uint32Array(bytes.slice().buffer)];
const marks: ReturnType<typeof seen>[] = []; const stops: number[] = []; let right = 0;
const ROUNDS = 7, EACH = 12;
for (let r = 0; r < ROUNDS; r++) {
  for (let i = 0; i < EACH; i++) {
    const m = getSpirvMachine(r % 2 ? program(jumper(), worker(2000, next())) : cold(2000), o); m.isOpen(); m.step([]); m.isDone(25); if (m.isDone(0)) console.log("note: it had ended already");
    const t = performance.now(); m.stop(); stops.push(performance.now() - t);
    const e = getSpirvMachine(echo, o); e.step([Buffer.from(`hello ${r} ${i}`)]); const end = e.collect(); if (end.kind === "halt" && Buffer.from(end.bytes).toString() === `hello ${r} ${i}`) right++; e.stop();
  }
  Bun.sleepSync(6000); marks.push(seen()); console.log(`after ${(r + 1) * EACH} stops`, JSON.stringify(marks.at(-1)));
}
check("a new machine at once", right === ROUNDS * EACH, `${right} of ${ROUNDS * EACH}`);
check("a stop does not wait for the build", Math.max(...stops) < 200, { most: +Math.max(...stops).toFixed(1), middle: +stops.sort((a, b) => a - b)[stops.length >> 1]!.toFixed(1) });
const [a, b] = [marks[2]!, marks.at(-1)!]; check("handles and memory do not grow from stop 36 to stop 84", b.handles! <= a.handles! + 12 && b.privateMiB <= a.privateMiB * 1.1 + 10 && b.gpuMiB <= a.gpuMiB * 1.1 + 10, { a, b });
const s = next(); const m = getSpirvMachine(program(asker(5000), worker(2000, s)), o); m.step([]); const end = m.collect(); check("a build to its end", end.kind === "halt" && said((end as any).bytes)[1] === value(2000, s), end.kind); m.stop();
console.log(`${device}: ${n} checks, ${bad} failures`); process.exit(bad ? 1 : 0);
