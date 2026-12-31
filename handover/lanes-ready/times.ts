// times.ts DEVICE [quick]: condition 2. OLD is the host of 5-pairhost, which builds all modules before the run
import { mkdirSync, readFileSync, writeFileSync } from "node:fs"; import { join } from "node:path"; import { labor, laborer, program, worker } from "./progs.ts";
const { SPVHOST: NEW, OLDHOST: OLD } = process.env as Record<string, string>; const device = process.argv[2]!; const quick = process.argv[3] === "quick";
const work = join(import.meta.dir, `work-${device}`); mkdirSync(work, { recursive: true }); let seed = Math.floor(Date.now() / 1000) % 1e8 * 20; const next = () => ++seed;
const N = quick ? 20 : 1200, TURNS = device === "Intel" ? 60_000 : 60_000, TIMES = quick ? 1 : 7; const want = labor(N, TURNS);
const run = (host: string, p: Uint8Array, name: string) => { const f = join(work, name); writeFileSync(f, p); const t = performance.now(); const r = Bun.spawnSync([host, "--device", device, "--turns", "2000", "--groups", "1", "--stats", f]); const wall = performance.now() - t;
  const j = JSON.parse(r.stderr.toString().trim().split("\n").at(-1)!); if (r.exitCode || r.stdout.readUInt32LE(0) !== want) throw Error(`${name}: ${r.exitCode} ${r.stderr}`); return { ms: j.ms, wall, gpu: j.gpuMs, compile: j.compileMs, n: j.dispatches.length }; };
const never = laborer(N, TURNS, false), asks = laborer(N, TURNS, true); const small = worker(20, 5), warm = worker(8000, 77777);
const kinds: Record<string, () => ReturnType<typeof run>> = {
  "old, one module": () => run(OLD, program(never), "t"), "new, one module": () => run(NEW, program(never), "t"),
  "new, never asks, cold module 1": () => run(NEW, program(never, worker(8000, next())), "t"),
  "new, asks, module 1 cached": () => run(NEW, program(asks, warm), "t"), "new, asks, cold module 1": () => run(NEW, program(asks, worker(8000, next())), "t") };
const all = Object.fromEntries(Object.keys(kinds).map((k) => [k, [] as ReturnType<typeof run>[]]));
run(NEW, program(asks, warm), "t"); for (const f of Object.values(kinds)) f();
// the order turns by one each time, so that no kind has the best place
const names = Object.keys(kinds); for (let i = 0; i < TIMES; i++) for (let k = 0; k < names.length; k++) { const name = names[(k + i) % names.length]!; all[name]!.push(kinds[name]!()); }
const mid = (xs: number[]) => [...xs].sort((a, b) => a - b)[xs.length >> 1]!; const base = mid(all[names[0]!]!.map((r) => r.ms));
for (const [name, rs] of Object.entries(all)) { const ms = rs.map((r) => r.ms); console.log(device, name.padEnd(32), `middle ${mid(ms).toFixed(1)} ms, ${(100 * mid(ms) / base).toFixed(2)}%, least ${Math.min(...ms).toFixed(1)}, most ${Math.max(...ms).toFixed(1)} | gpu ${mid(rs.map((r) => r.gpu)).toFixed(0)}, before the run ${mid(rs.map((r) => r.compile)).toFixed(1)}, wall ${mid(rs.map((r) => r.wall)).toFixed(0)}, dispatches ${rs[0]!.n}`); }
