// the runs of lanes-ready on one GPU: runs.ts DEVICE
import { mkdirSync, readFileSync, writeFileSync } from "node:fs"; import { join } from "node:path";
import { asker, jumper, program, value, worker } from "./progs.ts"; import { assemble } from "./asm.ts";
const HOST = process.env.SPVHOST!; const device = process.argv[2]!;
const work = join(import.meta.dir, `work-${device}`); mkdirSync(work, { recursive: true });
const run = (p: Uint8Array, name: string, input?: string, stats = true) => { const f = join(work, name); writeFileSync(f, p); const more = input === undefined ? [] : [join(work, "in")]; if (input !== undefined) writeFileSync(more[0]!, input);
  const t = performance.now(); const r = Bun.spawnSync([HOST, "--device", device, ...(stats ? ["--stats"] : []), f, ...more]); const ms = performance.now() - t;
  const o = r.stdout; const s = r.stderr.toString().trim().split("\n").at(-1)!; let j: any = {}; try { j = JSON.parse(s); } catch { j = { err: s }; }
  return { code: r.exitCode, text: o.length < 9 ? o.toString() : "", out: o.length % 4 ? [] : [...new Uint32Array(o.buffer.slice(o.byteOffset, o.byteOffset + o.length))], wall: Math.round(ms), compile: j.compileMs, run: j.ms, n: j.dispatches?.length, err: j.err }; };
let n = 0, bad = 0; const check = (what: string, ok: boolean, r: unknown) => { n++; if (!ok) bad++; console.log(ok ? "ok  " : "FAIL", what, JSON.stringify(r)); };
let seed = Math.floor(Date.now() / 1000) % 1e8 * 20; const next = () => ++seed;
// 1. the program of the model run: the model gives [77, value, k] for k = 0..6 by the choice of answers
{ const r = run(program(asker(5000), worker(20, 1234567)), "model"); check("same program as on the model", r.code === 0 && r.out[0] === 77 && r.out[1] === 3659234696, r); }
{ const r = run(program(asker(5000), worker(20, 1234567)), "model"); check("  again, cached: ready at the first question", r.code === 0 && r.out.join() === "77,3659234696,0", r); }
// 2. cold and cached
for (const rounds of [20, 2000, 8000]) { const s = next(); const p = program(asker(5000), worker(rounds, s));
  const a = run(p, "asks"); check(`asks, cold, ${rounds}`, a.code === 0 && a.out[0] === 77 && a.out[1] === value(rounds, s) && a.out[2]! > 0, a);
  for (const k of [1, 2]) { const b = run(p, "asks"); check(`asks, cached, ${rounds}, ${k}`, b.code === 0 && b.out.join() === [77, value(rounds, s), 0].join(), b); }
  const t = next(); const q = program(jumper(), worker(rounds, t)); const c = run(q, "jumps"); check(`no question, cold, ${rounds}`, c.code === 0 && c.out.join() === [77, value(rounds, t), 0].join(), c); }
// 3. never asks: a big cold module 1 costs nothing
const echo = assemble(readFileSync(join(import.meta.dir, "../echo.spvasm"), "utf8"));
{ const one = run(program(echo), "one", "hello"); const two = run(program(echo, worker(8000, next())), "two", "hello"); check("never asks", two.code === 0 && two.text === "hello" && one.text === "hello" && two.wall < one.wall + 1000, { one, two }); }
// 4. refused module 1
const bads: Record<string, Uint32Array> = { "no entry main": worker(20, next(), "mair") };
for (const [what, m] of Object.entries(bads)) { const r = run(program(asker(20), m), "refused"); const j = run(program(jumper(), m), "refusedj");
  if (device === "NVIDIA") { check(`${what}: ready stays 0`, r.code === 0 && r.out.join() === "55,0,20", r); check(`${what}: a dispatch ends with 7`, j.code === 7, j); } else console.log("note", what, JSON.stringify(r), JSON.stringify(j)); }
// 5. the run ends while the module is still being built
{ const walls: number[] = []; let good = 0; for (let k = 0; k < 12; k++) { const r = run(program(asker(1), worker(8000, next())), "ends", undefined, k % 2 === 0); if (r.code === 0 && r.out.join() === "55,0,1") good++; else console.log(JSON.stringify(r)); walls.push(r.wall); }
  const after = run(program(asker(5000), worker(20, next())), "after"); check("12 ends during a build, then a good run", good === 12 && after.code === 0 && after.out[0] === 77, { walls, after }); }
console.log(`${device}: ${n} checks, ${bad} failures`); process.exit(bad ? 1 : 0);
