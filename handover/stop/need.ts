// need.ts KIND SECONDS SEED: each limit from 256 pages on, one by one to 340 and again. 256 pages are the 16 MiB of Session.need alone, so each of these limits is less than what Spirv.need asks for or about
// as much, and a driver that grants all below it must see the value, on all lanes. LEAST: the runs where one lane of today's module does not get by with the limit either: these say nothing.
// PAGES=FROM-TO for other limits. From .cache/lanes; HOSTBIN, CHECK as in long.ts
import { mkdtempSync, writeFileSync } from "node:fs"; import { basename, join } from "node:path"; import { LARGE, SMALL } from "./cases.ts";
const [kind, secs, seed] = process.argv.slice(2), D = import.meta.dir, T = mkdtempSync(join(D, "need-")), end = Date.now() + 1000 * Number(secs), all: any = { ...SMALL, ...LARGE }; let x = Number(seed);
const rnd = (n: number) => { x ^= x << 13; x >>>= 0; x ^= x >>> 17; x ^= x << 5; x >>>= 0; return x % n; }, u = (v: number[]) => new Uint8Array(new Uint32Array(v).buffer);
const grow = (v: number[]) => ({ file: "grow.bend", input: u(v), want: null as any });
for (const [n, v] of Object.entries({ grow_a: [6, 20000, 4, 100, 2], grow_b: [12, 20000, 3, 60, 0], grow_c: [3, 60000, 4, 200, 1], grow_d: [20, 8000, 2, 30, 1] })) all[n] = grow(v);
const names = ["keep13", "keep11", "work8", "bitonic12", "arrays_kept", "arrays_held", "turns", "grow_a", "grow_b", "grow_c", "grow_d"].filter((n) => all[n]);
const run = (k: string, n: string, a: string[], h: string) => { const c = all[n], i = join(T, n); writeFileSync(i, c.input); const p = Bun.spawnSync([join(D, h), "--stats", ...a, join(D, `${basename(c.file, ".bend")}.${k}.spirv`), i], { stdout: "pipe", stderr: "pipe", timeout: 100000 }); return { code: p.exitCode, out: Buffer.from(p.stdout), e: p.stderr.toString() }; };
for (const n of names) if (!all[n].want) all[n].want = run("one", n, ["--groups", "1", "--turns", "50000"], "spvhost").out;
const ok = (n: string, r: ReturnType<typeof run>) => r.code === 0 && Buffer.from(all[n].want).equals(r.out);
const [from, to] = (process.env.PAGES ?? "256-340").split("-").map(Number) as [number, number]; const got = { runs: 0, right: 0, least: 0, slow: 0, bad: 0, lanes: 0, past: 0 }, seen = new Set<number>();
for (let m = from + rnd(to - from + 1); Date.now() < end; m = m === to ? from : m + 1) for (const n of [names[rnd(names.length)]!, names[rnd(names.length)]!]) { const t = () => [500, 2000, 2000, 20000, 100000, 400000][rnd(6)]!, g = () => [2, 3, 8, 16, 32, 64][rnd(6)]!;
  const a = rnd(3) ? ["--turns", `${t()}`, "--groups", `${g()}`] : ["--rounds", Array.from({ length: 1 + rnd(3) }, () => `${t()}:${rnd(4) ? g() : 1}`).join(",")], r = run(kind!, n, [...a, "--max-pages", `${m}`], process.env.HOSTBIN ?? "spvhost"); got.runs++; seen.add(m); if (/"stops":\d/.test(r.e)) got.lanes++; if (/PAST/.test(r.e)) got.past++;
  if (ok(n, r)) got.right++; else if (r.code === null || /in time/.test(r.e)) got.slow++; else if (/out of memory/.test(r.e) && !ok(n, run("one", n, ["--groups", "1", "--turns", "2000", "--max-pages", `${m}`], "spvhost"))) got.least++; else { got.bad++; console.log("BAD", n, a.join(" "), "--max-pages", m, r.code, r.e.slice(0, 110)); } }
console.log(`${kind} seed ${seed}, ${from} to ${to} pages, ${seen.size} limits:`, JSON.stringify(got));
