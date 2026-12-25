// The check of a book. Scratch
import { readFileSync } from "node:fs";
import { names, defs, freeze, N, MARK, T1, type Def } from "./store.ts";
import { load, clear, begin, count, isLive, check, body, index, no, No, Stop } from "./core.ts";
const SHOW = Number(process.env.SHOW ?? 25);
const t0 = performance.now(); load(readFileSync(process.argv[2]!)); const t1 = performance.now();
console.log(`${defs.length} defs, ${N} terms, parse ${(t1 - t0).toFixed(0)} ms, opaque ${defs.filter((d) => d.o).length}`);
const nice = (k: number) => names[k]!.replaceAll("_2f_", "/").replaceAll("_3a_", ":").replaceAll("__", "_");
const uses: [number, Int32Array, number][] = []; const bad: string[] = []; const time: [number, string, number][] = []; let found = 0;
const [FROM, TO] = [Number(process.env.FROM ?? 0), Number(process.env.TO ?? defs.length)];
const ONLY = process.env.ONLY;
freeze(); const ROOM = Number(process.env.ROOM ?? 0); let drops = 0, peak = 0, liveMs = 0;
const one = (d: Def) => {
  peak = Math.max(peak, N); if (N > MARK + ROOM) { clear(); drops++; }
  begin(); const s = performance.now(); let why = "";
  try { check(d.T, 0, 0, T1); check(d.v, 0, 0, d.T); const tl = performance.now(); if (!isLive(d.k, d.v)) no("live"); liveMs += performance.now() - tl; found++; } catch (e) { why = e instanceof Stop ? "FUEL" : e instanceof No ? "NO " + e.message : String(e); if (!(e instanceof Stop || e instanceof No)) why = "ERR " + why.slice(0, 100); }
  const ms = performance.now() - s; uses.push([d.k, Int32Array.from(count().used), ms]); time.push([ms, nice(d.k), count().steps]); if (why) bad.push(`${nice(d.k)} ${why} ${ms.toFixed(0)} ms`);
};
const [SI, SN] = (process.env.SHARD ?? "0/1").split("/").map(Number) as [number, number];
const todo = defs.slice(FROM, TO).filter((d, i) => i % SN === SI).filter((d) => !ONLY || nice(d.k) === ONLY);
for (const d of todo) if (!d.o) one(d);
if (todo.some((d) => d.o)) { { clear(); drops++; } for (const d of defs) body[d.k] = d.v; for (const d of todo) if (d.o) one(d); }
const t2 = performance.now();
console.log(`check ${(t2 - t1).toFixed(0)} ms: found ${found}, bad ${bad.length}; drops ${drops}, terms ${N} (most ${peak}), weak heads ${count().whnfs}, unfolds ${count().unfolds}, comparisons ${count().convs}, live ${liveMs.toFixed(0)} ms`);
for (const b of bad.slice(0, SHOW)) console.log("BAD", b);
time.sort((a, b) => b[0] - a[0]); for (const [ms, k, s] of time.slice(0, Number(process.env.SLOW ?? 6))) console.log("slow", ms.toFixed(0), "ms", s, k);

if (process.env.READS) {
  const by = [new Map<number, [number, number]>(), new Map<number, [number, number]>()]; let nb = 0, nt = 0;
  for (const [, u, ms] of uses) for (const x of u) { const w = (x & 3) - 1, k = x >> 2; w ? nt++ : nb++; const e = by[w]!.get(k) ?? [0, 0]; e[0]++; e[1] += ms; by[w]!.set(k, e); }
  console.log("uses of a body", nb, "of a type", nt);
  for (const w of [0, 1]) { const own = new Map(uses.map(([k, , ms]) => [k, ms])); const c = uses.map(([k]) => { const e = by[w]!.get(k) ?? [0, 0]; return [e[0] + 1, e[1] + own.get(k)!, k] as const; }).sort((a, b) => a[1] - b[1]); const p = (q: number) => { const x = c[Math.min(c.length - 1, Math.floor(c.length * q))]!; return `${x[0]} defs ${x[1].toFixed(1)} ms`; };
    console.log(w ? "a new type:" : "a new body:", "half", p(.5), "| 90%", p(.9), "| 99%", p(.99), "| most", p(1), nice(c[c.length - 1]![2]), "| mean ms", (c.reduce((s, x) => s + x[1], 0) / c.length).toFixed(1)); }
}
