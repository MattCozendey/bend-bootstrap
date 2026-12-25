// rank.ts BOOK: for each equation proof, the place of each law that its body really uses, in some orders of all earlier laws
import { setup, eqProofs, nice } from "./synth.ts"; import { defs, R, T } from "./store.ts"; import { index } from "./core.ts";
setup(process.argv[2]!); const f = (x: number, i: number) => R[(x << 3) + i]!, tg = (x: number) => f(x, 0) & 255;
const kids = (t: number): number[] => { const k = tg(t); return [T.ANN, T.MIN, T.APP, T.TUP, T.ALL, T.SIG, T.LET].includes(k) ? [f(t, 1), f(t, 2)] : [T.LAM, T.TYP, T.PRJ].includes(k) ? [f(t, 1)] : k === T.MAT ? [f(t, 2), f(t, 3)] : k === T.EQL || k === T.RWT ? [f(t, 1), f(t, 2), f(t, 3)] : k === T.SUC ? [f(t, 2)] : []; };
const bag = (t: number): Map<number, number> => { const m = new Map<number, number>(), seen = new Set<number>(); const go = (t: number) => { if (seen.has(t)) return; seen.add(t); if (tg(t) === T.REF || tg(t) === T.LAB) m.set(f(t, 1), (m.get(f(t, 1)) ?? 0) + 1); kids(t).forEach(go); }; go(t); return m; };
const isLaw = (d: { T: number }) => { let z = d.T; while (tg(z) === T.ALL) z = f(z, 2); return tg(z) === T.EQL; };
const laws = defs.filter(isLaw), stmt = new Map(laws.map((d) => [d.k, bag(d.T)])), size = new Map(laws.map((d) => [d.k, [...stmt.get(d.k)!.values()].reduce((a, b) => a + b, 0)]));
const df = new Map<number, number>(); for (const m of stmt.values()) for (const k of m.keys()) df.set(k, (df.get(k) ?? 0) + 1); const idf = (k: number) => Math.log(laws.length / (df.get(k) ?? 0.5));
// one step out: a def brings the names of its own body, at a part of their weight
const body = new Map(defs.map((d) => [d.k, d]));
const vec = (m: Map<number, number>, out: number): Map<number, number> => { const v = new Map<number, number>(); for (const k of m.keys()) { v.set(k, (v.get(k) ?? 0) + idf(k)); if (out && body.get(k)) for (const j of bag(body.get(k)!.v).keys()) v.set(j, (v.get(j) ?? 0) + out * idf(j)); } let n = 0; for (const x of v.values()) n += x * x; n = Math.sqrt(n) || 1; for (const [k, x] of v) v.set(k, x / n); return v; };
const cos = (a: Map<number, number>, b: Map<number, number>) => { let s = 0; const [x, y] = a.size < b.size ? [a, b] : [b, a]; for (const [k, v] of x) s += v * (y.get(k) ?? 0); return s; };
const v0 = new Map([...stmt].map(([k, m]) => [k, vec(m, 0)])), v1 = new Map([...stmt].map(([k, m]) => [k, vec(m, 0.3)]));
const uses = new Map(laws.map((d) => [d.k, [...bag(d.v).keys()].filter((k) => stmt.has(k) && k !== d.k)]));
const res: Record<string, number[]> = {}; const put = (n: string, r: number) => (res[n] ??= []).push(r); let asked = 0; const all = eqProofs();
for (const k of all.filter((_, i) => i % 4 === 0)) { const us = uses.get(k)!; if (!us?.length) continue; asked++; const i = index[k]!, cand = laws.filter((d) => index[d.k]! < i).map((d) => d.k), g = stmt.get(k)!, a0 = v0.get(k)!, a1 = v1.get(k)!;
  // neighbours: the laws that proofs of alike statements used, each with the likeness as its weight
  const near = cand.map((c) => [cos(a1, v1.get(c)!), c] as const).sort((x, y) => y[0] - x[0]).slice(0, 24), votes = new Map<number, number>(); for (const [s, c] of near) for (const u of uses.get(c)!) votes.set(u, (votes.get(u) ?? 0) + s * s);
  const orders: Record<string, (c: number) => number> = { size: (c) => size.get(c)!, "last first": (c) => index[c]!, "shared names": (c) => { let n = 0; for (const x of stmt.get(c)!.keys()) if (g.has(x)) n++; return n; }, cosine: (c) => cos(a0, v0.get(c)!), "cosine, one step out": (c) => cos(a1, v1.get(c)!), "neighbours' laws + cosine": (c) => cos(a1, v1.get(c)!) + (votes.get(c) ?? 0) };
  for (const [n, o] of Object.entries(orders)) { const sc = new Map(cand.map((c) => [c, o(c)])); for (const u of us) { const s = sc.get(u); if (s === undefined) continue; let r = 0; for (const x of sc.values()) if (x > s) r++; put(n, r); } } }
console.log(`${asked} proofs, ${laws.length} laws`); for (const [n, r] of Object.entries(res)) { r.sort((a, b) => a - b); const p = (k: number) => (100 * r.filter((x) => x < k).length / r.length).toFixed(0) + "%"; console.log(n.padEnd(28), `in the first 5: ${p(5)}, 10: ${p(10)}, 40: ${p(40)}, 100: ${p(100)}; half within ${r[r.length >> 1]}`); } void nice;
