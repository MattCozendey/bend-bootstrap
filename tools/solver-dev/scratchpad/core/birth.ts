// birth.ts BOOK COUNT SEED FUEL GOALFUEL: does a stuck goal that defs share, proven once as its own law, pay for itself?
import { setup, eqProofs, askK, shut, asked, headsOf, leftOver, addLaws, pretty, nice, type Ser } from "./synth.ts"; import { clear, count, index, body } from "./core.ts"; import { defs } from "./store.ts";
const [, , f, cnt, seed, fuel, gfuel] = process.argv; setup(f!); clear(); const all = eqProofs(); let x = Number(seed); for (let i = 0; i < 3; i++) x = (Math.imul(x, 1103515245) + 12345) >>> 0;
const at = Math.floor(x / 2 ** 32 * (all.length - Number(cnt))), open = all.slice(at, at + Number(cnt)); for (const k of open) shut[k] = 1;
let spent = 0, bad = 0; const got = new Set<number>(), left = new Map<number, typeof leftOver>(), look = new Map<number, Set<number>>();
const one = (k: number, fu: number): string => { let r; try { r = askK([k], [], [], fu); } catch (e) { bad++; if (bad < 4) console.log(String((e as Error).stack).slice(0, 300)); return "err"; } spent += Math.min(count().steps, fu); look.set(k, asked); if (r.why.startsWith("WRONG")) { console.log("WRONG", nice(k), r.why); return "err"; } if (r.kind === "found") { shut[k] = 0; if (body[k]! < 0) lemma.set(k, pretty(r.bodies[0]![1])); } return r.kind; };
const lemma = new Map<number, string>();
const chunk = (ks: number[], fu: number): void => { for (let todo = ks; todo.length;) { const next = new Set<number>(); for (const k of todo) { if (got.has(k)) continue; if (one(k, fu) === "found") { got.add(k); left.delete(k); const hs = headsOf(k); for (const o of ks) if (!got.has(o) && index[o]! > index[k]! && left.has(o) && hs.some((h) => look.get(o)?.has(h))) next.add(o); } else left.set(k, leftOver); } todo = [...next]; } };
const t0 = performance.now(); chunk(open, Number(fuel)); const base = got.size, s0 = spent; console.log(`seed ${seed}: as a chunk ${base} of ${open.length}, ${(s0 / 1e6).toFixed(2)} M steps`);
const known = new Set<string>(), saved = new Set(got), savedShut = open.filter((k) => shut[k]);
if (process.argv[7] === "more") { const X = Number(process.argv[8]) * 1e6; chunk(savedShut, Number(fuel) + X / savedShut.length); console.log(`   more fuel for each: ${got.size}, ${((spent - s0) / 1e6).toFixed(2)} M steps more, ${(performance.now() - t0).toFixed(0)} ms`); process.exit(); }
for (let round = 1; round <= 3; round++) {
  const m = new Map<string, { tree: Ser; size: number; who: Set<number> }>(); for (const [k, ls] of left) for (const l of ls) { const e = m.get(l.key) ?? { tree: l.tree, size: l.size, who: new Set() }; e.who.add(k); m.set(l.key, e); }
  const cand = [...m].filter(([key, e]) => e.who.size > 1 && !known.has(key)).sort((a, b) => b[1].who.size - a[1].who.size || a[1].size - b[1].size).slice(0, 150); if (!cand.length) break; for (const [k] of cand) known.add(k);
  const s1 = spent, g1 = got.size, ls = cand.map(([, e]) => ({ tree: e.tree, before: [...e.who].reduce((a, b) => index[a]! < index[b]! ? a : b) })); const ks = addLaws(ls); let ok = 0, no = 0; const wake = new Set<number>();
  ks.forEach((k, i) => { const r = one(k, Number(gfuel)); if (r === "found") { ok++; for (const w of cand[i]![1].who) wake.add(w); } else if (r === "none") no++; }); const sg = spent;
  chunk([...wake].filter((k) => !got.has(k)).sort((a, b) => index[a]! - index[b]!), Number(fuel));
  console.log(`   round ${round}: ${cand.length} shared goals, ${ok} proven, ${no} false; ${wake.size} woken, ${got.size - g1} more defs; ${((sg - s1) / 1e6).toFixed(2)} M steps for goals, ${((spent - sg) / 1e6).toFixed(2)} M for the woken`);
  if (round === 1) console.log(ks.filter((k) => !shut[k]).slice(0, 6).map((k) => "      " + pretty(defs[index[k]!]!.T).slice(0, 170)).join("\n")); if (!ok) break;
}
void saved; console.log(`   in all ${got.size}, ${((spent - s0) / 1e6).toFixed(2)} M steps more, ${bad} errors, ${(performance.now() - t0).toFixed(0)} ms`);
