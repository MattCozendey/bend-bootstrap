// rounds.ts BOOK COUNT SEED LOW HIGH MODE: opens many proofs at once, and works until nothing changes
// MODE wake: a proven law wakes only the questions that looked up one of its heads. MODE all: each round asks all again
import { setup, eqProofs, askK, nice, shut, asked, headsOf } from "./synth.ts";
import { clear, body } from "./core.ts"; import { defs } from "./store.ts";
const [, , f, count, seed, low, high, mode] = process.argv; setup(f!); clear(); const all = eqProofs();
let x = Number(seed) || 1; const rnd = () => (x = (Math.imul(x, 1103515245) + 12345) >>> 0) / 2 ** 32;
// neighbours in the book, so that open defs use one another
const at = Math.floor(rnd() * Math.max(1, all.length - Number(count))), open = all.slice(at, at + Number(count)); const last = new Map(defs.map((d, i) => [d.k, i]));
for (const k of open) shut[k] = 1; const t0 = performance.now(); let runs = 0, alone = 0, wakes = 0; const left = new Set(open), look = new Map<number, Set<number>>(); const from: string[] = [];
for (let fuel = Number(low); fuel <= Number(high); fuel *= 8) {
  let todo = [...left], round = 0, got0 = open.length - left.size;
  while (todo.length) {
    round++; const next = new Set<number>(); let hit = false;
    for (const k of todo) { if (!left.has(k)) continue; runs++; const r = askK([k], [], [], fuel); look.set(k, asked);
      if (r.kind !== "found" || r.why.startsWith("WRONG")) { if (r.why.startsWith("WRONG")) console.log("WRONG", nice(k)); continue; }
      hit = true; left.delete(k); shut[k] = 0; body[k] = r.bodies[0]![1] >= 0 ? body[k]! : 0; if (round > 1) alone++;
      if (mode === "wake") { const hs = headsOf(k); for (const o of left) if (last.get(o)! > last.get(k)! && look.get(o) && hs.some((h) => look.get(o)!.has(h))) { if (!next.has(o)) wakes++; next.add(o); } } }
    todo = mode === "wake" ? [...next] : hit ? [...left] : [];
  }
  from.push(`fuel ${fuel}: ${open.length - left.size - got0} more, ${round} rounds, ${(performance.now() - t0).toFixed(0)} ms`);
}
console.log(`${mode}: ${open.length - left.size} of ${open.length} proven, ${alone} of them only after another one was, ${runs} runs, ${(performance.now() - t0).toFixed(0)} ms; ${from.join("; ")}`);
