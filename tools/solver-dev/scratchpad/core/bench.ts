// bench.ts BOOK FUEL SHARD STRIDE SECS: hides the proof of an equation, and finds it again
import { setup, eqProofs, askK, nice } from "./synth.ts";
import { clear, body, S } from "./core.ts"; import { pretty } from "./synth.ts";
const orig = (k: number) => { try { return pretty(body[k]!).slice(0, 500); } catch { return "?"; } };
void S; import { appendFileSync } from "node:fs";
const [, , f, fuel, sh, st, secs, out] = process.argv; setup(f!); const all = eqProofs(); clear();
const ks = process.env.ONLY ? all.filter((k) => nice(k) === process.env.ONLY) : all.filter((_, i) => i % Number(st) === Number(sh)); const end = performance.now() + Number(secs) * 1000;
let n = 0, ok = 0, wrong = 0, err = 0, none = 0; const ms: number[] = [], fm: number[] = [];
for (const k of ks) { if (performance.now() > end) break; n++; const w0 = performance.now(); if (process.env.TRACE) console.log(nice(k)); try { const r = askK([k], [], [], Number(fuel)); if (r.why.startsWith("WRONG")) { wrong++; console.log(nice(k), r.why.slice(0, 200)); } else if (r.kind === "found") { ok++; ms.push(r.ms); } else { fm.push(r.ms); if (r.kind === "none") { none++; console.log("NONE?", nice(k), r.why.slice(0, 200)); } } if (out) appendFileSync(out, `${r.kind} ${r.ms.toFixed(1)} ${nice(k)} | ${orig(k)} | ${r.notes[0] ?? ""}\n`); } catch (e) { err++; if (err < 4) console.log("ERR", nice(k), String((e as Error).stack).slice(0, 300)); } if (performance.now() - w0 > 400) console.log("slow", (performance.now() - w0).toFixed(0), nice(k)); }
ms.sort((a, b) => a - b); fm.sort((a, b) => a - b); if (out) appendFileSync(out + ".end", ""); const p = (x: number[], q: number) => (x[Math.floor(x.length * q)] ?? 0).toFixed(1);
console.log(`fuel ${fuel}: ${ok} of ${n} found (${all.length} in the book), wrong ${wrong}, none ${none}, errors ${err}; found in ms: half ${p(ms, .5)}, 90% ${p(ms, .9)}; not found: half ${p(fm, .5)}, 90% ${p(fm, .9)}`);
