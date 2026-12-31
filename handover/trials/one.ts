// step 1: each offer of a real main, one at a time, to a real helper; main gets the value that comes back
import { compile, getWorkCase, helper, plain, readFileSync, session, until, value, local, type Row } from "./helper.ts";
const D = import.meta.dir; const gen = readFileSync(`${D}/wbook.wasm`), genMain = readFileSync(process.env.MAIN ?? `${D}/wbook.wasm`);
const book = readFileSync(`${D}/work.book`);
const main = compile(genMain, 1, book), work = compile(gen, Number(process.env.MODE ?? 3), book), one = compile(gen, 0, book);
console.log("sizes", one.length, main.length, work.length);
const hex = (b: Uint8Array) => Buffer.from(b).toString("hex");
let bad = 0; const check = (what: string, ok: boolean, note = "") => { if (!ok) bad++; console.log(ok ? "ok  " : "FAIL", what, note); };
type Shape = "even" | "chain" | "pair" | "constructor" | "argument" | "four";
const CASES: [Shape, number, number, number][] = [["even", 6, 300, 7], ["chain", 40, 300, 12], ["pair", 6, 300, 13], ["constructor", 6, 300, 14], ["argument", 6, 300, 15], ["four", 3, 300, 16], ["even", 8, 3560, 7], ["even", 0, 10, 3]];
for (const [shape, d, n, i] of CASES) {
  const c = getWorkCase(shape, d, n, i); const input = c.input as Uint8Array, want = hex(c.want as Uint8Array), name = `${shape} ${d} ${n}`;
  check(`${name}: the ordinary program`, hex(plain(one, input).out) === want);
  const h = helper(work); let vals = 0, none = 0, words = 0;
  const at = performance.now();
  const run = (off: number) => session(main, input, (o) => { const r = until(h, h.step([{ submit: [o.t % 7, o.t % 5, o.row] }]), o.t % 7); if (!r) { none++; return local(o.t); } vals++; words = Math.max(words, r.length); const w: Row = r.map((x) => [...x]); if (off) { const u = w.find((x) => x[1] === 8); if (u) u[0] = (u[0]! + off) >>> 0; } return value(o.t, w); });
  try { const s = run(0); check(`${name}: main with a helper`, s.status === 0 && hex(s.out) === want && (vals > 0 || s.offers.length === 0), `status ${s.status}, ${s.offers.length} offers, ${vals} values of at most ${words} words, ${none} without, ${h.all.steps} steps, ${h.mb()} MB, ${(performance.now() - at).toFixed(0)} ms`);
    if (vals) { const w = run(1); check(`${name}: a wrong value is seen in the output`, hex(w.out) !== want); } } catch (e) { check(`${name}: main with a helper`, false, String(e)); }
}
console.log(bad ? `${bad} FAILED` : "ALL OK");
