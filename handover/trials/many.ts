// step 2: many calls in one row, answers in one message, cancel, tickets used again
import { compile, getWorkCase, helper, local, readFileSync, session, until, type Row } from "./helper.ts";
const D = import.meta.dir; const gen = readFileSync(process.env.WORK ?? `${D}/wbook.wasm`), genMain = readFileSync(process.env.MAIN ?? `${D}/wbook.wasm`);
const book = readFileSync(`${D}/work.book`);
const main = compile(genMain, 1, book), work = compile(gen, Number(process.env.MODE ?? 3), book);
let bad = 0; const check = (what: string, ok: boolean, note = "") => { if (!ok) bad++; console.log(ok ? "ok  " : "FAIL", what, note); };
const offers = (["even", "chain", "pair", "constructor", "argument", "four"] as const).flatMap((s, i) => session(main, getWorkCase(s, s === "chain" ? 40 : 6, 300, 7 + i).input as Uint8Array, (o) => local(o.t)).offers.map((o) => o.row));
const one = helper(work); const want = offers.map((r) => JSON.stringify(until(one, one.step([{ submit: [1, 1, r] }]), 1)));
check("the calls differ", new Set(want).size > 20, `${offers.length} calls, ${new Set(want).size} values, ${want.filter((w) => w === undefined).length} without a value`);
let seed = 5; const rnd = (n: number) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return (seed >>> 8) % n; };
// n calls in one row
for (const n of [2, 64, 65, 300, 1000]) { const h = helper(work); const got = new Map<number, string>(); const at = performance.now();
  let r = h.step(Array.from({ length: n }, (_, t) => ({ submit: [t, t, offers[t % offers.length]!] as [number, number, Row] })));
  for (let i = 0; i < 1e5; i++) { if (r.status !== 3) break; r.answers.forEach((a) => got.set(a.t, JSON.stringify(a.row))); if (!h.work.size) break; r = h.raw([]); }
  const wrong = [...got].filter(([t, v]) => v !== want[t % offers.length]).length;
  check(`${n} calls in one row`, r.status === 3 && got.size === n && wrong === 0, `status ${r.status}, ${got.size} answers, ${wrong} wrong, ${h.all.steps} steps, at most ${h.all.most} in one, ${h.mb()} MB, ${(performance.now() - at).toFixed(0)} ms`); }
// random rows: new calls, cancels in the same row and later, tickets used again
{ const h = helper(work); const now = new Map<number, number>(); let got = 0, wrong = 0, gone = 0, again = 0, late = 0; const used = new Set<number>(); let status = 3;
  for (let i = 0; i < 4000 && status === 3; i++) { const cs: { submit?: [number, number, Row]; cancel?: number }[] = [];
    for (let j = rnd(6); j > 0; j--) { const t = rnd(40); if (now.has(t)) { if (rnd(2)) { cs.push({ cancel: t }); now.delete(t); gone++; if (used.has(t)) late++; } } else { const k = rnd(offers.length); cs.push({ submit: [t, rnd(50), offers[k]!] }); now.set(t, k); if (used.has(t)) again++; used.add(t); } }
    const r = h.step(cs); status = r.status; for (const a of r.answers) { got++; const k = now.get(a.t); if (k === undefined || JSON.stringify(a.row) !== want[k]) wrong++; now.delete(a.t); } }
  check("4,000 random rows", status === 3 && wrong === 0 && got > 1000, `status ${status}, ${got} answers, ${wrong} wrong, ${gone} cancelled, ${again} tickets used again`); }
{ const h = helper(work); const s = (t: number, k: number) => ({ submit: [t, t, offers[k]!] as [number, number, Row] }); let r = h.step([s(1, 0), s(2, 1), s(3, 2), { cancel: 1 }, s(1, 5), { cancel: 3 }, s(3, 6)]); const got: string[] = []; for (let i = 0; i < 20 && r.status === 3; i++) { r.answers.forEach((a) => got.push(`${a.t}:${[0, 1, 2, 5, 6].find((k) => JSON.stringify(a.row) === want[k])}`)); r = h.raw([]); }
  check("cancel and the same ticket again in one row", got.sort().join() === "1:5,2:1,3:6", got.join()); }
// a long call that runs over many steps, and a cancel while it runs
{ const big = session(main, getWorkCase("even", 9, 20000, 7).input as Uint8Array, (o) => local(o.t)).offers[0]!.row; const h = helper(work); const v = JSON.stringify(until(h, h.step([{ submit: [3, 3, big] }]), 3)); const steps = h.all.steps;
  check("a long call goes over many steps", steps > 3 && v !== undefined, `${steps} steps`);
  const g = helper(work); const r1 = g.step([{ submit: [3, 3, big] }, { submit: [4, 4, offers[0]!] }]); const r2 = g.step([{ cancel: 3 }]);
  const a = r1.answers.concat(r2.answers); check("a cancel while it runs, then the next call", a.length === 1 && a[0]!.t === 4 && JSON.stringify(a[0]!.row) === want[0], `${a.map((x) => x.t)} answered after ${g.all.steps} steps`);
  const k = g.step([{ submit: [3, 3, offers[1]!] }]); check("its ticket is used again", JSON.stringify(until(g, k, 3)) === want[1]); }
console.log(bad ? `${bad} FAILED` : "ALL OK");
