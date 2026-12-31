import { readFileSync, writeFileSync } from "node:fs";
type X = { memory: WebAssembly.Memory; alloc: (n: number) => number; run: (a: number, n: number) => number };
const D = import.meta.dir;
const exec = (wasm: Uint8Array, input: Uint8Array): { status: number; out: Uint8Array; mb: number } => {
  const x = new WebAssembly.Instance(new WebAssembly.Module(wasm), {}).exports as unknown as X;
  const at = x.alloc(input.length) >>> 0;
  new Uint8Array(x.memory.buffer).set(input, at);
  const status = x.run(at, input.length) >>> 0;
  const mb = x.memory.buffer.byteLength / 2 ** 20;
  if (status !== 0) return { status, out: new Uint8Array(), mb };
  const v = new DataView(x.memory.buffer);
  return { status, out: new Uint8Array(x.memory.buffer, v.getUint32(0, true), v.getUint32(4, true)).slice(), mb };
};
const gen = readFileSync(`${D}/module.wasm`);
const make = (n: number) => { const r = exec(gen, new Uint8Array([n])); if (r.status !== 0 || !r.out.length) throw new Error(`module ${n}: status ${r.status}, ${r.out.length} bytes`); return r.out; };
const words = (ws: number[][]) => { const b = new Uint8Array(ws.length * 8); const v = new DataView(b.buffer); ws.forEach(([lo, hi], i) => { v.setUint32(i * 8, lo, true); v.setUint32(i * 8 + 4, hi, true); }); return b; };
const same = (a: Uint8Array, b: Uint8Array) => Buffer.compare(a, b) === 0;
const u32s = (b: Uint8Array) => Array.from({ length: b.length / 4 }, (_, i) => new DataView(b.buffer, b.byteOffset).getUint32(i * 4, true));
const names = u32s(make(4)); const mask = u32s(make(5))[0];
const [F, T, NIL, CON, UNIT, , , , , , , , , LT, EQ, GT] = names;
console.log("names", names.length, "different", new Set(names).size, "| mask of F", mask);
let bad = 0;
const check = (what: string, ok: boolean, note = "") => { if (!ok) bad++; console.log(ok ? "ok  " : "FAIL", what, note); };
const [echo, value, work, plain] = [0, 1, 2, 3].map(make);
console.log("sizes", echo.length, value.length, work.length, plain.length);
const back = (what: string, ws: number[][]) => { const i = words(ws); const r = exec(echo, i); check(what, r.status === 0 && same(r.out, i), `status ${r.status}, ${ws.length} words`); };
back("nat", [[5, 7]]); back("u32", [[4000000007, 8]]); back("rfl", [[0, 1]]); back("opq", [[0, 2]]); back("nil", [[0, 12]]); back("label", [[CON, 0]]); back("True", [[T, 6]]);
for (const n of [1, 3, 8, 16, 31, 32]) back(`word ${n}`, [[n === 32 ? 0xdeadbeef : (1 << (n - 1)) >>> 0, 9 + 256 * n]]);
back("con(5, Q1(u32, byte))", [[5, 7], [4000000007, 8], [9, 9 + 256 * 8], [0, 4], [CON, 6 + 512]]);
back("list of 3", [[1, 7], [2, 7], [3, 7], [0, 12], [0, 13], [0, 13], [0, 13]].slice(0, 7));
let seed = 7; const rnd = (n: number) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return (seed >>> 8) % n; };
const tree = (d: number): number[][] => { const k = d === 0 ? rnd(4) : 4 + rnd(4);
  if (k === 0) return [[rnd(1e6), 7]]; if (k === 1) return [[rnd(1e9), 8]]; if (k === 2) return [[[F, T, NIL, UNIT, LT][rnd(5)], 6]]; if (k === 3) return [[rnd(256), 9 + 2048]];
  if (k === 4) return [...tree(d - 1), ...tree(d - 1), [0, 3 + rnd(3)]]; if (k === 5) { const n = 1 + rnd(4); return [...Array.from({ length: n }, () => tree(d - 1)).flat(), [[EQ, GT, CON][rnd(3)], 6 + 256 * n]]; }
  if (k === 6) return [...tree(d - 1), ...tree(d - 1), [CON, 6 + 512]]; return [...tree(d - 1), [LT, 6 + 256]]; };
let ran = 0, wrong = 0, most = 0, refused = 0;
for (let i = 0; i < 2000; i++) { const ws = tree(rnd(8)); const b = words(ws); const r = exec(echo, b); if (ws.length > 4001) { refused++; if (r.status !== 2) wrong++; continue; } ran++; most = Math.max(most, ws.length); if (r.status !== 0 || !same(r.out, b)) wrong++; }
check("random values", wrong === 0, `${ran} written back, largest ${most} words, ${refused} above the limit, ${wrong} wrong`);
const long = Array.from({ length: 4001 }, () => [LT, 6 + 256]); long[0] = [1, 7];
back("a chain at the limit", long);
check("a chain above the limit is refused", exec(echo, words([...long, [LT, 6 + 256]])).status === 2);
check("a name that nobody has is refused", exec(echo, words([[123, 6]])).status === 2);
const num = (m: Uint8Array, i: number[][]) => { const r = exec(m, words(i)); return r.status === 0 ? u32s(r.out).join(",") : `status ${r.status}`; };
// f(5): F has v = 100 and x = 5, g(x + 10) = 16, and G gives v + g + x = 121
check("F as always", num(plain, [[0, 8]]) === "121,8", num(plain, [[0, 8]]));
check("F with the value 16 from outside", num(value, [[16, 8]]) === "121,8", num(value, [[16, 8]]));
check("F with the value 7 from outside", num(value, [[7, 8]]) === "112,8", num(value, [[7, 8]]));
check("B alone, without the value of A", num(work, [[0, 8]]) === "16,8", num(work, [[0, 8]]));

// arrays: the child 0 is a flat array, the child 1 the U32 77, at any place of a random value
const genBad = readFileSync(`${D}/module_bad.wasm`);
const kids = make(6); const kidsBad = exec(genBad, new Uint8Array([6])).out;
const ARR = [0, 17], NUM = [1, 17];
const leaf = (w: number[]) => w[1] === 7 || w[1] === 8 || w[1] === 6;
const swap = (ws: number[][], to: number[]) => { const at = ws.map((w, i) => leaf(w) ? i : -1).filter((i) => i >= 0); if (!at.length) return undefined; const i = at[rnd(at.length)]; return { row: ws.map((w, j) => j === i ? to : w), i }; };
const run = (m: Uint8Array, ws: number[][]) => { try { return exec(m, words(ws)); } catch (e) { return { status: -1, out: new Uint8Array(), mb: 0 }; } };
check("an array alone is refused", run(kids, [ARR]).status === 2, `status ${run(kids, [ARR]).status}`);
check("the child 1 is its value", num(kids, [NUM]) === "77,8", num(kids, [NUM]));
const nested = (d: number) => [ARR, ...Array.from({ length: d }, () => [LT, 6 + 256])];
for (const d of [1, 2, 10, 1000, 4000]) check(`an array ${d} deep is refused`, run(kids, nested(d)).status === 2);
let taken = 0, lost = 0, good = 0, n = 0, badTaken = 0;
for (let i = 0; i < 2000; i++) { const ws = tree(rnd(8)); const a = swap(ws, ARR), b = swap(ws, NUM); if (!a || !b) continue; n++;
  if (run(kids, a.row).status !== 2) taken++;
  const r = run(kids, b.row); if (r.status === 0 && same(r.out, words(ws.map((w, j) => j === b.i ? [77, 8] : w)))) good++; else lost++;
  if (i < 300 && run(kidsBad, a.row).status === 0) badTaken++; }
check("an array at a random place is refused", taken === 0 && n > 1000, `${n} values, ${taken} went over`);
check("a number at a random place goes over", lost === 0, `${good} right, ${lost} wrong`);
check("the writer without the test for arrays is caught", badTaken > 0, `${badTaken} arrays went over`);

// the collector: the state, a word and the value of a slot have the head 1 after the last collection
const v = [[5, 7], [4000000007, 8], [0, 4], [6, 7], [0, 12], [0, 13], [0, 13]];
const head = [[1, 8], ...v, [0, 4]];
const spun = [...head, ...head, [0, 4], ...head, [0, 4]];
const spin = (k: number, gen2 = gen) => { const m = exec(gen2, new Uint8Array([k])).out; const at = performance.now(); const r = run(m, v); return { r, ok: r.status === 0 && same(r.out, words(spun)), note: `status ${r.status}, ${r.mb.toFixed(0)} MB, ${(performance.now() - at).toFixed(0)} ms` }; };
{ const r = spin(7); check("the slot 0 and the state after 3 collections", r.ok, r.note); }
{ const r = spin(8); check("the slot 7 and the state after 3,000,000 collections", r.ok, r.note); }
{ const r = spin(9); check("the last slot after 1,000 collections", r.ok, r.note); }
{ const r = spin(10); check("a slot past the last one is refused", r.r.status === 2, r.note); }
{ const r = num(make(12), []); check("the table shrinks again", r === [101, 8, 6, 8, 0, 4, 0, 8, 0, 4].join(","), r); }
{ const r = spin(11); check("the collector that forgets is caught", !r.ok, r.note); }
console.log(bad === 0 ? "ALL OK" : `${bad} FAILED`);
