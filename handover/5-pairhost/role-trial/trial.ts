// trial.ts wasm|DEVICE: the cases of the WASM trial of the role blocks and the cut frame (merge/3b-roles 51fa74c3), on WASM as there, or
// on a SPIR-V device. gen makes the modules, and runs on WASM in both
import { readFileSync, writeFileSync } from "node:fs";
import { getSpirvMachine } from "../../win/src/Targets/Spirv/Model/host.ts";
const device = process.argv[2]!; const isWasm = device === "wasm";
type X = { memory: WebAssembly.Memory; alloc: (n: number) => number; run: (a: number, n: number) => number };
const D = import.meta.dir;
const execWasm = (wasm: Uint8Array, input: Uint8Array): { status: number; out: Uint8Array } => {
  const x = new WebAssembly.Instance(new WebAssembly.Module(wasm), {}).exports as unknown as X;
  const at = x.alloc(input.length) >>> 0;
  new Uint8Array(x.memory.buffer).set(input, at);
  const status = x.run(at, input.length) >>> 0;
  if (status !== 0) return { status, out: new Uint8Array() };
  const v = new DataView(x.memory.buffer);
  return { status, out: new Uint8Array(x.memory.buffer, v.getUint32(0, true), v.getUint32(4, true)).slice() };
};
const STATUS: Record<string, number> = { halt: 0, out_of_memory: 1, no_result: 2 };
const execSpirv = (program: Uint8Array, input: Uint8Array): { status: number; out: Uint8Array } => {
  const m = getSpirvMachine(program, { device, maxPages: 0, lose: -1 }); m.step([input]); const end = m.collect(); m.stop();
  return { status: STATUS[end.kind] ?? (end.kind as never), out: end.kind === "halt" ? end.bytes : new Uint8Array() };
};
const exec = isWasm ? execWasm : execSpirv;
const gen = readFileSync(`${D}/${isWasm ? "wasm" : "spirv"}.wasm`);
const make = (n: number) => { const r = execWasm(gen, new Uint8Array([n])); if (r.status !== 0 || !r.out.length) throw new Error(`module ${n}: status ${r.status}, ${r.out.length} bytes`); return r.out; };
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
const [from, to] = process.argv.length > 3 ? process.argv.slice(3).map(Number) as [number, number] : [0, isWasm ? 2000 : 0];
for (let i = 0; i < 2000; i++) { const ws = tree(rnd(8)); if (i < from || i >= to) continue; const b = words(ws); const r = exec(echo, b); if (ws.length > 4001) { refused++; if (r.status !== 2) wrong++; continue; } ran++; most = Math.max(most, ws.length); if (r.status !== 0 || !same(r.out, b)) { if (wrong < 3) console.log("WRONG", device, `case ${i}, status ${r.status}`, Buffer.from(b).toString("hex").slice(0, 2000), "->", Buffer.from(r.out).toString("hex").slice(0, 2000)); wrong++; } }
check("random values", wrong === 0, `${ran} written back, largest ${most} words, ${refused} above the limit, ${wrong} wrong`);
if (process.argv.length > 3) process.exit(bad ? 1 : 0);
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
writeFileSync(`${D}/echo.${isWasm ? "wasm.out" : "spirv"}`, echo); console.log(device, bad === 0 ? "ALL OK" : `${bad} FAILED`); process.exit(bad ? 1 : 0);
