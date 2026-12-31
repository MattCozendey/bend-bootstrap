// the host of a main that offers calls, with answers made by hand
import { readFileSync } from "node:fs";
import { getWorkCase } from "../../../src/Targets/shared/tests/gates.ts";
type X = { memory: WebAssembly.Memory; alloc: (n: number) => number; run: (a: number, n: number) => number };
type Row = number[][];
type Offer = { t: number; n: number; row: Row };
const D = import.meta.dir;
const open = (wasm: Uint8Array) => {
  const x = new WebAssembly.Instance(new WebAssembly.Module(wasm), {}).exports as unknown as X;
  return { x, step: (input: Uint8Array): { status: number; out: Uint8Array } => {
    const at = x.alloc(input.length) >>> 0;
    new Uint8Array(x.memory.buffer).set(input, at);
    const status = x.run(at, input.length) >>> 0;
    if (status !== 0 && status !== 3) return { status, out: new Uint8Array() };
    const v = new DataView(x.memory.buffer);
    return { status, out: new Uint8Array(x.memory.buffer, v.getUint32(0, true), v.getUint32(4, true)).slice() };
  } };
};
const field = (n: number): number[] => n < 128 ? [n] : [(n & 127) | 128, ...field(n >>> 7)];
const bytes = (ws: Row): number[] => ws.flatMap(([lo, hi]) => { const b = Buffer.alloc(8); b.writeUInt32LE(lo >>> 0, 0); b.writeUInt32LE(hi >>> 0, 4); return [...b]; });
const rows = (b: Uint8Array): Row => { const v = new DataView(b.buffer, b.byteOffset, b.byteLength); return Array.from({ length: b.length / 8 }, (_, i) => [v.getUint32(i * 8, true), v.getUint32(i * 8 + 4, true)]); };
const reader = (b: Uint8Array) => { let i = 0; const next = (): number => { let r = 0, s = 1; for (;;) { const c = b[i++]; if (c === undefined) throw new Error("the message ends too soon"); r += (c & 127) * s; s *= 128; if (c < 128) return r; } }; return { next, at: () => i }; };
// commands
export const begin = (i: Uint8Array) => [1, ...field(i.length), ...i];
export const local = (t: number) => [6, ...field(t)];
export type Slice = { cell: number; kids: number[]; row: Row };
export const handle = (root: number, ss: Slice[]) => [...field(root), ...field(ss.length), ...ss.flatMap((s) => { const b = bytes(s.row); return [...field(s.cell), ...field(s.kids.length), ...s.kids.flatMap(field), ...field(b.length), ...b]; })];
export const evict = (cs: number[]) => [9, ...field(cs.length), ...cs.flatMap(field)];
let cell = 0;
// the value as one block whose cell is free at once
export const value = (t: number, ws: Row) => { const c = cell++ % 3; return [7, ...field(t), ...handle(c, [{ cell: c, kids: [], row: ws }]), ...evict([c])]; };
export const give = (t: number, root: number, ss: Slice[]) => [7, ...field(t), ...handle(root, ss)];
// one step of main as a message
type Told = { asks: boolean; waits: number[] | undefined; offers: Offer[] };
const told = (x: X, out: Uint8Array): Told => {
  const r = reader(out); const len = r.next(); const end = r.at() + len; const last = r.next();
  if (![0, 3, 7].includes(last)) throw new Error(`last word ${last}`);
  const waits = last === 3 ? Array.from({ length: r.next() }, r.next) : undefined;
  const forks: { t: number; at: number }[] = [];
  while (r.at() < end) { const k = r.next(); if (k !== 2) throw new Error(`note ${k}`); forks.push({ t: r.next(), at: r.next() }); }
  if (r.at() !== end) throw new Error("the head has another length");
  const blocks = new Map<number, Uint8Array>();
  let first = true;
  while (r.at() < out.length) { const a = r.next(), n = r.next(), h = r.next(); if (h === 0) { if (last !== 0 || !first) throw new Error("a request that is no request"); } else { const k = r.next(), m = r.next(); if (m !== 0) throw new Error("children"); blocks.set(k, new Uint8Array(x.memory.buffer, a, n).slice()); } first = false; }
  if (r.at() !== out.length) throw new Error("the message has another length");
  return { asks: last === 0, waits, offers: forks.map(({ t, at }, n) => { const b = blocks.get(at); if (!b) throw new Error(`no block ${at}`); return { t, n, row: rows(b) }; }) };
};
export type Policy = (o: Offer, waited: boolean) => number[] | undefined;
export const session = (wasm: Uint8Array, input: Uint8Array, policy: Policy) => {
  const { x, step } = open(wasm); const openT = new Map<number, Offer>(); const offers: Offer[] = []; let waits = 0, steps = 0, deep = 0;
  let r = step(new Uint8Array([...begin(input), 0]));
  while (r.status === 3) {
    if (++steps > 200000) throw new Error("too many steps");
    const m = told(x, r.out); if (m.asks) throw new Error("ask");
    for (const x of m.offers) { const o = { ...x, n: offers.length }; if (openT.has(o.t)) throw new Error(`ticket ${o.t} is open twice`); openT.set(o.t, o); offers.push(o); deep = Math.max(deep, openT.size); }
    if (m.waits) { waits++; if (!m.waits.length ? !openT.size : m.waits.some((t) => !openT.has(t))) throw new Error("waits for a ticket that is not open"); }
    const row: number[] = [];
    for (const o of [...openT.values()]) { const waited = !!m.waits && (m.waits.length === 0 || m.waits.includes(o.t)); const a = policy(o, waited); if (a) { row.push(...a); openT.delete(o.t); } else if (waited) throw new Error("the policy must answer"); }
    r = step(new Uint8Array([...row, 0]));
  }
  return { status: r.status, out: r.out, offers, waits, steps, deep, mb: x.memory.buffer.byteLength / 2 ** 20 };
};
export const plain = (wasm: Uint8Array, input: Uint8Array) => open(wasm).step(input);
export const compile = (gen: Uint8Array, mode: number, book: Uint8Array): Uint8Array => {
  const r = open(gen).step(new Uint8Array([mode, ...book])); if (r.status !== 0 || !r.out.length) throw new Error(`mode ${mode}: status ${r.status}, ${r.out.length} bytes`); return r.out; };
export const names = (b: Uint8Array): Map<string, number> => { const v = new DataView(b.buffer, b.byteOffset, b.byteLength); const m = new Map<string, number>(); for (let i = 0; i < b.length;) { const x = v.getUint32(i, true), n = v.getUint32(i + 4, true); m.set(Buffer.from(b.subarray(i + 8, i + 8 + n)).toString(), x); i += 8 + n; } return m; };
export { getWorkCase };
