// the host of a helper, and trials with the offers of a real main. The rows and messages are made and read by hand
import { readFileSync } from "node:fs";
import { compile, getWorkCase, local, plain, session, value, type Policy } from "./role.ts";
type Row = number[][];
type X = { memory: WebAssembly.Memory; alloc: (n: number) => number; run: (a: number, n: number) => number };
const field = (n: number): number[] => n < 128 ? [n] : [(n & 127) | 128, ...field(n >>> 7)];
const bytes = (ws: Row): number[] => { const b = Buffer.alloc(ws.length * 8); ws.forEach(([lo, hi], i) => { b.writeUInt32LE(lo! >>> 0, i * 8); b.writeUInt32LE(hi! >>> 0, i * 8 + 4); }); return [...b]; };
const rowOf = (b: Uint8Array): Row => { const v = new DataView(b.buffer, b.byteOffset, b.byteLength); return Array.from({ length: b.length / 8 }, (_, i) => [v.getUint32(i * 8, true), v.getUint32(i * 8 + 4, true)]); };
export type Answer = { t: number; row: Row | undefined };
export type Told = { status: number; answers: Answer[]; waits: boolean };
export const submit = (t: number, cell: number, ws: Row) => { const b = bytes(ws); return [3, ...field(t), ...field(cell), 1, ...field(cell), 0, ...field(b.length), ...b, 9, 1, ...field(cell)]; };
export const cancel = (t: number) => [4, ...field(t)];
export const helper = (wasm: Uint8Array) => {
  const x = new WebAssembly.Instance(new WebAssembly.Module(wasm), {}).exports as unknown as X;
  const work = new Set<number>(); const all = { steps: 0, answers: 0, most: 0 };
  const step = (cmds: number[]): Told => {
    const input = Uint8Array.from([...cmds, 0]); const at = x.alloc(input.length) >>> 0; new Uint8Array(x.memory.buffer).set(input, at);
    const status = x.run(at, input.length) >>> 0; all.steps++;
    if (status !== 3) return { status, answers: [], waits: false };
    const v = new DataView(x.memory.buffer); const o = new Uint8Array(x.memory.buffer, v.getUint32(0, true), v.getUint32(4, true)).slice();
    let i = 0; const next = (): number => { let r = 0, s = 1; for (;;) { const c = o[i++]; if (c === undefined) throw new Error("the message ends too soon"); r += (c & 127) * s; s *= 128; if (c < 128) return r; } };
    const len = next(), end = i + len, last = next(); if (last !== 7) throw new Error(`last word ${last}`);
    const notes: { t: number; at: number | undefined }[] = [];
    while (i < end) { const k = next(); if (k === 4) notes.push({ t: next(), at: next() }); else if (k === 5) notes.push({ t: next(), at: undefined }); else throw new Error(`note ${k}`); }
    if (i !== end) throw new Error("the head has another length");
    const blocks = new Map<number, Row>();
    while (i < o.length) { const a = next(), n = next(), h = next(), e = i + h, k = next(), m = next(); if (m !== 0 || i !== e || n % 8) throw new Error("entry"); if (blocks.has(k)) throw new Error("a key twice"); blocks.set(k, rowOf(new Uint8Array(x.memory.buffer, a, n).slice())); }
    if (i !== o.length) throw new Error("the message has another length");
    const answers = notes.map(({ t, at }) => { if (!work.delete(t)) throw new Error(`an answer for ${t}, which is no work`); const row = at === undefined ? undefined : blocks.get(at); if (at !== undefined && !row) throw new Error(`no block ${at}`); return { t, row }; });
    all.answers += answers.length; all.most = Math.max(all.most, answers.length);
    return { status, answers, waits: false };
  };
  return { all, work, mb: () => x.memory.buffer.byteLength / 2 ** 20,
    step: (cs: { submit?: [number, number, Row]; cancel?: number }[]) => step(cs.flatMap((c) => { if (c.submit) { work.add(c.submit[0]); return submit(...c.submit); } work.delete(c.cancel!); return cancel(c.cancel!); })),
    raw: step };
};
export const until = (h: ReturnType<typeof helper>, first: Told, t: number, most = 100000): Row | undefined => {
  for (let r = first, i = 0; ; i++) { if (r.status !== 3) throw new Error(`the helper ends with ${r.status}`); const a = r.answers.find((a) => a.t === t); if (a) return a.row; if (i > most) throw new Error("no answer"); r = h.raw([]); }
};
export { compile, getWorkCase, local, plain, session, value, field, bytes, readFileSync };
export type { Policy, Row };
