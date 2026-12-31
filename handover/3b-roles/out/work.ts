import { readFileSync } from "node:fs";
import { compile, evict, getWorkCase, give, local, names, plain, session, value, type Policy } from "./role.ts";
const D = import.meta.dir; const gen = readFileSync(`${D}/book.wasm`);
const book = readFileSync("WORK_BOOK");
const ns = names(compile(gen, 2, book)), GOT = ns.get("Got")!;
const one = compile(gen, 0, book), main = compile(gen, 1, book);
const hex = (b: Uint8Array) => Buffer.from(b).toString("hex");
let bad = 0, given = 0; const check = (what: string, ok: boolean, note = "") => { if (!ok) bad++; console.log(ok ? "ok  " : "FAIL", what, note); };
type Shape = "even" | "chain" | "pair" | "constructor" | "argument" | "four";
const CASES: [Shape, number, number, number][] = [["even", 6, 300, 7], ["chain", 40, 300, 12], ["pair", 6, 300, 13], ["constructor", 6, 300, 14], ["argument", 6, 300, 15], ["four", 3, 300, 16], ["even", 8, 3560, 7], ["even", 0, 10, 3]];
// the call B of an offer, for the shapes with one call after the first: the depth, the size and the seed of the leaves
const right = (shape: Shape, r: number[][]): [number, number, number] | undefined => {
  const nats = r.filter((w) => w[1] === 7).map((w) => w[0]), u = r.find((w) => w[1] === 8);
  if (!u || nats.length !== 2) return undefined;
  const [n, p] = nats; return [p, n, shape === "chain" ? u[0] : shape === "four" ? u[0] + 1 : (2 * u[0] + 1) >>> 0];
};
const wrong = compile(readFileSync(`${D}/book_bad.wasm`), 1, book);
let shown = new Set<string>();
for (const [shape, d, n, i] of CASES) {
  const c = getWorkCase(shape, d, n, i); const input = c.input as Uint8Array, want = hex(c.want as Uint8Array); const name = `${shape} ${d} ${n}`;
  check(`${name}: the ordinary program`, hex(plain(one, input).out) === want);
  let vals = 0, most = 0; let first: number | undefined;
  // the value Got{mix, leaves} of the call B, or undefined when this host can not work it out
  const got = (o: { row: number[][] }, off = 0): number[][] | undefined => { const a = right(shape, o.row); first ??= o.row.at(-1)![0]; if (!a || o.row.at(-1)![0] !== first) return undefined;
    const w = new DataView(Uint8Array.from(getWorkCase(shape, ...a).want as Uint8Array).buffer); vals++; return [[(w.getUint32(0, true) + off) >>> 0, 8], [w.getUint32(4, true), 8], [GOT, 6 + 512]]; };
  const answer = (o: { t: number; row: number[][] }, off = 0) => { const g = got(o, off); return g ? value(o.t, g) : local(o.t); };
  // the same value, where both fields are children. The cell of the second field stays, and later rows name it without a slice
  const stay = new Map<number, number>(); let again = 0;
  const parts = (o: { t: number; row: number[][] }) => { const g = got(o); if (!g) return local(o.t); const n = g[1][0]; const old = stay.get(n); const c = old ?? 1000 + stay.size; stay.set(n, c); if (old !== undefined) again++;
    return [...give(o.t, 2, [...(old === undefined ? [{ cell: c, kids: [], row: [g[1]] }] : []), { cell: 1, kids: [], row: [g[0]] }, { cell: 2, kids: [1, c], row: [[0, 17], [1, 17], [GOT, 6 + 512]] }]), ...evict([1, 2])]; };
  const P: Record<string, Policy> = { "local at once": (o) => local(o.t), "local when it waits": (o, w) => w ? local(o.t) : undefined, "value at once": (o) => answer(o), "value when it waits": (o, w) => w ? answer(o) : undefined,
    "value in parts when it waits": (o, w) => w ? parts(o) : undefined, "local, then value in parts": (o, w) => o.n % 2 === 1 ? (w ? parts(o) : undefined) : local(o.t),
    "local, then value": (o, w) => (o.n % 2 === 1 ? (w ? answer(o) : undefined) : local(o.t)),
    "local twice, then value at once": (o) => (o.n % 3 === 2 ? answer(o) : local(o.t)) };
  for (const [p, f] of Object.entries(P)) { vals = 0; again = 0; stay.clear(); const at = performance.now(); let s; try { s = session(main, input, f); } catch (e) { check(`${name}: ${p}`, false, String(e)); continue; }
    if (!shown.has(shape) && s.offers[0]) { shown.add(shape); console.log("     first offer", JSON.stringify(s.offers[0].row)); }
    given += vals; most = Math.max(most, s.deep); const need = p.includes("value") && s.offers.length > 2 && vals === 0 && !(shape === "four" && p.startsWith("local twice")); if (need) check(`${name}: ${p} gave no value`, false);
    check(`${name}: ${p}`, s.status === 0 && hex(s.out) === want, `status ${s.status}, ${s.offers.length} offers, ${vals} values, ${s.waits} waits, ${s.deep} open at once, ${again} old cells, ${s.mb.toFixed(0)} MB, ${(performance.now() - at).toFixed(0)} ms`); }
  if (d === 8) { check(`${name}: more than one offer was open`, most > 1, `${most}`); let r = "?"; try { const s = session(wrong, input, (o) => o.n === 0 ? answer(o) : local(o.t)); r = s.status === 0 && hex(s.out) === want ? "right" : `status ${s.status}, other bytes`; } catch (e) { r = String(e).slice(0, 80); } check(`${name}: a main whose collector forgets the slots is caught`, r !== "right", r); }
  vals = 0; const s = session(main, input, (o) => answer(o, 1)); if (vals) check(`${name}: wrong values are seen in the output`, hex(s.out) !== want, `${vals} values`);
}
console.log(`${given} values given`); console.log(bad ? `${bad} FAILED` : "ALL OK");
