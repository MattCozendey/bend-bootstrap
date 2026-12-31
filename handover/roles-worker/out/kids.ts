// calls whose block is cut into parents and children at random, cells that stay for later rows, and blocks that can not be read
import { bytes, compile, field, getWorkCase, helper, local, readFileSync, session, until, type Row } from "./helper.ts";
const D = import.meta.dir; const gen = readFileSync(process.env.WORK ?? `${D}/wbook.wasm`), genMain = process.env.MAIN ? readFileSync(process.env.MAIN) : gen;
const lanes = D; const mode = Number(process.env.MODE ?? 3);
let bad = 0; const check = (what: string, ok: boolean, note = "") => { if (!ok) bad++; console.log(ok ? "ok  " : "FAIL", what, note); };
let seed = 11; const rnd = (n: number) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return (seed >>> 8) % n; };
// how many values a word takes
const takes = ([, hi]: number[]) => { const t = hi! & 255, n = hi! >>> 8; return t >= 3 && t <= 5 || t === 13 ? 2 : t === 6 || t === 10 || t === 11 || t === 15 ? n : 0; };
type Tree = { w: number[]; kids: Tree[] };
const tree = (ws: Row): Tree => { const s: Tree[] = []; for (const w of ws) { const n = takes(w); const kids = n ? s.splice(s.length - n, n) : []; s.push({ w, kids }); } if (s.length !== 1) throw new Error("not one value"); return s[0]!; };
type Slice = { cell: number; kids: number[]; row: Row };
// one block for the tree, and blocks for some of the trees below
const cut = (t: Tree, cells: { n: number }, out: Slice[], p: number): number => { const kids: number[] = []; const row: Row = [];
  const go = (u: Tree, top: boolean): void => { if (!top && u.w[1] !== 18 && rnd(100) < p) { const c = cut(u, cells, out, p); let i = kids.indexOf(c); if (i < 0) { i = kids.length; kids.push(c); } row.push([i, 17]); return; } u.kids.forEach((k) => go(k, false)); row.push(u.w); };
  go(t, true); const cell = cells.n++; out.push({ cell, kids, row }); return cell; };
const put = (t: number, root: number, ss: Slice[]) => [3, ...field(t), ...field(root), ...field(ss.length), ...ss.flatMap((s) => { const b = bytes(s.row); return [...field(s.cell), ...field(s.kids.length), ...s.kids.flatMap(field), ...field(b.length), ...b]; })];
const evict = (cs: number[]) => [9, ...field(cs.length), ...cs.flatMap(field)];
const from = (file: string, inputs: Uint8Array[]) => { const book = readFileSync(`${lanes}/${file}.book`); const main = compile(genMain, 1, book); return { work: compile(gen, mode, book), offers: inputs.flatMap((i) => session(main, i, (o) => local(o.t)).offers.map((o) => o.row)) }; };
const u32 = (...x: number[]) => new Uint8Array(Uint32Array.from(x).buffer);
for (const [file, inputs] of [["work", (["even", "pair", "argument"] as const).map((s, i) => getWorkCase(s, 6, 300, 7 + i).input as Uint8Array)], ["keep", [u32(8, 8, 7), u32(6, 20, 9)]], ["share", [u32(0, 60, 300, 6, 7)]]] as const) {
  const { work, offers } = from(file, [...inputs]); const small = offers.filter((r) => r.length < 3000).slice(0, 40); if (!small.length) { check(`${file}: offers`, false, `${offers.length}`); continue; }
  const one = helper(work); const want = small.map((r) => JSON.stringify(until(one, one.step([{ submit: [1, 1, r] }]), 1)));
  let wrong = 0, blocks = 0, most = 0, ran = 0; const h = helper(work); h.work.clear();
  for (let i = 0; i < 300; i++) { const k = rnd(small.length); const ss: Slice[] = []; const cells = { n: rnd(20) }; const root = cut(tree(small[k]!), cells, ss, [5, 20, 60, 100][rnd(4)]!); blocks += ss.length; most = Math.max(most, ss.length); if (cells.n > 4000) continue; ran++;
    // some blocks come in an earlier row, and the call can come twice from the same cell
    const at = rnd(ss.length + 1); const early = ss.slice(0, at); const twice = rnd(3) === 0; const t = rnd(50);
    if (early.length) { h.work.add(60); const c = early.at(-1)!; const r = h.raw([...put(60, c.cell, early), 4, 60]); h.work.delete(60); if (r.status !== 3 || r.answers.length) { wrong++; break; } }
    h.work.add(t); const got = until(h, h.raw(put(t, root, ss.slice(at))), t); if (JSON.stringify(got) !== want[k]) wrong++;
    if (twice) { h.work.add(t + 1); const g = until(h, h.raw(put(t + 1, root, [])), t + 1); if (JSON.stringify(g) !== want[k]) wrong++; }
    h.raw(evict(ss.map((s) => s.cell))); }
  check(`${file}: calls cut into blocks`, wrong === 0 && ran > 100, `${ran} calls, ${blocks} blocks, at most ${most} in a call, ${wrong} wrong, ${want.filter((w) => w === undefined).length} of ${want.length} without a value`);
  // what can not be read, between two calls that can
  const base = small[0]!; const name: Row = [...base.slice(0, -1), [123, base.at(-1)![1]!]]; const label: Row = base.map((w, j) => j === 0 ? [123, 6] : w);
  for (const [what, ss] of [["a name that nobody has", [{ cell: 9, kids: [], row: name }]], ["a label that nobody has", [{ cell: 9, kids: [], row: label }]], ["a child that is not there", [{ cell: 9, kids: [77], row: base }]]] as [string, Slice[]][]) {
    const g = helper(work); [1, 2, 3].forEach((t) => g.work.add(t)); const got = new Map<number, string | undefined>(); let r = g.raw([...put(1, 5, [{ cell: 5, kids: [], row: base }]), ...put(2, 9, ss), ...put(3, 5, [])]);
    for (let i = 0; i < 1000 && r.status === 3; i++) { r.answers.forEach((a) => got.set(a.t, JSON.stringify(a.row))); if (!g.work.size) break; r = g.raw([]); }
    check(`${file}: ${what}`, r.status === 3 && got.size === 3 && got.get(1) === want[0] && got.get(3) === want[0] && got.get(2) === undefined, `status ${r.status}, answers for ${[...got.keys()]}`); }
  { const g = helper(work); g.work.add(1); const r = g.raw(put(4096, 5, [{ cell: 5, kids: [], row: base }])); check(`${file}: a ticket past the table`, r.status === 2, `status ${r.status}`); const f = helper(work); f.work.add(4095); const v = until(f, f.raw(put(4095, 4095, [{ cell: 4095, kids: [], row: base }])), 4095); check(`${file}: the last ticket and cell`, JSON.stringify(v) === want[0]); }
}
console.log(bad ? `${bad} FAILED` : "ALL OK");
