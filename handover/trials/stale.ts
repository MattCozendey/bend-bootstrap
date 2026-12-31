import { bytes, compile, field, helper, local, readFileSync, session, until, type Row } from "./helper.ts";
const D = import.meta.dir; const gen = readFileSync(`${D}/wbook.wasm`);
const put = (t: number, root: number, ss: { cell: number; kids: number[]; row: Row }[]) => [3, ...field(t), ...field(root), ...field(ss.length), ...ss.flatMap((s) => { const b = bytes(s.row); return [...field(s.cell), ...field(s.kids.length), ...s.kids.flatMap(field), ...field(b.length), ...b]; })];
const u32 = (...x: number[]) => new Uint8Array(Uint32Array.from(x).buffer);
const book = readFileSync(`${D}/${process.argv[2] ?? "keep"}.book`); const main = compile(gen, 1, book), work = compile(gen, 3, book);
const offers = session(main, u32(8, 8, 7), (o: any) => local(o.t)).offers.map((o: any) => o.row as Row);
const base = offers.find((r: Row) => r.length < 3000)!; console.log("offer", JSON.stringify(base));
const h0 = helper(work); h0.work.add(1); console.log("value of the first call", JSON.stringify(until(h0, h0.raw(put(1, 5, [{ cell: 5, kids: [], row: base }])), 1)));
// each word in turn is a function name (tag 11, no captures) / a flat array: well formed, not readable
for (const [what, w] of [["function", [0, 10]], ["flat array", [0, 16]]] as [string, number[]][]) for (let j = 1; j < Math.min(base.length, 5); j++) {
  const h = helper(work); h.work.add(1); until(h, h.raw(put(1, 5, [{ cell: 5, kids: [], row: base }])), 1);
  h.work.add(2); const row = base.map((x, i) => i === j ? w : x);
  let r; try { r = JSON.stringify(until(h, h.raw(put(2, 5, [{ cell: 5, kids: [], row }])), 2)); } catch (e) { r = String(e); }
  const f = helper(work); f.work.add(2); let q; try { q = JSON.stringify(until(f, f.raw(put(2, 5, [{ cell: 5, kids: [], row }])), 2)); } catch (e) { q = String(e); }
  console.log(what, "at", j, "| after the first call:", r, "| alone:", q); }
