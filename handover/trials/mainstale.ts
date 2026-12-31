import { bytes, compile, field, helper, plain, readFileSync, session, until } from "./helper.ts";
const D = import.meta.dir; const book = readFileSync(`${D}/keep.book`); const input = new Uint8Array(Uint32Array.from([10, 6, 7]).buffer);
for (const v of ["old", "new"]) for (const bad of [false, true]) { const g = readFileSync(`${D}/wbook_${v}.wasm`); const h = helper(compile(g, 3, book)); let n = 0;
  const s = session(compile(g, 1, book), input, (o) => { const k = o.t % 9; const r = until(h, h.step([{ submit: [k, k, o.row] }]), k)!; n++;
    const b = bytes(bad && n === 2 ? [[0, 16], [0, 8]] : r); return [7, ...field(o.t), 5, 1, 5, 0, ...field(b.length), ...b]; });
  console.log(v, bad ? "the second value can not be read, same cell" : "all values can be read, same cell", "| status", s.status, "| out", Buffer.from(s.out).toString("hex"), "| ordinary", Buffer.from(plain(compile(g, 0, book), input).out).toString("hex")); }
