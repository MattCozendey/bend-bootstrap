// any book: main with the helper, against its ordinary program. Values that can not go over must come back as "none"
import { basename } from "node:path";
import { compile, helper, local, plain, readFileSync, session, until, value, type Row } from "./helper.ts";
const D = import.meta.dir; const gen = readFileSync(process.env.WORK ?? `${D}/wbook.wasm`);
const [file, ...inputs] = process.argv.slice(2); const book = readFileSync(file!);
const main = compile(process.env.MAIN ? readFileSync(process.env.MAIN) : gen, 1, book), work = compile(gen, 3, book), one = compile(gen, 0, book);
const hex = (b: Uint8Array) => Buffer.from(b).toString("hex"); let bad = 0;
for (const i of inputs) { const input = i.startsWith("@") ? new Uint8Array(readFileSync(i.slice(1))) : new Uint8Array(Uint32Array.from(i.split(",").map(Number)).buffer);
  const p = plain(one, input), want = hex(p.out); const h = helper(work); const n = { vals: 0, none: 0, most: 0, offer: 0, kids: 0 }; const at = performance.now(); const tags = new Set<number>();
  try { const s = session(main, input, (o) => { n.offer = Math.max(n.offer, o.row.length); const t = o.t % 9; const r: Row | undefined = until(h, h.step([{ submit: [t, t, o.row] }]), t); if (!r) { n.none++; return local(o.t); } n.vals++; n.most = Math.max(n.most, r.length); r.forEach((w) => tags.add(w[1]! & 255)); return value(o.t, r); });
    const ok = s.status === p.status && hex(s.out) === want; if (!ok) bad++;
    console.log(ok ? "ok  " : "FAIL", basename(file!), i, `status ${s.status}, out ${want.slice(0, 16)}, ${s.offers.length} offers of at most ${n.offer} words, ${n.vals} values of at most ${n.most} words (tags ${[...tags].sort((a, b) => a - b)}), ${n.none} none, ${h.all.steps} steps, ${h.mb()} MB, ${(performance.now() - at).toFixed(0)} ms`);
  } catch (e) { bad++; console.log("FAIL", i, String(e).slice(0, 200)); } }
console.log(bad ? `${bad} FAILED` : "ALL OK");
