import { compile, helper, local, plain, readFileSync, session, until, value } from "./helper.ts";
const D = import.meta.dir; const gen = readFileSync(process.env.WORK ?? `${D}/wbook.wasm`), book = readFileSync(`${D}/share.book`);
const input = new Uint8Array(Uint32Array.from([0,60,300,6,7]).buffer);
const t = (n: string, f: () => unknown) => { try { console.log(n, f()); } catch (e) { console.log(n, String((e as Error).stack).slice(0, 700)); } };
t("ordinary", () => { const p = plain(compile(gen, 0, book), input); return [p.status, p.out.length]; });
t("main local", () => { const s = session(compile(gen, 1, book), input, (o) => local(o.t)); return [s.status, s.out.length, s.offers.length, s.steps, s.offers.map(o=>o.row.length).slice(0,20)]; });
t("pair", () => { const h = helper(compile(gen, 3, book)); const s = session(compile(gen, 1, book), input, (o) => { const k = o.t % 9; const r = until(h, h.step([{ submit: [k, k, o.row] }]), k); return r ? value(o.t, r) : local(o.t); }); return [s.status, s.out.length, s.offers.length]; });
