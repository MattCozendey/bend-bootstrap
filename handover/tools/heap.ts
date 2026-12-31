// heap.ts FRONT.wasm COMMAND FILE.bend OUT.txt [MIN_MB]: the live heap of the front end after each full collection, split by constructor.
// Run it from the root of the repo, after  mkdir -p .cache; REACH=1 bun tools/compile.ts src/front.bend .cache/frontbook.bendtt  (the names).
// It puts a hook at the end of the function 17 of the runtime (Rt.major), reads the registers with save, and walks the live words from the roots.
// The highest "live" of the lines "full N" is the peak. A line comes for each full collection, a split only when more lives than before (GROW, 1.15).
// ROWS=n: lines of a split. SAVE=file: the short bytes of the result. CELLS=1: samples of the evaluation heap. A measuring tool, not for CI.
import { readFileSync, writeFileSync } from "node:fs";
import { getSources } from "../../src/Front/sources.ts";
const [frontP, cmd, file, out, minMb = "0"] = process.argv.slice(2);
const w = new Uint8Array(readFileSync(frontP!));
const leb = (b: Uint8Array, a: number): [number, number] => { let r = 0, m = 1; for (;;) { const x = b[a++]!; r += (x & 127) * m; m *= 128; if (x < 128) return [r, a]; } };
const enc = (n: number): number[] => (n < 128 ? [n] : [(n % 128) + 128, ...enc(Math.floor(n / 128))]);
const parts: { id: number; body: Uint8Array }[] = []; for (let p = 8; p < w.length;) { const [n, q] = leb(w, p + 1); parts.push({ id: w[p]!, body: w.subarray(q, q + n) }); p = q + n; }
const longer = (body: Uint8Array, more: number[]) => { const [n, a] = leb(body, 0); return Buffer.concat([Uint8Array.from(enc(n + 1)), body.subarray(a), Uint8Array.from(more)]); };
const types = leb(parts.find((p) => p.id === 1)!.body, 0)[0];
const patch = (body: Uint8Array) => { const [n, s] = leb(body, 0); let p = s; for (let i = 0; i < 17; i++) { const [l, q] = leb(body, p); p = q + l; } const [l, q] = leb(body, p); const code = body.subarray(q, q + l); const at = l - 9; // get 4, get 2, return_call 16, end, end
  if (code[at + 0] !== 0x20 && true) {} let k = code.length - 1; while (!(code[k] === 0x12 && code[k + 1] === 16)) k--; k -= 4; if (code[k] !== 0x20 || code[k + 1] !== 4) throw Error("patch place");
  const add = [0x20, 4, 0x42, ...sleb(2105344), 0x51, 0x04, 0x40, 0x20, 1, 0x41, 0, 0x11, ...enc(types), 1, 0x0b];
  const c2 = Buffer.concat([code.subarray(0, k), Uint8Array.from(add), code.subarray(k)]); return Buffer.concat([Uint8Array.from(enc(n)), body.subarray(s, p), Uint8Array.from(enc(c2.length)), c2, body.subarray(q + l)]); };
function sleb(n: number): number[] { const r: number[] = []; for (;;) { const b = n & 127; n >>= 7; if ((n === 0 && !(b & 64)) || (n === -1 && b & 64)) { r.push(b); return r; } r.push(b | 128); } }
const mod = Buffer.concat([w.subarray(0, 8), ...parts.flatMap(({ id, body }) => { const b = id === 1 ? longer(body, [0x60, 1, 0x7e, 0]) : id === 4 ? longer(body, [0x70, 0, 1]) : id === 7 ? longer(body, [4, ...Buffer.from("hook"), 1, 1]) : id === 10 ? patch(body) : body; return [Uint8Array.from([id, ...enc(b.length)]), b]; })]);
// names of labels
const hash = (s: string) => { let h = 2166136261; for (const b of Buffer.from(s)) h = Math.imul(h ^ b, 16777619) >>> 0; return (h ^ (h >>> 15)) >>> 0; };
const names = new Map<number, string>(); const nice = (s: string) => s.replace(/_2f_/g, "/").replace(/_3a_/g, ":").replace(/__/g, "_").replace(/^Front\//, "");
for (const m of readFileSync(".cache/frontbook.bendtt", "utf8").matchAll(/\.([A-Za-z_][A-Za-z0-9_.]*)/g)) { const k = 4194304 + (hash(m[1]!) & 4194303); if (!names.has(k)) names.set(k, nice(m[1]!)); }
names.set(64, "False"); names.set(65, "True"); names.set(7, "pair1"); names.set(8, "pair2"); names.set(6, "pair0"); names.set(10, "closure"); names.set(11, "thunk"); names.set(12, "frame");
const fnNames = new Map<number, string>(); { const b = parts.find((p) => p.id === 0)!.body; let [n, q] = leb(b, 0); q += n; [, q] = leb(b, q + 1); [n, q] = leb(b, q); for (let i = 0; i < n; i++) { const [f, a] = leb(b, q); const [l, c] = leb(b, a); fnNames.set(f, nice(Buffer.from(b.subarray(c, c + l)).toString())); q = c + l; } }
// regions: constructor suffix -> field names
const REG: Record<string, string[]> = JSON.parse(process.env.REG ?? "{}");
const regNames: string[] = ["-"]; const regId = (s: string) => { let i = regNames.indexOf(s); if (i < 0) i = regNames.push(s) - 1; return i; };
const regOf = new Map<number, number[]>(); for (const [k, n] of names) for (const [c, fs] of Object.entries(REG)) if (n === c) regOf.set(k, fs.map((f) => (f ? regId(f) : -1)));
const conK = 4194304 + (hash('Con') & 4194303);
const t0 = performance.now(); let count = 0, max = 0; const log: string[] = []; const say = (s: string) => { console.log(s); log.push(s); };
let inst: WebAssembly.Instance;
const hook = (nn: bigint) => { const ex = inst.exports as any; ex.save(8128); const buf = ex.memory.buffer as ArrayBuffer; const u = new Uint32Array(buf); const regs = Array.from({ length: 8 }, (_, i) => u[2032 + 2 * i]!);
  const tops = regs.filter((r) => r >= 2105344); const top = regs[+(process.env.TOP ?? 4)]!; const live = top - 2105344; count++;
  say(`full ${count} at ${((performance.now() - t0) / 1e3).toFixed(0)} s: live ${(live / 1e6).toFixed(1)} MB, memory ${(buf.byteLength / 1e6).toFixed(0)} MB, regs ${regs.join(" ")}`);
  if (live < +minMb! * 1e6 || (live < max * +(process.env.GROW ?? 1.15))) { writeFileSync(out!, log.join("\n")); return; } max = live; const t = performance.now();
  const base = 2105344 >>> 2; const seen = new Uint8Array((live >>> 3) + 2); let sa = new Uint32Array(1 << 22), sr = new Uint32Array(1 << 22), sp = 0; const grow = () => { const a = new Uint32Array(sa.length * 2); a.set(sa); sa = a; const b = new Uint32Array(sr.length * 2); b.set(sr); sr = b; };
  // key: region * 2^? + own; count words
  const stat = new Map<string, [number, number]>(); const memo = new Map<number, [number, number]>(); let total = 0; const kindIds: (string)[] = []; const idOf = new Map<string, number>(); const kid = (s: string) => { let i = idOf.get(s); if (i === undefined) { i = kindIds.push(s) - 1; idOf.set(s, i); } return i; };
  const acc: Float64Array[] = []; const cnt: Float64Array[] = []; const bump = (r: number, k: number, words: number) => { (acc[r] ??= new Float64Array(200000))[k]! += words; (cnt[r] ??= new Float64Array(200000))[k]! += 1; total += words; };
  const kname = new Map<number, number>(); const kn = (kind: number) => { let i = kname.get(kind); if (i === undefined) { i = kid(names.get(kind) ?? "kind" + kind); kname.set(kind, i); } return i; };
  const listOf = new Map<number, number>();
  const L = (n: string) => { for (const [k, v] of names) if (v === n) return k; return -1; }; const kNames = L("Text/impl:Names"), kItem = L("Emit/state:Item"), kItem2 = L("Emit/solve:Own.item"), kDef = L("Emit/pack:Def"), kKeyed = L("Text/impl:Keyed"), kCtr = L("Term/impl:Ctr"), kArg = L("Term/impl:Arg"); const heaps: number[] = []; const kHeap = L("Eval/heap:Heap"); let namesAt = 0, defNow = 0; const items: number[] = [], keys: number[] = []; const chains: [number, number, number][] = []; const inCh = new Uint8Array((live >>> 3) + 2);
  // stack entry: address of the slot (u32 index), region | tag<<8 (tag: list id + 1 when from Con tail)
  const push = (slot: number, r: number, tag: number) => { if (sp === sa.length) grow(); sa[sp] = slot; sr[sp++] = r | (tag << 8); };
  for (let i = Number(nn) - 1; i >= 0; i--) push(base + 2 * i, 0, 0); seen.fill(1, 0, Number(nn)); total += Number(nn);
  while (sp) { sp--; const slot = sa[sp]!; const r = sr[sp]! & 255, tag = sr[sp]! >>> 8; const lo = u[slot]!, hi = u[slot + 1]!; if (!(hi & 32) || hi >>> 31) continue; const kind = hi >>> 7; if (kind >= 16777216) continue; const c = (lo - 2105344) >>> 3; if (lo < 2105344 || lo >= top) continue; if (seen[c]) continue; seen[c] = 1; const a = lo >>> 2;
    let n = hi & 15, from = 0; let own: number; if (kind === 10 || kind === 11 || kind === 12) { n = u[a + 1]! >>> 13; from = 1; const nm = (names.get(kind) ?? "?") + " " + (process.env.FN ? fnNames.get(u[a]!) ?? u[a] : ""); own = kid(nm); } else if (kind === 9 || kind === conK) { own = tag ? tag - 1 : kid("list of " + (() => { const h = u[a + 1]!; const kk = h >>> 7; return h & 32 && kk >= 64 ? names.get(kk) ?? kk : kk === 17 ? "U32" : kk === 26 ? "byte" : kk === 9 ? "list" : "kind" + kk; })()); } else own = kn(kind);
    if (kind === kNames) namesAt = a; if (kind === kHeap) heaps.push(a); if (kind === kItem2) defNow = u[a]!; if (kind === kItem && items.length < 100) items.push(u[a + 2]!); if (kind === kDef) defNow = u[a]!;
    if (kind === kKeyed) { let c2 = 0, q = a; for (let l = u[q]!, h = u[q + 1]!; h & 32; l = u[q + 2 * ((h2) - 1)]!, h = u[q + 2 * (h2 - 1) + 1]!) { q = l >>> 2; var h2 = h & 15; c2++; } keys.push(c2); }
    if (kind === kCtr && !inCh[c]) { let len = 0, q = a; for (;;) { const xl = u[q + 2]!, xh = u[q + 3]!; if (!(xh & 32) || xh >>> 7 !== kArg) break; const y = xl >>> 2; const el = u[y]!, eh = u[y + 1]!; if (!(eh & 32) || eh >>> 7 !== kCtr || u[(el >>> 2)] !== u[a]) break; len++; const ci = (el - 2105344) >>> 3; if (inCh[ci]) break; inCh[ci] = 1; q = el >>> 2; } if (len > 200) chains.push([defNow, len, r]); }
    bump(r, own, n); const fs = regOf.get(kind);
    for (let i = n - 1; i >= from; i--) push(a + 2 * i, fs && (fs[i] ?? -1) >= 0 ? fs[i]! : r, (kind === 9 || kind === conK) && i === 1 ? own + 1 : 0); }
  say(`  traced ${(total * 8 / 1e6).toFixed(1)} MB in ${((performance.now() - t) / 1e3).toFixed(1)} s`);
  const rows: [number, string, number][] = []; acc.forEach((x, r) => { const s = x.reduce((p, q) => p + q, 0); say(`  region ${regNames[r]}: ${(s * 8 / 1e6).toFixed(1)} MB`); x.forEach((v, k) => { if (v) rows.push([v, `${regNames[r]} | ${kindIds[k]}`, cnt[r]![k]!]); }); });
  // names, chains
  const get = (p: number, i: number) => [u[p + 2 * i]!, u[p + 2 * i + 1]!] as const; const nameOf = (k: number): string => { if (!namesAt) return "" + k; let [lo, hi] = get(namesAt, 1); let i = k; for (;;) { if (!(hi & 32) || (hi & 15) !== 3) return "?" + k; const p = lo >>> 2; if (i === 0) { const [l2, h2] = get(p, 0); if (!(h2 & 32)) return "??" + k; let [a, b] = get(l2 >>> 2, 0); let s = ""; for (let q = 0; b & 32 && q < 60; q++) { const y = a >>> 2; const z = b & 15; if (z === 3) { s = Buffer.from(new Uint8Array(new Uint32Array([u[y]!, u[y + 2]!]).buffer)).toString() + s; [a, b] = get(y, 2); } else { s = String.fromCharCode(u[y]! & 255) + s; [a, b] = get(y, 1); } } return s; } const q = i - 1; [lo, hi] = get(p, q & 1 ? 2 : 1); i = q >>> 1; } };
  const by = new Map<string, [number, number, number]>(); for (const [o, len, r] of chains) { const n = nameOf(o & 0x3fffffff); const e = by.get(n + "|" + regNames[r]) ?? [0, 0, 0]; e[0] += len; e[1]++; e[2] = Math.max(e[2], len); by.set(n + "|" + regNames[r], e); }
  say("  unary: " + chains.length + " chains, " + chains.reduce((s, c) => s + c[1], 0) + " numbers"); for (const [n, e] of [...by].sort((a, b) => b[1][0] - a[1][0]).slice(0, 40)) say(`      ${e[0]} in ${e[1]} chains, longest ${e[2]}: ${n}`);
  say("  going out: " + items.slice(0, 30).map(nameOf).join(" < ")); keys.sort((a, b) => b - a); say("  keys: " + keys.length + ", 8-byte cells " + keys.reduce((a, b) => a + b, 0) + ", longest " + keys.slice(0, 12).join(" ") + ", 100th " + keys[99] + ", 1000th " + keys[999]);
  if (process.env.CELLS) { const hs = heaps.sort((a, b) => u[b + 2]! - u[a + 2]!); if (hs.length) { const H = hs[0]!; const N = u[H + 2]!; say(`  heap: ${N} cells, ${hs.length} heaps`);
    const cell = (i: number): number => { let lo = u[H]!, hi = u[H + 1]!; for (;;) { if (!(hi & 32) || (hi & 15) !== 3) return 0; const p = lo >>> 2; if (i === 0) { const l2 = u[p]!, h2 = u[p + 1]!; if (!(h2 & 32)) return 0; return l2 >>> 2; } const q = i - 1; const f = q & 1 ? 2 : 1; lo = u[p + 2 * f]!; hi = u[p + 2 * f + 1]!; i = q >>> 1; } };
    const pr = (lo: number, hi: number, d: number): string => { const kd = hi >>> 7; const nm = (names.get(kd) ?? "k" + kd).replace("Term/impl:", ""); if (!(hi & 32)) return kd === 17 ? nameOf(lo).slice(-40) + "#" + lo : nm; if (d === 0) return ".."; const p = lo >>> 2; if (nm === "Adr") { const c = cell(u[p]!); return "@" + (c ? pr(u[c]!, u[c + 1]!, d - 1) : "?"); } const n = hi & 15; let s = nm + "{"; for (let i = 0; i < n; i++) s += (i ? ", " : "") + pr(u[p + 2 * i]!, u[p + 2 * i + 1]!, d - 1); return s + "}"; };
    for (const f of [0.001, 0.1, 0.3, 0.5, 0.7, 0.9, 0.99, 0.999]) { const i = Math.floor(N * f); const c = cell(i); say(`   [${i}] ${c ? pr(u[c]!, u[c + 1]!, +(process.env.DEPTH ?? 6)).slice(0, 700) : "-"}`); } } }
  rows.sort((a, b) => b[0] - a[0]); for (const [v, n, c] of rows.slice(0, +(process.env.ROWS ?? 40))) say(`    ${(v * 8 / 1e6).toFixed(1)} MB  ${c} cells  ${n}`); writeFileSync(out!, log.join("\n")); };
// helper module: imports f, exports it
const helper = new WebAssembly.Instance(new WebAssembly.Module(Uint8Array.from([0, 97, 115, 109, 1, 0, 0, 0, 1, 5, 1, 0x60, 1, 0x7e, 0, 2, 7, 1, 1, 109, 1, 102, 0, 0, 7, 5, 1, 1, 102, 0, 0])), { m: { f: hook } });
inst = new WebAssembly.Instance(new WebAssembly.Module(mod), {}); const { memory, alloc, run, hook: tab } = inst.exports as any; tab.set(0, helper.exports.f);
const input = getSources(cmd as any, file!); say(`input ${(input.length / 1e6).toFixed(1)} MB`); const at = alloc(input.length) >>> 0; new Uint8Array(memory.buffer).set(input, at);
const st = run(at, input.length); const v = new DataView(memory.buffer); { const o = new Uint8Array(memory.buffer, v.getUint32(0, true), Math.min(300, v.getUint32(4, true))); const t = Buffer.from(o).toString("latin1"); if (t.startsWith("Error")) say(t); if (process.env.SAVE) writeFileSync(process.env.SAVE, new Uint8Array(memory.buffer, v.getUint32(0, true), v.getUint32(4, true))); } say(`status ${st}, ${((performance.now() - t0) / 1e3).toFixed(1)} s, output ${v.getUint32(4, true)} bytes, memory ${(memory.buffer.byteLength / 1e6).toFixed(0)} MB, sha ${new Bun.CryptoHasher("sha256").update(new Uint8Array(memory.buffer, v.getUint32(0, true), v.getUint32(4, true))).digest("hex").slice(0, 16)}`); writeFileSync(out!, log.join("\n"));
