// trial.ts MODE FIRST COUNT: random roles under the compiled coordinator, then the same talk through nest.bend
import { readFileSync } from "node:fs";
import { getSession, getStop } from "../../src/Session/host.ts";
import { getFieldBytes, getFields } from "../../src/Targets/Pair/Model/fields.ts";
import { getOutcome } from "../../src/Targets/Pair/Model/raw.ts";
import type { Bytes, End, Machine } from "../../src/Targets/Pair/Model/machine.ts";

const [mode = "all", first = "1", count = "100"] = process.argv.slice(2);
const ENDED = !mode.includes("noended"), ASK = !mode.includes("noask"), DIE = mode.includes("die"), V = process.env.V === "1";
const STEPS = Number(process.env.STEPS ?? 14);
const coord = new WebAssembly.Module(readFileSync(process.env.COORD ?? ".cache/coord.wasm")), nest = new WebAssembly.Module(readFileSync(process.env.NEST ?? ".cache/trial/nest3.wasm"));
const f = getFieldBytes;
const cat = (...bs: Uint8Array[]): Bytes => new Uint8Array(Buffer.concat(bs));
const sized = (b: Uint8Array) => cat(f([b.length]), b);
const hex = (b: Uint8Array) => Buffer.from(b).toString("hex");
const getRandom = (seed: number) => { let s = (seed * 2654435761) >>> 0 || 1; return () => { s ^= s << 13; s >>>= 0; s ^= s >>> 17; s ^= s << 5; s >>>= 0; return s / 2 ** 32; }; };

class Read { at = 0; constructor(readonly b: Uint8Array) {}
  num() { let n = 0, u = 1; for (;;) { const x = this.b[this.at++]; if (x === undefined) throw Error("short"); n += (x % 128) * u; if (x < 128) return n; u *= 128; } }
  bytes() { const n = this.num(); this.at += n; if (this.at > this.b.length) throw Error("short"); return this.b.slice(this.at - n, this.at); }
  list() { return Array.from({ length: this.num() }, () => this.num()); } }

const parseRow = (row: Uint8Array) => { const r = new Read(row), out: any[] = [];
  const handle = () => ({ root: r.num(), slices: Array.from({ length: r.num() }, () => ({ cell: r.num(), kids: r.list(), body: r.bytes() })) });
  for (;;) { const k = r.num();
    if (k === 0) { if (r.at !== row.length) throw Error("row goes on"); return out; }
    if (k === 1 || k === 2) out.push({ k: k === 1 ? "begin" : "response", b: r.bytes() });
    else if (k === 3 || k === 7) out.push({ k: k === 3 ? "submit" : "value", t: r.num(), h: handle() });
    else if (k === 4 || k === 6) out.push({ k: k === 4 ? "cancel" : "local", t: r.num() });
    else if (k === 9) out.push({ k: "evict", cells: r.list() });
    else throw Error(`command ${k}`); } };
const showRow = (row: Uint8Array) => parseRow(row).map((c) => c.k + (c.t !== undefined ? " " + c.t : "") + (c.h ? `@${c.h.root}[${c.h.slices.map((s: any) => s.cell).join()}]` : "") + (c.cells ? " " + c.cells.join() : "")).join("; ") || "-";

type Ev = { e: "run"; s: number; row: Bytes } | { e: "take"; s: number; end: End; forks: number; mem: [number, Bytes][]; text: string } | { e: "ended" | "until" | "offer"; yes: boolean } | { e: "ask"; b: Bytes; r: Bytes | undefined };

const run = (seed: number) => {
  const rnd = getRandom(seed), pick = (n: number) => Math.floor(rnd() * n), evs: Ev[] = [], faults: string[] = [];
  const kinds: string[] = [];
  const role = (s: number): Machine => {
    const cells = new Set<number>(), keys = new Set<number>(), open = new Map<number, number | undefined>(), work = new Set<number>();
    let wait: "begin" | "response" | number[] | undefined = s === 0 ? "begin" : undefined, top = 8, steps = 0, asks = 0, over: { end: End; mem: [number, Bytes][]; forks: number; text: string } | undefined;
    const store = new Map<number, Bytes>();
    const hear = (row: Uint8Array) => {
      const land = (h: any) => { for (const x of h.slices) { x.kids.forEach((k: number) => { if (!cells.has(k)) faults.push(`role ${s}: kid ${k} is no cell`); }); cells.add(x.cell); } if (!cells.has(h.root)) faults.push(`role ${s}: root ${h.root}`); };
      for (const c of parseRow(row)) {
        if (c.k === "begin" || c.k === "response") { if (wait !== c.k) faults.push(`role ${s}: ${c.k}`); wait = undefined; }
        else if (c.k === "submit") { land(c.h); if (s === 0 || work.has(c.t)) faults.push(`role ${s}: submit ${c.t}`); work.add(c.t); wait = undefined; }
        else if (c.k === "value" || c.k === "local") { if (c.h) land(c.h); if (!open.delete(c.t)) faults.push(`role ${s}: ${c.k} ${c.t}`); }
        else if (c.k === "cancel") { if (!work.delete(c.t)) faults.push(`role ${s}: cancel ${c.t}`); for (const [t, p] of [...open]) if (p === c.t) open.delete(t); }
        else if (c.k === "evict") c.cells.forEach((k: number) => { if (!cells.delete(k)) faults.push(`role ${s}: evict ${k}`); }); }
      if (wait === "begin" || wait === "response" || (Array.isArray(wait) && wait.every((t) => open.has(t)))) faults.push(`role ${s}: the row does not end its wait`);
      wait = undefined; };
    const say = () => {
      steps += 1; const mem: [number, Bytes][] = [], entries: Bytes[] = [], notes: number[] = [], used = new Set<number>(), text: string[] = []; let forks = 0;
      const put = (n: number): number => { const b = Uint8Array.from({ length: n }, () => pick(256)); const a = top; top += n + pick(3); store.set(a, b); mem.push([a, b]); return a; };
      const block = (): number => { if (keys.size > 0 && rnd() < 0.3) { const k = [...keys][pick(keys.size)]!; used.add(k); return k; }
        const k = rnd() < 0.15 && keys.size > 0 ? [...keys][pick(keys.size)]! : (() => { let i = 0; while (keys.has(i)) i++; return i; })();
        const kids = [...keys].filter(() => rnd() < 0.25).slice(0, 3); const n = 1 + pick(12), a = put(n); entries.push(cat(f([a, n]), sized(f([k, kids.length, ...kids])))); keys.add(k); used.add(k); return k; };
      if (s === 0 && steps > STEPS + pick(6)) { over = { end: { kind: "halt", bytes: Uint8Array.from([seed % 256]) }, mem, forks, text: "halt" }; return; }
      if (DIE && s === 1 && rnd() < 0.05) { over = { end: { kind: "out_of_memory" }, mem, forks, text: "dies" }; return; }
      for (const t of [...open.keys()]) if (rnd() < 0.12) { open.delete(t); notes.push(6, t); text.push(`drop ${t}`); }
      const fork = (p: number | undefined) => { let t = 0; while (open.has(t)) t++; const at = block(); open.set(t, p); forks++; notes.push(...(p === undefined ? [2, t, at] : [9, t, at, p])); text.push(`fork ${t}${p === undefined ? "" : " under " + p}`); };
      if (s === 0) for (let i = pick(4); i > 0; i--) fork(undefined);
      else for (const w of [...work]) { if (rnd() < 0.2) fork(w); if (rnd() < 0.55) { work.delete(w); if (rnd() < 0.8) { notes.push(4, w, block()); text.push(`ready ${w}`); } else { notes.push(5, w); text.push(`none ${w}`); } for (const [t, p] of [...open]) if (p === w) open.delete(t); } }
      for (const k of [...keys]) if (!used.has(k) && rnd() < 0.2) { keys.delete(k); entries.push(cat(f([0, 0]), sized(f([k])))); }
      let head: number[];
      if (s === 0 && ASK && asks < 4 && rnd() < 0.2) { asks++; const n = 1 + pick(5), a = put(n); entries.unshift(cat(f([a, n]), f([0]))); head = [0]; wait = "response"; text.push("ask"); }
      else if (open.size > 0 && rnd() < 0.6) { const ts = rnd() < 0.3 ? [] : [...open.keys()].filter(() => rnd() < 0.6); wait = ts.length ? ts : [...open.keys()]; head = [3, ts.length, ...ts]; text.push(`wait ${ts}`); }
      else { head = [7]; text.push("go"); }
      over = { end: { kind: "reply", bytes: cat(sized(f([...head, ...notes])), ...entries) }, mem, forks, text: text.join(", ") }; };
    return { isOpen: () => true, stop: () => {},
      step: (parts) => { const row = cat(...parts); evs.push({ e: "run", s, row }); hear(row); say(); },
      isDone: () => { const kind = kinds.shift() as "ended" | "until"; const yes = kind === "ended" && !ENDED ? false : rnd() < 0.5; evs.push({ e: kind, yes }); return yes; },
      collect: () => { evs.push({ e: "take", s, ...over! }); return over!.end; },
      read: (sites) => sites.map(({ at, size }) => { const b = store.get(at); if (b?.length !== size) throw Error("read"); return b; }) }; };
  const session = getSession(coord); let got: ReturnType<typeof getStop>;
  const machine: Machine = { isOpen: () => true, stop: () => {}, isDone: () => true, read: () => undefined,
    step: (parts) => { got = getStop(session, cat(...parts)); },
    collect: () => { if (!got.isEnd) { const ns = getFields(got.bytes)!; const SZ = [1, 1, 3, 1, 1, 3, 1, 1, 3, 0, 1, 1, 3]; for (let i = 0; i < ns.length; i += 1 + SZ[ns[i]!]!) if (ns[i] === 11 || ns[i] === 12) kinds.push(ns[i] === 11 ? "ended" : "until"); }
      return { kind: got.isEnd ? "halt" : "reply", bytes: got.bytes }; } };
  let fell = "";
  const out = getOutcome({ coordinator: () => machine, roles: [() => role(0), () => role(1)], ordinary: () => { fell = "ordinary"; return { ...machine, step: () => {}, collect: () => ({ kind: "trap" }) }; }, input: Uint8Array.from([1, 2, 3]),
    ask: (q) => { const r = Uint8Array.from({ length: 1 + pick(4) }, () => pick(256)); evs.push({ e: "ask", b: new Uint8Array(q), r }); return r; }, choose: () => { const yes = rnd() < 0.8; evs.push({ e: "offer", yes }); return yes; } });
  return { evs, out, faults, fell };
};

const replay = (evs: readonly Ev[]) => {
  const q = { runs: [0, 1].map((s) => evs.filter((e) => e.e === "run" && e.s === s) as any[]), takes: [0, 1].map((s) => evs.filter((e) => e.e === "take" && e.s === s) as any[]),
    until: evs.filter((e) => e.e === "until") as any[], offer: evs.filter((e) => e.e === "offer") as any[], ask: evs.filter((e) => e.e === "ask") as any[], ended: evs.filter((e) => e.e === "ended") as any[] };
  const session = getSession(nest); const log: string[] = [];
  let st = { kind: 0, runs: [0, 0], act: [3, 3], dead: 0, rows: [new Uint8Array(), new Uint8Array()] as Uint8Array[], tell: new Uint8Array() as Uint8Array };
  let row: Uint8Array = cat(f([1]), sized(Uint8Array.from([1, 2, 3])), f([0])), took: number | undefined, isFirst = true;
  for (let n = 0; n < 5000; n++) {
    const ones: number[] = [], sims: Bytes[] = [0, 1].map(() => f([0, 0, 0])); let all = 0; const taken = new Set<number>(), texts: string[] = [];
    const add = (who: number, take: number | undefined): string | undefined => {
      const t = take === undefined ? undefined : q.takes[take]!.shift();
      if (take !== undefined && !t) return `nest takes ${take}, the coordinator does not`;
      if (take !== undefined) taken.add(take);
      const places = take === 0 && t.forks > 0 && !st.dead && t.end.kind === "reply" ? (q.offer.shift()?.yes ? t.forks : 0) : 0;
      ones.push(who); all += places;
      if (take !== undefined) sims[take] = cat(f([t.end.kind !== "reply" ? 1 : 0]), sized("bytes" in t.end ? t.end.bytes : new Uint8Array()), f([t.mem.length]), ...t.mem.map(([a, b]: any) => cat(f([a]), sized(b))));
      texts.push(take === undefined ? "wake" : `take ${take} (${t.text})`);
      if (take === 0 && st.runs[1] && t.end.kind === "reply" && q.ended.shift()?.yes) return add(1, 1);
    };
    const isAnswer = !isFirst && row.length > 1; let bad: string | undefined;
    if (isFirst || isAnswer) texts.push(isFirst ? "begin" : "response");
    else if (st.runs[0]) bad = add(0, 0);
    else if (st.runs[1]) { const u = q.until.shift(); if (!u) return { bad: "nest waits for the helper, the coordinator did not", log }; const who = u.yes ? 1 : 0; bad = add(who, st.act[who] === 1 ? 1 : undefined); }
    else bad = add(0, undefined);
    if (bad) return { bad, log };
    const input = cat(sized(row), f([all, ones.length, ...ones]), ...sims);
    const before = st.runs.map((r, s) => (taken.has(s) ? 0 : r));
    const r = new Read(getStop(session, input).bytes); const kind = r.num();
    if (kind === 3) return { bad: "nest: no meaning", log };
    st = { kind, runs: [r.num(), r.num()], act: [r.num(), r.num()], dead: r.num(), rows: [r.bytes(), r.bytes()], tell: r.bytes() };
    log.push(`nest: ${texts.join(" + ")}`);
    if (kind !== 0) return { bad: undefined, log, left: [...q.runs[0]!, ...q.runs[1]!].length };
    for (const s of [1, 0]) if (st.runs[s] && !before[s]) { const e = q.runs[s]!.shift(); log.push(`   nest starts ${s}: ${showRow(st.rows[s]!)}`);
      if (!e) return { bad: `nest starts ${s}, the coordinator does not`, log };
      if (hex(e.row) !== hex(st.rows[s]!)) return { bad: `the rows of ${s} differ. The coordinator: ${showRow(e.row)}`, log }; }
    const tell = new Read(st.tell); const head = new Read(tell.bytes()); isFirst = false;
    if (head.num() === 0) { const size = (tell.num(), tell.num()); const a = q.ask.shift(); if (!a || a.b.length !== size) return { bad: "the requests differ", log }; row = cat(f([2]), sized(a.r), f([0])); }
    else row = f([0]);
  }
  return { bad: "no end", log };
};

const sum = new Map<string, number>(); let best: any; const seen = { takes: 0, runs: 0, asks: 0, max: 0 };
for (let seed = Number(first), n = Number(count); n > 0; n--, seed++) {
  const { evs, out, faults, fell } = run(seed);
  const add = (k: string) => sum.set(k, (sum.get(k) ?? 0) + 1);
  seen.takes += evs.filter((e) => e.e === "take").length; seen.runs += evs.filter((e) => e.e === "run").length; seen.asks += evs.filter((e) => e.e === "ask").length;
  if (faults.length) { add("LAW BROKEN " + faults[0]!.replace(/\d+/g, "N")); if (V) console.log(seed, faults); }
  if (out.kind !== "halt" || fell) { add(`end ${out.kind} ${fell}`); if (V) console.log(seed, evs.slice(-6)); }
  const r = replay(evs); const key = r.bad?.replace(/The coordinator:.*/, "").replace(/\d+/g, "N") ?? (r.left ? "the coordinator started more" : "same");
  add(key); if (r.bad && (!best || evs.length < best.evs.length)) best = { seed, evs, r };
}
console.log(mode, [...sum].sort((a, b) => b[1] - a[1]), seen);
if (best && process.env.SHOW) { console.log("smallest: seed", best.seed); for (const e of best.evs) console.log("coord:", e.e === "run" ? `starts ${e.s}: ${showRow(e.row)}` : e.e === "take" ? `takes ${e.s}: ${e.text}` : e.e === "ask" ? "asks" : `${e.e} ${e.yes}`); console.log(best.r.log.join("\n")); console.log(best.r.bad); }
