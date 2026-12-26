// The search: open defs (programs and proofs together), one checker. Scratch prototype
import { readFileSync } from "node:fs";
import { MARK, promote, Full, setRoom, T, T2, R, mk, suc, nm, names, defs, freeze, lab, isTup, fst, snd, qt, UL, RFL, EFQ, T1 } from "./store.ts";
import { load, clear, clearKeep, limit, begin, count, isLive, usesOf, check, body, index, hole, S, uni, setOf, elems, untaint, tainted, type as typeCol, forget, whnf, spend, abst, env1, inst, ins1, fv, conv, fits, No, Stop, body as B0 } from "./core.ts";
const tg = (x: number) => R[x << 3]! & 255, qu = (x: number) => R[x << 3]! >> 8, a1 = (x: number) => R[(x << 3) + 1]!, a2 = (x: number) => R[(x << 3) + 2]!, a3 = (x: number) => R[(x << 3) + 3]!, loose = (x: number) => R[(x << 3) + 4]!, top = (x: number) => R[(x << 3) + 5]!;
const ref = (k: number) => mk(T.REF, 0, k), app = (q: number, f: number, x: number) => mk(T.APP, q, f, x);
export const nice = (k: number) => names[k]!.replaceAll("_2f_", "/").replaceAll("_3a_", ":").replaceAll("__", "_");
const typeOf = new Map<number, number>();

// Terms
const kids = (t: number, f: (x: number) => number): number => {
  const k = tg(t), q = qu(t), a = a1(t), b = a2(t), c = a3(t);
  switch (k) {
    case T.ANN: case T.MIN: case T.APP: case T.TUP: case T.ALL: case T.SIG: case T.LET: return mk(k, q, f(a), f(b));
    case T.LAM: case T.TYP: case T.PRJ: return mk(k, q, f(a));
    case T.MAT: return mk(k, q, a, f(b), f(c));
    case T.EQL: case T.RWT: return mk(k, q, f(a), f(b), f(c));
    case T.SUC: return suc(a, f(b));
  }
  return t;
};
// t with y, which has no loose index, in the place of each x
const repl = (t: number, x: number, y: number): number => { const m = new Map<number, number>(); const go = (u: number): number => { if (u === x) return y; spend(1); let r = m.get(u); if (r === undefined) { r = kids(u, go); m.set(u, r); } return r; }; return go(t); };
// the same for an index: it is one more under each binder
const motive = (t0: number, x: number, i: number): number => { const y = mk(T.VAR, 0, i), m = new Map<number, number>(); const go = (t: number): number => { if (t === x) return y; const k = tg(t); if (k !== T.APP && k !== T.TUP && k !== T.SUC) return t; let r = m.get(t); if (r === undefined) { spend(1); r = kids(t, go); m.set(t, r); } return r; }; return go(t0); };
const occurs = (t: number, x: number): boolean => { if (tg(x) === T.FVAR && top(t) <= a1(x)) return false; const m = new Set<number>(); const go = (u: number): boolean => { if (u === x) return true; if (m.has(u)) return false; m.add(u); spend(1); let r = false; kids(u, (z) => { r ||= go(z); return z; }); return r; }; return go(t); };
const size = (t: number, n = 200): number => { let c = 0; if (n > 1e6) return 0; const go = (u: number): number => { if (++c < n) kids(u, go); return u; }; go(t); return c; };
const headRef = (t: number): number => { while (tg(t) === T.APP) t = a1(t); return tg(t) === T.REF ? a1(t) : -1; };
// calls and constructors reduced, stuck calls kept folded
let nfm = new Map<number, number>();
const norm = (t: number, d = 40): number => {
  const m = nfm.get(t); if (m !== undefined) return m; spend(1);
  const h = whnf(t), k = tg(h); let r = h;
  if (d) { if (k === T.TUP || k === T.SUC) r = kids(h, (x) => norm(x, d - 1)); else if (k === T.APP) { const f = a1(h); r = app(qu(h), tg(f) === T.APP ? norm(f, d - 1) : f, norm(a2(h), d - 1)); } }
  nfm.set(t, r); return r;
};
// the argument on which a stuck call is stopped; -1 none
const scrut = (t: number): number => {
  const h = whnf(t); if (tg(h) !== T.APP) return -1;
  const ys: number[] = []; let f = h; while (tg(f) === T.APP) { ys.push(qu(f), a2(f)); f = a1(f); }
  if (tg(f) !== T.REF) return -1; let u = body[a1(f)]!; if (u < 0) return -1;
  let e = 0;
  for (;;) switch (tg(u)) {
    case T.LAM: if (!ys.length) return -1; e = env1(ys.pop()!, e); ys.pop(); u = a1(u); break;
    case T.PRJ: { if (!ys.length) return -1; const x = whnf(ys.pop()!), q = ys.pop()!; if (!isTup(x)) return x; ys.push(q, snd(x), q, fst(x)); u = a1(u); break; }
    case T.MAT: { if (!ys.length) return -1; const x = whnf(ys.pop()!), q = ys.pop()!; if (tg(x) !== T.LAB) return x; if (a1(x) === a1(u)) u = a2(u); else { ys.push(q, x); u = a3(u); } break; }
    case T.APP: { if (tg(a2(u)) !== T.VAR) return -1; let i = a1(a2(u)), g = e; while (i-- > 0) g = a2(g); ys.push(qu(u), a1(g)); u = a1(u); break; }
    default: return -1;
  }
};

// One call unfolded: its result, and whether a case in it was decided; null when it is stuck on the way
const once = (t: number): { t: number; hit: boolean } | null => {
  const ys: number[] = []; let f = t; while (tg(f) === T.APP) { ys.push(qu(f), a2(f)); f = a1(f); }
  if (tg(f) !== T.REF) return null; let u = body[a1(f)]!, e = 0, hit = false; if (u < 0) return null; spend(1);
  for (;;) switch (tg(u)) {
    case T.LAM: if (!ys.length) return null; e = env1(ys.pop()!, e); ys.pop(); u = a1(u); break;
    case T.PRJ: { if (!ys.length) return null; const x = whnf(ys.pop()!), q = ys.pop()!; if (!isTup(x)) return null; ys.push(q, snd(x), FLD(qt(x), q), fst(x)); u = a1(u); break; }
    case T.MAT: { if (!ys.length) return null; const x = whnf(ys.pop()!), q = ys.pop()!; if (tg(x) !== T.LAB) return null; hit = true; if (a1(x) === a1(u)) u = a2(u); else { ys.push(q, x); u = a3(u); } break; }
    case T.APP: if (tg(a2(u)) === T.VAR) { let i = a1(a2(u)), g = e; while (i-- > 0) g = a2(g); ys.push(qu(u), a1(g)); u = a1(u); break; }
    default: { let r = inst(u, e, 0); while (ys.length) { const x = ys.pop()!; r = app(ys.pop()!, r, x); } return { t: r, hit }; }
    case T.EFQ: return null;
  }
};
// Calls unfolded only where that decides a case, so that the names that laws speak of stay
let sfm = new Map<number, number>();
const soft = (t: number, d = 40): number => {
  const m = sfm.get(t); if (m !== undefined) return m; const n = soft0(t, d); sfm.set(t, n); sfm.set(n, n); return n;
};
const softKids = (h: number, d: number): number => { const k = tg(h); if (!d) return h; if (k === T.TUP || k === T.SUC) return kids(h, (x) => soft(x, d - 1)); if (k !== T.APP) return h; const f = a1(h); return app(qu(h), tg(f) === T.APP ? softKids(f, d) : f, soft(a2(h), d - 1)); };
const soft0 = (t: number, d: number): number => {
  spend(1); const k0 = tg(t); if (k0 === T.TUP || k0 === T.SUC) return softKids(t, d); if (k0 !== T.APP && k0 !== T.REF && k0 !== T.ANN && k0 !== T.LET && k0 !== T.RWT) return whnf(t); if (top(t) === 0 && loose(t) === 0) return norm(t, d);
  const w = whnf(t), k = tg(w); if (k !== T.APP) return softKids(w, d);
  if (headRef(t) < 0 || headRef(w) < 0 || headRef(w) === headRef(t) && w === t) return softKids(w, d);
  if (FAST.has(headRef(t))) return softKids(w, d);
  let best = t; for (let c: number = t, i = 0; i < 200; i++) { const o = once(c); if (!o) break; c = o.t; if (headRef(c) < 0) { if (o.hit) best = w; break; } if (o.hit) best = c; if (FAST.has(headRef(c))) { if (o.hit) best = w; break; } }
  return softKids(best, d);
};
const FAST = new Set<number>();
// all that a call waits for, each for the next; the last one is a variable, most times
const chain = (t: number): number[] => { const r: number[] = []; for (let x = scrut(t); x >= 0 && r.length < 12; x = tg(x) === T.APP ? scrut(x) : -1) r.push(x); return r; };
const waits = (t: number): number => { const h = whnf(t); if (tg(h) === T.FVAR) return h; const c = chain(h), x = c[c.length - 1]; return x !== undefined && tg(x) === T.FVAR ? x : -1; };
// the type of a call
const typeAt = (t: number): number => { const k = tg(t); if (k === T.REF) return typeOf.get(a1(t)) ?? -1; if (k === T.FVAR) return a2(t); if (k !== T.APP) return -1; const f = typeAt(a1(t)); if (f < 0) return -1; const w = whnf(f); return tg(w) === T.ALL ? ins1(a2(w), a2(t)) : -1; };
// Holes. org: the argument of the def that the variable came from; sub: it is a part of it
type V = { v: number; q: number; org: number; sub: boolean };
type H = { k: number; root: number; ctx: V[]; G: number; args: number[]; nx: number; d: number; par: H | null; from: number; era: boolean; ch: Choice | null };
type Choice = { tag: string; cost: number; subs: H[]; build: (ts: number[]) => number; split: boolean; uses: number[] };
const ty = (v: V) => a2(v.v);
const holeAt = (h: H): number => h.ctx.reduce((f, v) => app(v.q, f, v.v), ref(h.k));
const close = (ctx: V[], t: number): number => { for (let i = ctx.length - 1; i >= 0; i--) t = mk(T.LAM, ctx[i]!.q, abst(t, ctx[i]!.v, 0)); return t; };
const term = (h: H): number => h.ch ? h.ch.build(h.ch.subs.map(term)) : holeAt(h);
const sub = (h: H, tag: string, i: number, d: Partial<H>): H => {
  const k = nm(`?${h.k}.${tag}.${i}`); hole[k] = 1; body[k] = -1; return { ...h, k, par: h, ch: null, ...d };
};
const FLD = (r: number, q: number) => r === 1 ? q : r;
// A variable of plain data may be used at will: its λ may say + where its binder does not
let plain = new Map<number, boolean>();
const many = (q: number, A: number): number => { if (q !== 1) return q; let o = plain.get(A); if (o === undefined) { try { check(whnf(A), 0, top(A), T2); o = true; } catch (e) { if (!(e instanceof No)) throw e; o = false; } if (loose(A) === 0) plain.set(A, o); } return o ? 2 : 1; };

// the constructors of a datatype: label, and the fields (quantity, type at the fields before)
const labels = (y: number): number[] | null => { const w = whnf(y); if (tg(w) !== T.SIG) return null; const e = whnf(a1(w)); if (tg(e) !== T.ENU) return null; const r: number[] = []; for (let k = a1(e); k; k = a2(k)) r.push(a1(k)); return r; };
const isUnit = (w: number) => tg(w) === T.ENU && a1(w) !== 0 && a2(a1(w)) === 0;
// a split of the variable x: a branch for each constructor. mkArm gives the term of a branch
const split = (h: { ctx: V[]; G: number; args: number[]; nx: number }, x: V): { arms: { ctx: V[]; G: number; args: number[]; nx: number; tag: string }[]; build: (ts: number[]) => number } | null => {
  const w = whnf(ty(x)); if (tg(w) !== T.SIG || !x.q) return null;
  const dep = h.ctx.filter((v) => v !== x && (v.q === 1 || occurs(ty(v), x.v))), keep = h.ctx.filter((v) => v !== x && !dep.includes(v));
  const arms: ReturnType<typeof split> extends infer Z ? any[] : never = []; const wraps: ((t: number) => number)[] = [];
  const one = (val: (r: number) => number, F: number, nx: number, fs: V[], tag: string, wrap: (t: number) => number) => {
    const E = whnf(F);
    const last = (v: number, fs2: V[], n: number, wr: (t: number) => number) => {
      let c = [...keep, ...fs2], m = n; const at = (t: number) => { let r = repl(t, x.v, v); for (const [o, z] of mv) r = repl(r, o, z); return r; }; const mv: [number, number][] = []; const ds: V[] = [];
      for (const y of dep) { const z = { ...y, v: fv(m++, at(ty(y))) }; mv.push([y.v, z.v]); ds.push(z); }
      arms.push({ ctx: [...c, ...ds], G: at(h.G), args: h.args.map(at), nx: m, tag });
      wraps.push((t) => { for (let i = ds.length - 1; i >= 0; i--) t = mk(T.LAM, ds[i]!.q, abst(t, ds[i]!.v, 0)); return wr(t); });
    };
    if (isUnit(E)) { last(val(lab(a1(a1(E)))), fs, nx, (t) => wrap(mk(T.MAT, 0, a1(a1(E)), t, EFQ))); return; }
    if (tg(E) !== T.SIG) { const v: V = { v: fv(nx, F), q: many(x.q, F), org: x.org, sub: true }; last(val(v.v), [...fs, v], nx + 1, (t) => wrap(mk(T.LAM, v.q, abst(t, v.v, 0)))); return; }
    const q = many(FLD(qu(E), x.q), a1(E)), v: V = { v: fv(nx, a1(E)), q, org: x.org, sub: x.org >= 0 };
    one((r) => val(mk(T.TUP, qu(E), v.v, r)), ins1(a2(E), v.v), nx + 1, [...fs, v], tag, (t) => wrap(mk(T.PRJ, 0, mk(T.LAM, q, abst(t, v.v, 0)))));
  };
  const ls = labels(ty(x));
  if (ls) for (const l of ls) one((r) => mk(T.TUP, qu(w), lab(l), r), ins1(a2(w), lab(l)), h.nx, [], names[l]!, (t) => t);
  else { const q = many(FLD(qu(w), x.q), a1(w)), v: V = { v: fv(h.nx, a1(w)), q, org: x.org, sub: x.org >= 0 }, B = ins1(a2(w), v.v), u: V = { v: fv(h.nx + 1, B), q: x.q, org: x.org, sub: x.org >= 0 };
    if (isUnit(whnf(B))) one((r) => mk(T.TUP, qu(w), v.v, r), B, h.nx + 1, [v], "pair", (t) => mk(T.LAM, q, abst(t, v.v, 0)));
    else { one((r) => mk(T.TUP, qu(w), v.v, u.v), UL, h.nx + 2, [v, u], "pair", (t) => t); arms.length = 0; wraps.length = 0; const at = (t: number) => repl(t, x.v, mk(T.TUP, qu(w), v.v, u.v)); if (dep.some((v) => occurs(ty(v), x.v))) return null; arms.push({ ctx: [...keep, ...dep, v, u], G: at(h.G), args: h.args.map(at), nx: h.nx + 2, tag: "pair" }); wraps.push((t) => mk(T.LAM, q, mk(T.LAM, x.q, 0, 0) && abst(mk(T.LAM, x.q, abst(t, u.v, 0)), v.v, 0))); } }
  return { arms, build: (ts) => {
    let f: number; if (ls) { f = EFQ; for (let i = ls.length - 1; i >= 0; i--) f = mk(T.MAT, 0, ls[i], wraps[i]!(ts[i]!), f); } else f = wraps[0]!(ts[0]!);
    f = app(x.q, mk(T.PRJ, 0, f), x.v); if (ls || isUnit(whnf(ins1(a2(w), fv(h.nx, a1(w)))))) for (const y of dep) f = app(y.q, f, y.v); return f;
  } };
};

// Matching of the parameters ps of a rule
const PL = 100000;
type Rule = { e: number; ps: { v: number; q: number }[]; C: number; self: boolean; name: string };
const openRule = (e: number, A: number, self: boolean, name: string, most = 99): Rule => {
  const ps: Rule["ps"] = []; let t = A;
  for (; ps.length < most;) { const w = tg(t) === T.ALL ? t : whnf(t); if (tg(w) !== T.ALL) break; const v = fv(PL + ps.length, a1(w)); ps.push({ v, q: qu(w) }); t = ins1(a2(w), v); }
  return { e, ps, C: t, self, name };
};
// the heads of a call, as its names are opened one by one
let vhm = new Map<number, number[]>();
const heads = (t: number): number[] => { const m = vhm.get(t); if (m) return m; const r: number[] = []; for (let c = t, i = 0; i < 6; i++) { const h = headRef(c); if (h < 0) break; r.push(h); if (FAST.has(h)) break; const o = once(c); if (!o) break; c = o.t; } vhm.set(t, r); return r; };
const meet = (x: number[], y: number[]): boolean => x.some((h) => y.includes(h));
const matchT = (p: number, t: number, s: Map<number, number>): boolean => {
  spend(1);
  // two names for one call: the later one is opened
  for (let i = 0; i < 6 && top(p) > PL && tg(p) === T.APP && tg(t) === T.APP; i++) { const x = headRef(p), y = headRef(t); if (x < 0 || y < 0 || x === y || !meet(heads(p), heads(t))) break; const o = index[x]! > index[y]! ? once(p) : once(t); if (!o) break; if (index[x]! > index[y]!) p = o.t; else t = o.t; }
  if (p === t && top(p) <= PL) return true;
  if (tg(p) === T.FVAR && a1(p) >= PL) { const o = s.get(p); if (o === undefined) { if (top(t) > PL) return false; s.set(p, t); return true; } return o === t || conv(o, t); }
  if (top(p) <= PL) return conv(p, t);
  if (tg(p) !== tg(t)) { const u = whnf(t); return u !== t && tg(u) === tg(p) && matchT(p, u, s); }
  switch (tg(p)) {
    case T.APP: return matchT(a1(p), a1(t), s) && matchT(a2(p), a2(t), s) || false;
    case T.TUP: return qu(p) === qu(t) && matchT(a1(p), a1(t), s) && matchT(a2(p), a2(t), s);
    case T.SUC: { const c = Math.min(a1(p), a1(t)); return a1(t) >= a1(p) && matchT(a2(p), suc(a1(t) - c, a2(t)), s); }
    case T.EQL: return matchT(a1(p), a1(t), s) && matchT(a2(p), a2(t), s) && matchT(a3(p), a3(t), s);
    case T.ALL: return qu(p) === qu(t) && matchT(a1(p), a1(t), s) && matchT(a2(p), a2(t), s);
  }
  return false;
};
const at = (t: number, s: Map<number, number>): number => { for (const [x, y] of s) t = repl(t, x, y); return t; };
// a self call at vals goes down: the first live argument that differs is a part of it
const down = (h: { args: number[]; ctx: V[] }, vals: number[], qs: number[]): boolean => { for (let i = 0; i < vals.length; i++) { if (!qs[i] || vals[i] === h.args[i]) continue; const v = h.ctx.find((z) => z.v === vals[i]); return !!v && v.org === i && v.sub; } return false; };

// Programs: the ways to fill a hole
let USE: number[] = [];
const options = (h: H): Choice[] => {
  const w = whnf(h.G), out: Choice[] = [], nP = h.args.length;
  if (tg(w) === T.ALL) {
    const v: V = { v: fv(h.nx, a1(w)), q: h.era ? 0 : qu(w), org: h.from === -1 ? nP : -1, sub: false };
    return [{ tag: "λ", cost: 0, split: false, uses: [], subs: [sub(h, "λ", 0, { ctx: [...h.ctx, v], G: ins1(a2(w), v.v), args: h.from === -1 ? [...h.args, v.v] : h.args, nx: h.nx + 1, })], build: ([t]) => mk(T.LAM, v.q, abst(t!, v.v, 0)) }];
  }
  const nt = h.nx, can = (v: V) => v.q !== 0 || h.era;
  for (const v of h.ctx) if (can(v) && fits(ty(v), h.G)) out.push({ tag: "v" + a1(v.v), cost: 1, split: false, uses: v.q === 1 ? [v.v] : [], subs: [], build: () => v.v });
  const ls = labels(h.G);
  if (tg(w) === T.ENU) for (let k = a1(w); k; k = a2(k)) { const l = lab(a1(k)); out.push({ tag: names[a1(k)]!, cost: 1, split: false, uses: [], subs: [], build: () => l }); }
  const ctor = (tag: string, F0: number, q0: number, l: number) => { const more = h.par?.ch?.tag === tag ? 1 : 0;
    const subs: H[] = [], qs: number[] = []; let F = F0, E = whnf(F);
    while (tg(E) === T.SIG) { const s = sub(h, tag, subs.length, { G: a1(E), d: h.d + 1 + more, from: nt, era: h.era || qu(E) === 0 }); subs.push(s); qs.push(qu(E)); F = ins1(a2(E), holeAt(s)); E = whnf(F); }
    let end = -1; if (isUnit(E)) end = lab(a1(a1(E))); else { const s = sub(h, tag, subs.length, { G: F, d: h.d + 1 + more, from: nt }); subs.push(s); }
    out.push({ tag, cost: 1 + more, split: false, uses: [], subs, build: (ts) => { let r = end < 0 ? ts[ts.length - 1]! : end; for (let i = qs.length - 1; i >= 0; i--) r = mk(T.TUP, qs[i], ts[i], r); return l < 0 ? r : mk(T.TUP, q0, lab(l), r); } });
  };
  if (ls) for (const l of ls) ctor(names[l]!, ins1(a2(w), lab(l)), qu(w), l); else if (tg(w) === T.SIG) ctor("pair", w, 0, -1);
  // splits, only at the top of the tree or of a new λ
  const deep = (v: V) => v.sub ? 1 : 0;
  for (const v of h.ctx) if (v.q && (h.from <= 0 || a1(v.v) >= h.from)) {
    const s = split(h, v); if (!s) continue;
    out.push({ tag: "split" + a1(v.v), cost: 1 + deep(v), split: true, uses: [], build: s.build, subs: s.arms.map((a, i) => sub(h, "split" + a1(v.v), i, { ctx: a.ctx, G: a.G, args: a.args, nx: a.nx, d: h.d + 1 + deep(v), from: h.from === -1 ? 0 : h.from })) });
  }
  // calls: variables that are functions, the def itself, the defs that the question allows
  const call = (r: Rule, tag: string, uses: number[], start: (s: Map<number, number>) => boolean) => {
    const s = new Map<number, number>(); if (!r.ps.length || !start(s) || !matchT(r.C, h.G, s)) return;
    const subs: H[] = [], parts: { q: number; t: number; i: number }[] = [];
    for (const p of r.ps) {
      const g = s.get(p.v); if (g !== undefined) { parts.push({ q: p.q, t: g, i: -1 }); continue; } if (!p.q) return;
      const z = sub(h, tag, subs.length, { G: at(a2(p.v), s), d: h.d + 2, from: nt }); s.set(p.v, holeAt(z)); parts.push({ q: p.q, t: 0, i: subs.length }); subs.push(z);
    }
    const us = [...uses]; for (const p of parts) if (p.i < 0 && p.q) for (const v of h.ctx) if (v.q === 1 && v.v === p.t) us.push(v.v);
    out.push({ tag, cost: 2, split: false, uses: us, subs, build: (ts) => parts.reduce((f, p) => app(p.q, f, p.i < 0 ? p.t : ts[p.i]!), r.e) });
  };
  for (const v of h.ctx) if (can(v) && tg(whnf(ty(v))) === T.ALL) call(openRule(v.v, ty(v), false, ""), "f" + a1(v.v), v.q === 1 ? [v.v] : [], () => true);
  const me = openRule(ref(h.root), typeOf.get(h.root)!, true, "");
  for (const v of h.ctx) if (v.sub && v.org >= 0 && v.org < me.ps.length && can(v)) call(me, "rec" + a1(v.v), [], (s) => { for (let i = 0; i < v.org; i++) s.set(me.ps[i]!.v, h.args[i]!); if (me.ps[v.org]!.q && conv(at(a2(me.ps[v.org]!.v), s), ty(v))) { s.set(me.ps[v.org]!.v, v.v); return true; } return false; });
  for (const k of USE) if (index[k]! < index[h.root]!) call(openRule(ref(k), typeOf.get(k)!, false, ""), nice(k), [], () => true);
  // a variable, a split of an argument, a recursive call, a constructor, a call, a split of a part
  const rank = (c: Choice) => c.tag[0] === "v" && !c.subs.length ? 0 : c.split ? c.cost > 1 ? 5 : 1 : c.tag.startsWith("rec") ? 2 : c.cost === 2 && c.uses.length + c.subs.length && c.tag.includes(".") ? 4 : 3;
  return out.sort((x, y) => rank(x) - rank(y));
};

// Tests: the laws at small values
type Test = { law: number; pre: [number, number][]; a: number; b: number; at: number[] };
const NAT = nm("Nat");
let valm = new Map<number, number[]>();
const vals = (y: number, d: number): number[] => { const k = y * 8 + d, m = valm.get(k); if (m) return m; spend(1); const r = vals0(y, d); valm.set(k, r); return r; };
const vals0 = (y: number, d: number): number[] => {
  const w = whnf(y);
  if (tg(w) === T.TYP) return typeOf.has(NAT) ? [ref(NAT)] : [];
  if (tg(w) === T.ENU) { const r: number[] = []; for (let k = a1(w); k; k = a2(k)) r.push(lab(a1(k))); return r; }
  if (tg(w) === T.ALL) { const v = fv(PL * 2 + d, a1(w)), r: number[] = [], o = ins1(a2(w), v); if (fits(a1(w), o)) r.push(mk(T.LAM, qu(w), mk(T.VAR, 0, 0))); if (d > 0) for (const x of vals(o, 1).slice(0, 2)) r.push(mk(T.LAM, qu(w), abst(x, v, 0))); if (fits(y, mk(T.ALL, 1, ref(NAT), ref(NAT)))) r.push(mk(T.LAM, qu(w), suc(1, mk(T.VAR, 0, 0)))); return r; }
  if (tg(w) !== T.SIG || d < 0) return [];
  const flds = (F: number, d: number): number[] => { spend(1); const E = whnf(F); if (isUnit(E)) return [lab(a1(a1(E)))]; if (tg(E) !== T.SIG) return vals(F, d); const r: number[] = []; for (const x of vals(a1(E), d).slice(0, 4)) for (const z of flds(ins1(a2(E), x), d).slice(0, 5)) r.push(mk(T.TUP, qu(E), x, z)); return r; };
  const ls = labels(y); if (!ls) return flds(w, d - 1);
  const r: number[] = []; for (const l of ls) for (const z of flds(ins1(a2(w), lab(l)), d - 1)) r.push(mk(T.TUP, qu(w), lab(l), z)); return [...new Set(r)].sort((a, b) => size(a) - size(b)).slice(0, 14);
};
const testsOf = (k: number): Test[] => {
  const out: (Test & { z: number })[] = [];
  const go = (t: number, pre: [number, number][], as: number[], z: number): void => {
    const w = whnf(t); if (out.length > 400) return;
    if (tg(w) === T.EQL) { out.push({ law: k, pre, a: a1(w), b: a2(w), at: as, z }); return; } if (tg(w) !== T.ALL) return;
    const D = whnf(a1(w)); if (tg(D) === T.EQL) { go(ins1(a2(w), RFL), [...pre, [a1(D), a2(D)]], as, z); return; }
    vals(a1(w), 3).slice(0, as.length > 2 ? 3 : 8).forEach((x, i) => go(ins1(a2(w), x), pre, [...as, x], z + i));
  };
  go(typeOf.get(k)!, [], [], 0); return out.sort((x, y) => x.z - y.z).slice(0, 60);
};
// 0 the same, 1 not (S.dep: the holes that decide it), 2 a hole stops it (S.blk)
const same = (a: number, b: number): number => {
  if (a === b) return 0;
  const x = whnf(a), bx = S.blk; if (bx >= 0) { return 2; } const y = whnf(b); if (S.blk >= 0) return 2;
  if (x === y) return 0;
  if (isTup(x) && isTup(y)) {
    if (tg(x) === T.SUC && tg(y) === T.SUC) { const c = Math.min(a1(x), a1(y)); return same(suc(a1(x) - c, a2(x)), suc(a1(y) - c, a2(y))); }
    const d0 = S.dep, r1 = same(fst(x), fst(y)); if (r1 === 1) return 1; const d1 = S.dep, b1 = S.blk; S.dep = d0; const r2 = same(snd(x), snd(y)); if (r2 === 1) return 1; if (r1 === 2) { S.dep = d1; S.blk = b1; return 2; } if (r2 === 0) S.dep = uni(d1, S.dep); return r2;
  }
  if (tg(x) === T.LAB && tg(y) === T.LAB) return a1(x) === a1(y) ? 0 : 1;
  if (tg(x) === T.LAM && tg(y) === T.LAM) return 0; // functions: no verdict
  return tg(x) === T.LAB && isTup(y) || tg(y) === T.LAB && isTup(x) ? 1 : 0;
};
const runTest = (t: Test): number => { S.dep = 0; S.blk = -1; for (const [a, b] of t.pre) { const r = same(a, b); if (r === 1) return 0; if (r === 2) return 2; } return same(t.a, t.b); };

// Proofs
type Fact = { t: number; A: number };
type P = { root: number; ctx: V[]; G: number; args: number[]; nx: number; low?: boolean };
// Only the cases at the top of a body show the kernel that an argument got smaller. low: this goal is under a step
const GONE = lab(nm("#gone"));
const splitP = (p: P, x: V): ReturnType<typeof split> => { const s = split(p, x); if (s && p.low) for (const a of s.arms) { a.args = a.args.map((t, i) => t === p.args[i] ? t : GONE); a.ctx = a.ctx.map((v) => p.ctx.includes(v) ? v : { ...v, org: -1, sub: false }); } return s; };
const byHead = new Map<number, number[]>(), fwd = new Map<number, number[]>();
// The likeness of statements: rare names in common, and those one step into their bodies. A law scores by its own likeness, and by that of the proofs that used it
const kidsOf = (t: number): number[] => { const k = tg(t); return k === T.ANN || k === T.MIN || k === T.APP || k === T.TUP || k === T.ALL || k === T.SIG || k === T.LET ? [a1(t), a2(t)] : k === T.LAM || k === T.TYP || k === T.PRJ ? [a1(t)] : k === T.MAT ? [a2(t), a3(t)] : k === T.EQL || k === T.RWT ? [a1(t), a2(t), a3(t)] : k === T.SUC ? [a2(t)] : []; };
const bags = new Map<number, number[]>();
const bag = (t: number): number[] => { const o = bags.get(t); if (o) return o; const m = new Set<number>(), seen = new Set<number>(); const go = (t: number): void => { if (seen.has(t)) return; seen.add(t); if (tg(t) === T.REF || tg(t) === T.LAB) m.add(a1(t)); kidsOf(t).forEach(go); }; go(t); const r = [...m]; bags.set(t, r); return r; };
const vecs = new Map<number, Map<number, number>>(), rare = new Map<number, number>(), usedBy = new Map<number, number[]>(), inLaws = new Map<number, [number, number][]>(); let likes = new Map<number, number>(), likeFor = -1;
const vecOf = (T0: number): Map<number, number> => { const v = new Map<number, number>(), w = (k: number) => Math.log(vecs.size / (rare.get(k) ?? 0.5)) || 0; for (const k of bag(T0)) { v.set(k, (v.get(k) ?? 0) + w(k)); const d = defs[index[k]!]; if (index[k]! >= 0 && d && !d.o && !hole[k]) for (const j of bag(d.v)) v.set(j, (v.get(j) ?? 0) + 0.3 * w(j)); } let n = 0; for (const x of v.values()) n += x * x; n = Math.sqrt(n) || 1; for (const [k, x] of v) v.set(k, x / n); return v; };
const learn = (ks: number[]): void => { for (const k of ks) { const d = defs[index[k]!]!; vecs.set(k, new Map()); for (const j of bag(d.T)) rare.set(j, (rare.get(j) ?? 0) + 1); } for (const k of ks) { const d = defs[index[k]!]!, v = vecOf(d.T); vecs.set(k, v); for (const [j, x] of v) { const l = inLaws.get(j); if (l) l.push([k, x]); else inLaws.set(j, [[k, x]]); } if (!byType.has(d.T)) byType.set(d.T, k); usedBy.set(k, bag(d.v).filter((j) => vecs.has(j) && j !== k)); } };
// the laws before root, each with its score
const likeOf = (root: number): Map<number, number> => { if (likeFor === root) return likes; likeFor = root; const s = new Map<number, number>(); for (const [j, x] of vecOf(typeOf.get(root)!)) for (const [k, y] of inLaws.get(j) ?? []) if (index[k]! < index[root]!) s.set(k, (s.get(k) ?? 0) + x * y);
  const near = [...s].filter(([k]) => !shut[k]).sort((a, b) => b[1] - a[1]).slice(0, 24); alike = near.map((x) => x[0]); focus = new Set(); likes = new Map(s); for (const [k, x] of near) for (const u of usedBy.get(k)!) likes.set(u, (likes.get(u) ?? 0) + x * x); focus = new Set([...likes].sort((a, b) => b[1] - a[1]).slice(0, 12).map((x) => x[0])); return likes; };
let alike: number[] = [], focus = new Set<number>(), narrow = false; // narrow: only the laws in focus
const topOf = (root: number): number[] => { const s = likeOf(root); if (topFor !== root) { topFor = root; tops = [...s].sort((a, b) => b[1] - a[1]).slice(0, 16).map((x) => x[0]); } return tops; }; let topFor = -1, tops: number[] = [];
// the conclusion after evaluation
let normCs = new Map<number, number>();
const normC = (r: Rule): number => { const o = normCs.get(r.C); if (o !== undefined) return o; const n = tg(r.C) === T.EQL ? mk(T.EQL, 0, soft(a1(r.C)), soft(a2(r.C)), a3(r.C)) : soft(r.C); normCs.set(r.C, n); return n; };
const best40 = (ls: Iterable<number>, root: number, n: number): number[] => { const s = likeOf(root); return [...ls].sort((x, y) => (s.get(y) ?? 0) - (s.get(x) ?? 0)).slice(0, n); };
// The proof of an alike statement, with the names changed as the statements differ; its laws change to those that say the same of the new names
const byType = new Map<number, number>();
const differ1 = (x: number, y: number, m: Map<number, number>): boolean => {
  if (x === y) return true; const k = tg(x); if (k !== tg(y) || qu(x) !== qu(y)) return false;
  if (k === T.REF || k === T.LAB) { const o = m.get(a1(x)); if (o !== undefined) return o === a1(y); m.set(a1(x), a1(y)); return m.size < 12; }
  if (k === T.MAT && a1(x) !== a1(y) || k === T.SUC && a1(x) !== a1(y) || k === T.VAR || k === T.ENU) return false;
  const u = kidsOf(x), v = kidsOf(y); return u.length > 0 && u.length === v.length && u.every((z, i) => differ1(z, v[i]!, m));
};
const renamed = (t: number, m: Map<number, number>, root: number): number => { const memo = new Map<number, number>(); const name = (k: number): number => { const o = m.get(k); if (o !== undefined) return o; const d = defs[index[k]!]; let n = k; if (index[k]! >= 0 && d && vecs.has(k)) { const T1 = go(d.T); if (T1 !== d.T) { const l = byType.get(T1); if (l !== undefined && index[l]! < index[root]! && !shut[l]) n = l; } } m.set(k, n); return n; };
  const go = (u: number): number => { const o = memo.get(u); if (o !== undefined) return o; spend(1); const k = tg(u); const r = k === T.REF ? ref(name(a1(u))) : k === T.LAB ? lab(m.get(a1(u)) ?? a1(u)) : k === T.MAT ? mk(T.MAT, 0, m.get(a1(u)) ?? a1(u), go(a2(u)), go(a3(u))) : kids(u, go); memo.set(u, r); return r; }; return go(t); };
export const replays = function* (root: number): Generator<number> { likeOf(root); const T0 = typeOf.get(root)!, l0 = byType.get(T0); if (l0 !== undefined && l0 !== root && index[l0]! < index[root]! && !shut[l0]) yield ref(l0);
  for (const k of alike) { const d = defs[index[k]!]!, m = new Map<number, number>(); if (d.o || !differ1(d.T, T0, m)) continue; m.set(k, root); const t = renamed(d.v, m, root); if (t) yield t; } };
// a law that is open in the book counts for nobody; asked: the heads whose laws the question looked up
export const shut = new Uint8Array(1 << 20); export let asked = new Set<number>();
const lawsOf = (m: Map<number, number[]>, h: number, root: number): number[] => { if (h < 0) return []; asked.add(h); if (narrow) { likeOf(root); return (m.get(h) ?? []).filter((l) => focus.has(l) && index[l]! < index[root]! && !shut[l]); } return (m.get(h) ?? []).filter((l) => index[l]! < index[root]! && !shut[l]); };
export const headsOf = (k: number): number[] => { const hs: number[] = []; let z = typeOf.get(k)!; for (; tg(z) === T.ALL; z = a2(z)) { const X = a1(z); if (tg(X) === T.EQL) hs.push(headRef(a1(X)), headRef(a2(X))); } if (tg(z) === T.EQL) hs.push(headRef(a1(z)), headRef(a2(z))); else hs.push(headRef(z)); return hs.filter((h) => h >= 0); }; let rulesOf = new Map<number, Rule>();
const ruleFor = (k: number): Rule => { let r = rulesOf.get(k); if (!r) { r = openRule(ref(k), typeOf.get(k)!, false, nice(k)); rulesOf.set(k, r); } return r; };
let failed = new Map<string, number>(), proven = new Map<string, number>(), stuck: { p: P; d: number }[] = [];
// a term as a tree of its own, which outlives the nursery
export type Ser = number | [number, number, number | Ser, Ser?, Ser?];
const ser = (t: number): Ser => { if (t < MARK) return t; const k = tg(t), q = qu(t); return kidsOf(t).length === 0 ? [k, q, a1(t)] : k === T.MAT ? [k, q, a1(t), ser(a2(t)), ser(a3(t))] : k === T.SUC ? [k, q, a1(t), ser(a2(t))] : [k, q, ...kidsOf(t).map(ser)] as unknown as Ser; };
const back = (s: Ser): number => { if (typeof s === "number") return s; const [k, q, a, b, c] = s; if (k === T.SUC) return suc(a as number, back(b!)); if (k === T.MAT) return mk(k, q, a as number, back(b!), back(c!)); if (k === T.VAR || k === T.LAB || k === T.REF || k === T.ENU) return mk(k, q, a as number); return mk(k, q, back(a), b === undefined ? 0 : back(b), c === undefined ? 0 : back(c)); };
// new laws, each before the defs that wait for it; they are open (shut) until a proof is found
let made = 0;
export const addLaws = (ls: { tree: Ser; before: number }[]): number[] => {
  begin(); limit(1e9); clear(); clearSoft(); const ts = ls.map((l) => back(l.tree)); promote(); const ks: number[] = [];
  ls.forEach((l, i) => { const k = nm("goal:" + made++), T0 = ts[i]!; ks.push(k); shut[k] = 1; body[k] = -1; typeOf.set(k, T0); typeCol[k] = T0; defs.splice(index[l.before]!, 0, { k, T: T0, v: RFL, o: true }); for (let j = index[l.before]!; j < defs.length; j++) index[defs[j]!.k] = j; });
  enter(ks); return ks;
};
export let leftOver: { key: string; tree: Ser; text: string; size: number }[] = [];
export const stat = { goals: 0, replays: 0, hits: 0, fills: 0, cuts: 0, jumps: 0, tests: 0, cands: 0 };
const symm = (e: number, a: number, b: number, D: number) => mk(T.ANN, 0, mk(T.RWT, 0, e, mk(T.EQL, 0, mk(T.VAR, 0, 1), a, D), RFL), mk(T.EQL, 0, b, a, D));
let circle = 0;
// The passes of a proof search, each with its share of the fuel. 0: cases, facts and the def itself; 1: also laws that give a whole goal; 2: also rewrites with laws
let deep = false; // the depth has cut something off
const SKIP = process.env.SKIP ?? "", SHARE = Number(process.env.SHARE ?? 0.1);
let pass = 2, until = Infinity; const late = (): boolean => count().steps > until;
// a proof that uses a variable more often than its binder allows is none; the first one of a question makes a hint
let greedy: { v: V; t: number; p: P } | null = null;
const fine = (p: P, t: number): number => { if (!t) return 0; for (const v of p.ctx) if (v.q < 2 && occurs(t, v.v)) { spend(1); if (usesOf(abst(t, v.v, 0), 0) > v.q) { greedy ??= { v, t, p }; return 0; } } return t; };
const prove = (p: P, d: number, path: string[]): number => {
  if (late()) return 0; const w = whnf(p.G);
  if (tg(w) === T.ALL) { const v: V = { v: fv(p.nx, a1(w)), q: many(qu(w), a1(w)), org: p.args.length, sub: false }; const t = prove({ ...p, ctx: [...p.ctx, v], G: ins1(a2(w), v.v), args: [...p.args, v.v], nx: p.nx + 1 }, d, path); return t ? mk(T.LAM, v.q, abst(t, v.v, 0)) : 0; }
  const G = tg(w) === T.EQL ? mk(T.EQL, 0, soft(a1(w)), soft(a2(w)), a3(w)) : soft(p.G);
  // the key has no level of its own: the variables are the same rows in each def that has the same goal
  const vs = p.ctx.filter((v) => tg(whnf(ty(v))) === T.EQL || occurs(G, v.v) || p.args.includes(v.v)); const key = G + "|" + vs.map((v) => v.v + ":" + v.q + (v.sub ? "s" : "")).join() + "|" + p.args.join() + "|" + (vs.some((v) => v.sub) ? p.root : "") + (p.low ? "|low" : "");
  const ok = proven.get(key); if (ok) { stat.hits++; return ok; } if ((failed.get(key) ?? -1) >= d) { stat.hits++; return 0; } if (path.includes(key)) { circle++; return 0; }
  const c0 = circle; stat.goals++; const t = step(p, w, G, d, [...path, key]);
  if (t) proven.set(key, t); else { if (circle === c0 || path.length === 0) failed.set(key, d); else failed.set(key, Math.max(failed.get(key) ?? -1, d - 1)); stuck.push({ p: { ...p, G }, d }); } return t;
};
const args = (p: P, r: Rule, s: Map<number, number>, d: number, path: string[], facts: Fact[] = []): number => { // the call of the rule, its open premises filled
  // a premise with parameters that nothing gave yet: a fact of its shape gives them
  for (const x of r.ps) { if (s.has(x.v)) continue; const A = at(a2(x.v), s); if (top(A) <= PL) continue; const hits: Map<number, number>[] = []; for (const f of facts) { const z = new Map(s); if (matchT(A, f.A, z)) { z.set(x.v, f.t); hits.push(z); } } if (hits.length > 1) { for (const z of hits.slice(0, 6)) { const t = args(p, r, z, d, path, facts); if (t) return t; } return 0; } if (hits.length) s = hits[0]!; }
  let f = r.e; const vals: number[] = [];
  for (const x of r.ps) {
    let t = s.get(x.v);
    if (t === undefined) {
      const A = at(a2(x.v), s); if (top(A) > PL) return 0; const h = facts.find((v) => v.A === A) ?? facts.find((v) => fits(v.A, A)); if (h) t = h.t;
      else { const w = whnf(A); if (d <= 0 && tg(w) !== T.EQL) { deep = true; return 0; } if (top(A) === 0 && tg(w) !== T.EQL) return 0; t = prove({ ...p, low: true, G: A }, d - 1, path); }
      if (!t) return 0; s.set(x.v, t);
    }
    vals.push(t); f = app(x.q, f, t);
  }
  return r.self && !down(p, vals, r.ps.map((x) => x.q)) ? 0 : f;
};
// what the hypotheses give at once: laws whose conclusion says nothing of its shape, by the head of a premise

const factsOf = (p: P): Fact[] => {
  const fs: Fact[] = []; for (const v of p.ctx) { if (!v.q) continue; const A = ty(v), w = whnf(A); if (tg(w) === T.EQL) fs.push({ t: v.v, A: mk(T.EQL, 0, soft(a1(w)), soft(a2(w)), a3(w)) }); if (A !== fs[fs.length - 1]?.A) fs.push({ t: v.v, A }); }
  for (let i = 0; i < fs.length && fs.length < 40; i++) {
    const w = fs[i]!.A; if (tg(w) !== T.EQL) continue;
    for (const l of new Set([...heads(a1(w)), ...heads(a2(w))].flatMap((h) => lawsOf(fwd, h, p.root)))) {
      if (fs.length > 40) break; const r = ruleFor(l);
      for (const x of r.ps) { const X = a2(x.v); if (tg(X) !== T.EQL) continue; let s = new Map<number, number>(); if (!matchT(X, w, s)) { s = new Map(); if (!matchT(mk(T.EQL, 0, soft(a1(X)), soft(a2(X)), a3(X)), w, s)) continue; } s.set(x.v, fs[i]!.t); if (r.ps.some((y) => !s.has(y.v))) continue; const A = at(r.C, s); if (!fs.some((f) => f.A === A)) fs.push({ t: r.ps.reduce((f, y) => app(y.q, f, s.get(y.v)!), r.e), A }); }
    }
  }
  return fs;
};
const step = (p: P, w: number, G: number, d: number, path: string[]): number => {
  const facts = factsOf(p); for (const f of facts) if ((f.A === G || fits(f.A, w)) && fine(p, f.t)) return f.t;
  for (const f of facts) { const A = whnf(f.A); if (tg(A) === T.ENU && a1(A) === 0) return tg(f.t) === T.FVAR && p.ctx.some((v) => v.v === f.t && v.q === 1) ? app(1, EFQ, f.t) : app(1, mk(T.ANN, 0, EFQ, mk(T.ALL, 1, f.A, w)), f.t); }
  if (tg(w) === T.EQL && conv(a1(G), a2(G))) return RFL;
  if (process.env.NOEG ? false : tg(w) === T.EQL || facts.length) { const t = together(p, tg(w) === T.EQL ? w : p.G, facts, tg(w) === T.EQL ? pass ? Math.min(d, 3) : Math.min(d, 1) : 0); if (fine(p, t)) return t; }
  const splitOn = (v: V): number => { const s = splitP(p, v); if (!s) return 0; const d1 = s.arms.length < 2 ? d : d - 1; const ts: number[] = []; for (const a of s.arms) { const t = prove({ root: p.root, ctx: a.ctx, G: a.G, args: a.args, nx: a.nx, low: p.low }, d1, path); if (!t) return 0; ts.push(t); } return fine(p, s.build(ts)); };
  // a record that the goal or a fact waits for is opened at once: that loses nothing
  if (!d) deep = true; else { const vs = new Set<number>(); for (const t of tg(w) === T.EQL ? [a1(G), a2(G)] : [G]) vs.add(waits(t)); for (const f of facts) for (const t of tg(f.A) === T.EQL ? [a1(f.A), a2(f.A)] : [f.A]) if (tg(t) === T.APP) vs.add(waits(t));
    for (const v of p.ctx) if (vs.has(v.v) && v.q && labels(ty(v))?.length === 1) return splitOn(v); }
  const rules = (): Rule[] => [openRule(ref(p.root), typeOf.get(p.root)!, true, ""), ...p.ctx.filter((v) => { const u = whnf(ty(v)); return v.q && (tg(u) === T.EQL || tg(u) === T.ALL); }).map((v) => openRule(v.v, ty(v), false, ""))];
  const waitsOf = (ts: number[]): V[] => { const wt = new Set<number>(); for (const u of ts) { const v = waits(u); if (v >= 0) wt.add(v); } return [...wt].flatMap((x) => p.ctx.filter((z) => z.v === x)); };
  const recursive = (D: number): boolean => { const w = whnf(D), ls = labels(D); if (!ls) return true; const h = headRef(D); for (const l of ls) { let F = whnf(ins1(a2(w), lab(l))); for (let i = 0; tg(F) === T.SIG && i < 20; i++) { if (headRef(a1(F)) === h && h >= 0) return true; F = whnf(ins1(a2(F), fv(p.nx + 900 + i, a1(F)))); } } return false; };
  // a match on the value of a call, with the equation that says which value it has
  const cases = (ts: number[]): number => {
    const us = new Set<number>(); for (const t of ts) for (const x of chain(t)) if (tg(x) === T.APP && headRef(x) >= 0 && loose(x) === 0) us.add(x);
    let n = 0; for (const u of us) { const D = typeAt(u); if (D < 0 || recursive(D) || ++n > 4) continue;
      if (facts.some((f) => tg(f.A) === T.EQL && (a1(f.A) === u && isTup(whnf(a2(f.A))) || a2(f.A) === u && isTup(whnf(a1(f.A)))))) continue;
      const full = tg(w) === T.EQL ? mk(T.EQL, 0, norm(a1(w)), norm(a2(w)), a3(w)) : norm(p.G), G1 = occurs(G, u) ? G : full, x: V = { v: fv(p.nx, D), q: 1, org: -1, sub: false }, E = mk(T.EQL, 0, u, x.v, D), e: V = { v: fv(p.nx + 1, E), q: 2, org: -1, sub: false }, H = repl(G1, u, x.v);
      const s = splitP({ root: p.root, ctx: [...p.ctx, x, e], G: H, args: p.args, nx: p.nx + 2, low: true }, x); if (!s) continue; const out: number[] = [];
      for (const a of s.arms) { const t = prove({ root: p.root, ctx: a.ctx, G: a.G, args: a.args, nx: a.nx, low: true }, d - 1, path); if (!t) break; out.push(t); }
      if (out.length < s.arms.length) continue;
      const body = mk(T.LAM, 1, abst(mk(T.LAM, 2, abst(s.build(out), e.v, 0)), x.v, 0)), A = mk(T.ALL, 1, D, abst(mk(T.ALL, 2, E, abst(H, e.v, 0)), x.v, 0));
      const all = fine(p, app(2, app(1, mk(T.ANN, 0, body, A), u), RFL)); if (all) return all; }
    return 0; };
  const sidesOf = (fs: Fact[]) => fs.flatMap((f) => tg(f.A) === T.EQL ? [a1(f.A), a2(f.A)] : [f.A]).filter((t) => tg(t) === T.APP);
  // whole: only the arguments of the def that are not taken apart yet
  const splits = (ts: number[], whole = false): number => { const vs = waitsOf(ts).filter((v) => !whole || v.org >= 0 && !v.sub), one = vs.find((v) => labels(ty(v))?.length === 1 || !labels(ty(v)) && tg(whnf(ty(v))) === T.SIG); if (one) return splitOn(one); for (const v of vs) { const t = splitOn(v); if (t) return t; } return 0; };
  if (tg(w) === T.EQL) {
    const a = a1(G), b = a2(G), D = a3(w); if (conv(a, b)) return RFL;
    if (d <= 0) { deep = true; return 0; }
    const subs: number[] = [], met = new Set<number>(); const col = (t: number) => { if (met.has(t) || subs.length > 200) return; met.add(t); spend(1); const k = tg(t); if (k === T.FVAR) subs.push(t); else if (k === T.APP) { subs.push(t); for (let f = t; tg(f) === T.APP; f = a1(f)) col(a2(f)); } else if (k === T.TUP || k === T.SUC) { if (k === T.TUP) col(a1(t)); col(a2(t)); } }; col(a); col(b);
    const hs = new Set(subs.flatMap(heads)); const ls = new Set<number>(); if (pass) { for (const h of hs) for (const l of lawsOf(byHead, h, p.root)) ls.add(l); for (const l of topOf(p.root)) if (!shut[l]) ls.add(l); }
    const all = [...rules(), ...facts.filter((f) => tg(f.t) !== T.FVAR).map((f) => ({ e: f.t, ps: [], C: f.A, self: false, name: "" })), ...best40(ls, p.root, 40).map(ruleFor)]; const seen = new Set<number>();
    const rw = (only: boolean): number => { let cnt = 0;
      for (const r of all) { if (r.self !== only) continue; const C = tg(r.C) === T.EQL ? r.C : whnf(r.C); if (tg(C) !== T.EQL) continue;
        for (const left of [true, false]) { const pat = left ? a1(C) : a2(C); for (const pt of new Set([pat, soft(pat)])) { if (tg(pt) === T.FVAR && a1(pt) >= PL) continue; const hp = headRef(pt);
          for (const u of subs) { if (tg(pt) === T.FVAR ? u !== pt : hp >= 0 ? headRef(u) !== hp && !meet(heads(u), heads(pt)) : tg(u) !== tg(pt)) continue; const s = new Map<number, number>(); if (!matchT(pt, u, s)) continue; const e = fine(p, args(p, r, s, d - 1, path, facts)); if (!e) continue;
            const x = at(a1(C), s), y = at(a2(C), s), E = at(a3(C), s), to = left ? y : x, na = repl(a, u, to), nb = repl(b, u, to), n = mk(T.EQL, 0, soft(na), soft(nb), D); if (n === G || seen.has(n)) continue; seen.add(n);
            const d1 = d - 1 - (cnt < 3 ? 0 : cnt < 9 ? 1 : 2); cnt++; if (d1 < 0) { deep = true; continue; } const t = prove({ ...p, low: true, G: mk(T.EQL, 0, na, nb, D) }, d1, path); if (!t) continue;
            const all = fine(p, mk(T.RWT, 0, left ? symm(e, x, y, E) : e, mk(T.EQL, 0, motive(a, u, 1), motive(b, u, 1), D), t)); if (all) return all;
          } } } }
      return 0;
    };
    const g0 = mk(T.EQL, 0, a1(w), a2(w), D);
    for (const r of all) { if (tg(r.C) !== T.EQL || !r.ps.length) continue; for (const g of G === g0 ? [G] : [G, g0]) { const s = new Map<number, number>(); if (tg(a1(r.C)) === T.FVAR && tg(a2(r.C)) === T.FVAR || !matchT(r.C, g, s)) continue; const t = fine(p, args(p, r, s, d, path, facts)); if (t) return t; }
      const n = normC(r); if (n !== r.C) { const s = new Map<number, number>(); if (matchT(n, G, s)) { const t = fine(p, args(p, r, s, d, path, facts)); if (t) return t; } } }
    const t0 = rw(true); if (t0) return t0;
    const t2 = splits([a, b], true) || cases([a, b]) || splits([a, b, ...subs]) || cases(subs); if (t2) return t2;
    const t1 = pass === 2 ? rw(false) : 0; if (t1) return t1;
    const t3 = splits(sidesOf(facts), true) || cases(sidesOf(facts)) || splits(sidesOf(facts)); if (t3) return t3;
    // the same goal with all calls unfolded, where that stays small
    const u = mk(T.EQL, 0, norm(a), norm(b), D); return u !== G && size(u, 150) < 150 ? fine(p, prove({ ...p, G: u }, d - 1, path)) : 0;
  }
  if (tg(w) === T.ENU) return a1(w) ? lab(a1(a1(w))) : 0;
  if (d <= 0) { deep = true; return 0; }
  
  const back = [...rules(), ...(pass ? best40(new Set(heads(G).flatMap((h) => lawsOf(byHead, h, p.root))), p.root, 40).map(ruleFor) : [])];
  for (const r of back) { const s = new Map<number, number>(); if (matchT(r.C, G, s) || (s.clear(), matchT(r.C, p.G, s)) || (s.clear(), matchT(normC(r), G, s))) { const t = fine(p, args(p, r, s, d, path, facts)); if (t) return t; } }
  if (tg(w) === T.SIG) {
    const ls = labels(w); for (const l of ls ?? [-1]) { const x = l < 0 ? prove({ ...p, low: true, G: a1(w) }, d - 1, path) : lab(l); if (!x) continue; const y = prove({ ...p, low: true, G: ins1(a2(w), x) }, d - (l < 0 ? 1 : 0), path); const all = y && fine(p, mk(T.TUP, qu(w), x, y)); if (all) return all; }
  }
  return splits([p.G], true) || cases([p.G]) || splits([p.G]) || cases(sidesOf(facts)) || splits(sidesOf(facts));
};
// a fact {x == y} of two constructors proves each type w: rewrite with a match that gives w at y, and a unit at x
const clash = (f: Fact, w: number): number => {
  if (tg(f.A) !== T.EQL) return 0; const x = whnf(a1(f.A)), y = whnf(a2(f.A));
  if (!isTup(x) || !isTup(y) || tg(fst(x)) !== T.LAB || tg(fst(y)) !== T.LAB || fst(x) === fst(y)) return 0;
  const D = whnf(a3(f.A)); if (tg(D) !== T.SIG) return 0; const u = nm("()"), U = mk(T.ENU, 0, mk(T.KS, 0, u, 0));
  const J = mk(T.PRJ, 0, mk(T.MAT, 0, a1(fst(y)), mk(T.LAM, 1, w), mk(T.LAM, 1, mk(T.LAM, 1, U))));
  return mk(T.RWT, 0, f.t, app(1, J, mk(T.VAR, 0, 1)), lab(u));
};

// All equations in reach at once: classes of equal terms, closed under calls and evaluation. Each link knows why
type Why = { k: 0 } | { k: 1 } | { k: 2; e: number; E: number }; // the same by evaluation; the same parts; e : {x == y : E}
type Link = { to: number; w: Why; fwd: boolean };
class Eg {
  par = new Map<number, number>(); mem = new Map<number, number[]>(); link = new Map<number, Link>(); sig = new Map<string, number>(); nodes: number[] = []; dirty = true;
  constructor(readonly most: number) {}
  find(t: number): number { let x = t; for (;;) { const p = this.par.get(x); if (p === undefined || p === x) return x; x = p; } }
  add(t: number): number {
    if (this.par.has(t)) return t; if (this.nodes.length >= this.most) return t; spend(2);
    this.par.set(t, t); this.mem.set(t, [t]); this.nodes.push(t); this.dirty = true; const k = tg(t);
    if (k === T.APP) { let f = t; while (tg(f) === T.APP) { this.add(a2(f)); f = a1(f); if (tg(f) === T.APP && !this.par.has(f)) { this.par.set(f, f); this.mem.set(f, [f]); this.nodes.push(f); } } if (!this.par.has(f)) { this.par.set(f, f); this.mem.set(f, [f]); } }
    else if (k === T.TUP) { this.add(a1(t)); this.add(a2(t)); } else if (k === T.SUC) this.add(a2(t));
    return t;
  }
  // t with its normal form beside it
  put(t: number): number { this.add(t); for (const n of [soft(t), norm(t)]) if (n !== t && (n === soft(t) || size(n, 150) < 150)) { this.add(n); this.join(t, n, { k: 0 }); }
    for (let c = soft(t), i = 0; i < 3 && headRef(c) >= 0; i++) { const o = once(c); if (!o || o.hit || size(o.t, 100) >= 100) break; c = softKids(o.t, 40); this.add(c); this.join(t, c, { k: 0 }); } return t; }
  join(x: number, y: number, w: Why): boolean {
    if (!this.par.has(x) || !this.par.has(y)) return false; const a = this.find(x), b = this.find(y); if (a === b) return false;
    let c = x, l = this.link.get(c); this.link.delete(x); const back: [number, Link][] = []; while (l) { back.push([l.to, { to: c, w: l.w, fwd: !l.fwd }]); c = l.to; l = this.link.get(c); } for (const [n, m] of back) this.link.set(n, m);
    this.link.set(x, { to: y, w, fwd: true }); this.par.set(a, b); this.mem.get(b)!.push(...this.mem.get(a)!); this.mem.delete(a); this.dirty = true; return true;
  }
  close(): void {
    while (this.dirty) { this.dirty = false; this.sig.clear();
      for (const t of this.nodes) { const k = tg(t); if (k !== T.APP && k !== T.TUP && k !== T.SUC) continue; spend(1);
        const s = k + "," + qu(t) + "," + (k === T.SUC ? a1(t) : this.find(a1(t))) + "," + this.find(a2(t)), o = this.sig.get(s); if (o === undefined) this.sig.set(s, t); else this.join(o, t, { k: 1 }); } }
  }
  same(x: number, y: number): boolean { return x === y || this.par.has(x) && this.par.has(y) && this.find(x) === this.find(y); }
  // the links from x to y
  path(x: number, y: number): { from: number; l: Link }[] {
    const up = (z: number) => { const r: { from: number; l: Link }[] = []; for (let l = this.link.get(z); l; l = this.link.get(z)) { r.push({ from: z, l }); z = l.to; } return r; };
    const p = up(x), q = up(y); while (p.length && q.length && p[p.length - 1]!.from === q[q.length - 1]!.from) { p.pop(); q.pop(); }
    return [...p, ...q.reverse().map(({ from, l }) => ({ from: l.to, l: { to: from, w: l.w, fwd: !l.fwd } }))];
  }
  // a proof of {ctx(x) == b : D}, when rest proves {ctx(y) == b : D}
  proof(x: number, y: number, D: number): number {
    const steps: { ctx: (z: number) => number; x: number; y: number; l: Link }[] = []; let n = 0;
    const go = (x: number, y: number, ctx: (z: number) => number): void => {
      if (x === y) return; if (++n > 3000) throw new Stop(); spend(1);
      for (const { from, l } of this.path(x, y)) {
        if (l.w.k === 0) continue; if (l.w.k === 2) { steps.push({ ctx, x: from, y: l.to, l }); continue; }
        const f = from, g = l.to, q = qu(f); if (tg(f) === T.SUC) go(a2(f), a2(g), (z) => ctx(suc(a1(f), z))); else { const k = tg(f), g1 = a1(g), f2 = a2(f); go(a1(f), g1, (z) => ctx(mk(k, q, z, f2))); go(f2, a2(g), (z) => ctx(mk(k, q, g1, z))); }
      }
    };
    go(x, y, (z) => z); let p = RFL;
    for (const s of steps.reverse()) { const w = s.l.w as { k: 2; e: number; E: number }; p = mk(T.RWT, 0, s.l.fwd ? symm(w.e, s.x, s.y, w.E) : w.e, mk(T.EQL, 0, s.ctx(mk(T.VAR, 0, 1)), y, D), p); }
    return p;
  }
  // the ways in which the pattern p is the term t, up to the classes
  match(p: number, t: number, s: Map<number, number>, out: Map<number, number>[], most = 6): void {
    spend(1); if (out.length >= most) return;
    if (top(p) <= PL) { if (p === t || this.same(p, t) || this.same(norm(p), t)) out.push(s); return; }
    if (tg(p) === T.FVAR && a1(p) >= PL) { const o = s.get(p); if (o !== undefined) { if (o === t || this.same(o, t)) out.push(s); } else out.push(new Map(s).set(p, t)); return; }
    for (const m of [t, ...(this.mem.get(this.find(t)) ?? []).filter((z) => z !== t && tg(z) === tg(p)).slice(0, 8)]) {
      if (tg(m) !== tg(p) || qu(m) !== qu(p)) continue; const mid: Map<number, number>[] = [];
      if (tg(p) === T.APP || tg(p) === T.TUP) { this.match(a1(p), a1(m), s, mid, most); for (const z of mid) this.match(a2(p), a2(m), z, out, most); }
      else if (tg(p) === T.SUC && a1(m) >= a1(p)) { const u = suc(a1(m) - a1(p), a2(m)); if (a1(m) > a1(p)) this.add(u); this.match(a2(p), u, s, out, most); }
    }
  }
}
const eqOf = (A: number): number => { const w = tg(A) === T.EQL ? A : whnf(A); return tg(w) === T.EQL ? w : 0; };
// a proof of w, which is {a == b} when it is an equation, from the facts and the laws, with that many rounds
const together = (p: P, w: number, facts: Fact[], rounds: number): number => {
  const g = new Eg(rounds ? 300 : 120), eq = tg(w) === T.EQL; if (eq) { g.put(a1(w)); g.put(a2(w)); }
  const say = (e: number, A: number): boolean => { const q = eqOf(A); if (!q) return false; g.put(a1(q)); g.put(a2(q)); return g.join(a1(q), a2(q), { k: 2, e, E: a3(q) }); };
  for (const f of facts) say(f.t, f.A);
  // calls at the values that their arguments have, and constructors that are equal
  const run = (): number => {
    for (let more = true, i = 0; more && i < 4; i++) { more = false; g.close();
      if (eq && g.same(a1(w), a2(w))) return g.proof(a1(w), a2(w), a3(w));
      for (const ms of [...g.mem.values()]) { const cs = ms.filter((m) => isTup(m) && tg(fst(m)) === T.LAB || tg(m) === T.LAB); if (cs.length < 2) continue; const x = cs[0]!;
        for (const y of cs.slice(1)) { if (!isTup(x) || !isTup(y)) continue; const D = conType(g, x, y); if (!D) continue;
          if (fst(x) !== fst(y)) return clash({ t: mk(T.ANN, 0, g.proof(x, y, D), mk(T.EQL, 0, x, y, D)), A: mk(T.EQL, 0, x, y, D) }, w);
          for (const [e, A] of fields(() => g.proof(x, y, D), x, y, D, (u, v) => g.same(u, v))) if (say(e, A)) more = true; } }
      for (const t of [...g.nodes]) { if (tg(t) !== T.APP || headRef(t) < 0) continue; for (let f = t, c = (z: number) => z; tg(f) === T.APP;) { const h = f, x = a2(h), k = c; if (!isTup(x)) { const v = (g.mem.get(g.find(x)) ?? []).find((m) => isTup(m) && tg(fst(m)) === T.LAB); if (v) { const u = k(app(qu(h), a1(h), v)); if (!g.par.has(u)) { g.put(u); more = true; } } } c = (z) => k(app(qu(h), z, a2(h))); f = a1(h); } }
    }
    g.close(); return eq && g.same(a1(w), a2(w)) ? g.proof(a1(w), a2(w), a3(w)) : 0;
  };
  let t = run(); if (t || !rounds) return t;
  const own = [openRule(ref(p.root), typeOf.get(p.root)!, true, ""), ...facts.filter((f) => tg(whnf(f.A)) === T.ALL).map((f) => openRule(f.t, f.A, false, ""))]; const did = new Set<number>();
  for (let i = 0; i < rounds; i++) {
    const hs = new Set(g.nodes.map(headRef)), ls = new Set<number>(); if (pass === 2) for (const h of hs) for (const l of lawsOf(byHead, h, p.root)) ls.add(l);
    const rs = [...own, ...best40(ls, p.root, 80).map(ruleFor).filter((r) => tg(r.C) === T.EQL)], now = [...g.nodes]; let hit = false;
    for (const r of rs) { const C = eqOf(r.C); if (!C) continue;
      for (const side of [a1(C), a2(C)]) for (const pt of new Set([side, soft(side)])) { const h = headRef(pt); if (h < 0) continue; let n = 0;
        for (const u of now) { if (n > 12) break; if (tg(u) !== T.APP || headRef(u) !== h) continue; const ss: Map<number, number>[] = []; g.match(pt, u, new Map(), ss);
          for (const s of ss) { const e = fill(p, r, s, facts, g); if (!e || did.has(e)) continue; did.add(e); n++; const q = at(C, s); if (size(q, 400) >= 400) continue; if (say(e, q)) hit = true; } } } }
    if (!hit) return 0; t = run(); if (t) return t; if (g.nodes.length >= g.most) return 0;
  }
  return 0;
};
// the call of a rule whose premises are in the classes or in the facts
const fill = (p: P, r: Rule, s: Map<number, number>, facts: Fact[], g: Eg): number => {
  for (const x of r.ps) if (!s.has(x.v)) { const A = at(a2(x.v), s); if (top(A) <= PL) continue; const f = facts.find((f) => { const z = new Map(s); if (!matchT(A, f.A, z)) return false; for (const [k, v] of z) s.set(k, v); s.set(x.v, f.t); return true; }); if (!f) { /* a later premise may give it */ } }
  let f = r.e; const vs: number[] = [];
  for (const x of r.ps) { let t = s.get(x.v); if (t === undefined) { const A = at(a2(x.v), s); if (top(A) > PL) return 0; const w = eqOf(A); if (w) { if (g.par.has(a1(w)) || size(w, 200) < 200) { g.put(a1(w)); g.put(a2(w)); g.close(); if (g.same(a1(w), a2(w))) t = mk(T.ANN, 0, g.proof(a1(w), a2(w), a3(w)), A); } } t ??= facts.find((f) => f.A === A || fits(f.A, A))?.t; if (t === undefined) return 0; s.set(x.v, t); } vs.push(t); f = app(x.q, f, t); }
  return r.self && !down(p, vs, r.ps.map((x) => x.q)) ? 0 : f;
};
// the type of two equal constructors: that of a link between them
const conType = (g: Eg, x: number, y: number): number => { for (const { from, l } of g.path(x, y)) { if (l.w.k === 2) { const D = whnf(l.w.E); if (tg(D) === T.SIG && labels(D)?.includes(a1(fst(x)))) return l.w.E; } void from; } return 0; };
// from {c x.. == c y..}: {x == y} for the fields that differ, when the type of a field names no other field
const fields = (e: () => number, x: number, y: number, D: number, eq: (u: number, v: number) => boolean): [number, number][] => {
  const out: [number, number][] = [], w = whnf(D), l = a1(fst(x)); let F = whnf(ins1(a2(w), fst(x))), u = snd(x), v = snd(y), n = 0, pf = 0;
  while (tg(F) === T.SIG && isTup(u) && isTup(v)) {
    const a = fst(u), b = fst(v), A = a1(F);
    if (qu(F) && !eq(a, b)) {
      let t = mk(T.LAM, 1, mk(T.LAM, 1, mk(T.VAR, 0, 1))); const ls: number[] = []; for (let i = 0; i < n; i++) { ls.push(0); }
      for (const _ of ls) t = mk(T.PRJ, 0, mk(T.LAM, 1, t)); t = mk(T.PRJ, 0, t); // the field n, of the pair after the label
      const J = mk(T.PRJ, 0, mk(T.MAT, 0, l, t, mk(T.LAM, 1, mk(T.LAM, 1, a)))); pf ||= mk(T.ANN, 0, e(), mk(T.EQL, 0, x, y, D));
      out.push([mk(T.ANN, 0, mk(T.RWT, 0, pf, mk(T.EQL, 0, a, mk(T.APP, 1, mk(T.ANN, 0, J, mk(T.ALL, 1, D, A)), mk(T.VAR, 0, 1)), A), RFL), mk(T.EQL, 0, a, b, A)), mk(T.EQL, 0, a, b, A)]);
    }
    F = whnf(ins1(a2(F), a)); u = snd(u); v = snd(v); n++;
  }
  return out;
};

// The search over all open defs
type Fail = { s: number; cut: boolean } | null;
class Out extends Error {}
export type Q = { open: number[]; use: number[]; fuel: number };
export type A = { kind: "found" | "none" | "unknown"; bodies: [number, number][]; why: string; notes: string[] };
const concl = (A: number): number => { let t = A; for (;;) { const w = tg(t) === T.ALL ? t : whnf(t); if (tg(w) !== T.ALL) return w; t = ins1(a2(w), fv(PL * 3, a1(w))); } };
const isProof = (k: number) => tg(concl(typeOf.get(k)!)) === T.EQL || tg(concl(typeOf.get(k)!)) === T.SIG && false;
export const solve = (q: Q, laws: number[], show: (t: number) => string): A => {
  USE = q.use; const progs = q.open.filter((k) => !isProof(k)), proofs = q.open.filter(isProof).sort((x, y) => index[x]! - index[y]!);
  for (const k of q.open) { hole[k] = 1; body[k] = -1; }
  const roots = new Map<number, H>(progs.map((k) => [k, { k, root: k, ctx: [], G: typeOf.get(k)!, args: [], nx: 0, d: 0, par: null, from: -1, era: false, ch: null }]));
  const hs = new Map<number, H>(); for (const r of roots.values()) hs.set(r.k, r);
  begin(); limit(1000 + q.fuel / 10); const some = (k: number): Test[] => { try { return testsOf(k); } catch (e) { if (e instanceof Stop) return []; throw e; } };
  const tests = [...proofs, ...laws].flatMap(some).sort((x, y) => size(x.a) + size(x.b) - size(y.a) - size(y.b)); const notes: string[] = [];
  begin(); limit(q.fuel); setRoom(200000 + q.fuel * 4); stuck = []; let L = 2, bestDepth = -1, best: [number, number][] = [], lastD = 0; let nogoods = new Map<string, { ls: [number, string][]; cut: boolean }[]>();
  const near: string[] = []; const snap = () => progs.map((k) => [k, term(roots.get(k)!)] as [number, number]);
  const lit = (k: number, tag: string) => k + "#" + tag;
  const banned = (h: H, c: Choice): number => { for (const n of nogoods.get(lit(h.k, c.tag)) ?? []) if (n.ls.every(([k, t]) => k === h.k || hs.get(k)?.ch?.tag === t)) return setOf(n.ls.map((x) => x[0]).sort((a, b) => a - b)) + (n.cut ? 0.5 : 0); return -1; };
  const filled = (r: H, acc: number[] = []): number[] => { if (r.ch) { acc.push(r.k); for (const s of r.ch.subs) filled(s, acc); } return acc; };
  const firstOpen = (r: H): H | null => { if (!r.ch) return r; for (const s of r.ch.subs) { const o = firstOpen(s); if (o) return o; } return null; };
  // a variable of quantity 1 is used once on each path
  const twice = (h: H, c: Choice): number => {
    if (!c.uses.length) return 0;
    for (let x: H = h, up = h.par; up; x = up, up = up.par) { if (up.ch!.split || up.ch!.tag === "λ") continue; for (const s of up.ch!.subs) if (s !== x) { const f = (g: H): number => { if (!g.ch) return 0; if (g.ch.uses.some((v) => c.uses.includes(v))) return g.k; for (const z of g.ch.subs) { const r = f(z); if (r) return r; } return 0; }; const r = f(s); if (r) return r; } if (up.ch!.uses.some((v) => c.uses.includes(v))) return up.k; }
    return new Set(c.uses).size < c.uses.length ? h.k : 0;
  };
  const go = (i: number): Fail => {
    let h: H | null = null, conf = 0;
    for (; i < tests.length; i++) {
      stat.tests++; const r = runTest(tests[i]!); if (r === 0) continue;
      if (i > bestDepth) { bestDepth = i; best = snap(); }
      if (r === 1) return { s: S.dep, cut: false };
      h = hs.get(S.blk) ?? null; conf = S.dep; if (!h) { h = null; continue; } break;
    }
    if (!h) { if (i > bestDepth) { bestDepth = i; best = snap(); } for (const r of roots.values()) { h = firstOpen(r); if (h) break; } if (h) { const up: number[] = []; for (let u = h.par; u; u = u.par) up.push(u.k); conf = setOf(up.sort((a, b) => a - b)); } }
    if (!h) return finish();
    S.dep = 0; const cs = options(h); conf = uni(conf, S.dep); let cut = false;
    for (const c of cs) {
      if (h.d + c.cost + (c.subs.length && !c.split && c.cost ? 1 : 0) > L) { cut = true; continue; }
      const t = twice(h, c); if (t) { conf = uni(conf, setOf([t].filter((x) => x !== h!.k))); continue; }
      const b = banned(h, c); if (b >= 0) { stat.cuts++; const s = Math.floor(b); if (b !== s) cut = true; conf = uni(conf, setOf(elems(s).filter((x) => x !== h!.k))); continue; }
      for (const s of c.subs) { hs.set(s.k, s); s.ch = null; } const p = tainted.length;
      h.ch = c; body[h.k] = close(h.ctx, c.build(c.subs.map(holeAt))); stat.fills++;
      const r = go(i); if (!r) return null;
      h.ch = null; body[h.k] = -1; untaint(p, h.k); cut ||= r.cut;
      if (!elems(r.s).includes(h.k)) { stat.jumps++; return { s: r.s, cut }; }
      conf = uni(conf, setOf(elems(r.s).filter((x) => x !== h!.k)));
    }
    const ls = elems(conf).map((k) => [k, hs.get(k)?.ch?.tag ?? ""] as [number, string]);
    if (ls.length && ls.length <= 12 && ls.every((x) => x[1])) for (const [k, t] of ls) { const e = lit(k, t), n = nogoods.get(e) ?? []; n.push({ ls, cut }); nogoods.set(e, n); }
    return { s: conf, cut };
  };
  let done: [number, number][] = [], first: { done: [number, number][]; at: number } | null = null, other = "";
  const verify = (k: number, t: number): string => { const old = body[k]!; try { check(t, 0, 0, typeOf.get(k)!); if (!isLive(k, t)) return "it does not go down on an argument, or it uses a variable twice"; return ""; } catch (e) { if (e instanceof No) return e.message; throw e; } finally { body[k] = old; } };
  // an input at which two bodies differ
  const differ = (x: [number, number][], y: [number, number][]): string => {
    for (const k of progs) { const run = (z: [number, number][], xs: number[]) => { const old = progs.map((p) => body[p]!); for (const [p, t] of z) if (roots.has(p)) body[p] = t; clearSoft(); clear0(); const v = norm(xs.reduce((f, a) => app(1, f, a), body[k]!)); progs.forEach((p, i) => { body[p] = old[i]!; }); clearSoft(); clear0(); return v; };
      let A = typeOf.get(k)!, tup: number[][] = [[]]; for (;;) { const w = whnf(A); if (tg(w) !== T.ALL) break; if (occurs(a2(w), mk(T.VAR, 0, 0))) return ""; const vs = vals(a1(w), 3).slice(0, 6); tup = tup.flatMap((u) => vs.map((v) => [...u, v])).slice(0, 36); A = a2(w); }
      for (const u of tup) { const a = run(x, u), b = run(y, u); if (a !== b) return `${nice(k)}(${u.map(show).join(", ")}) is ${show(a)} here, but ${show(b)} in another body that passes too: ${show(y.find((z) => z[0] === k)![1])}`; } }
    return "";
  };
  const finish = (): Fail => {
    stat.cands++; const all = [...roots.values()].flatMap((r) => filled(r)).sort((a, b) => a - b);
    done = snap().map(([k, t]) => [k, t]);
    const keep = progs.map((k) => body[k]!);
    try {
      for (const [k, t] of done) body[k] = t; clearSoft(); S.fixed = true;
      for (const [k, t] of done) { const why = verify(k, t); if (why) { notes.push(`${nice(k)} = ${show(t)}: refused, ${why}`); return { s: setOf(filled(roots.get(k)!).sort((a, b) => a - b)), cut: false }; } }
      failed = new Map(); proven = new Map(); rulesOf = new Map(); normCs = new Map();
      const got: [number, number][] = [];
      for (const k of proofs) {
        let t = 0; greedy = null; stuck = []; const top0 = progs.length ? 5 : 12;
        const room = Math.max(3000, q.fuel - count().steps), from = count().steps;
        if (!SKIP.includes("r")) for (const x of replays(k)) if (!verify(k, x)) { t = x; stat.replays++; break; }
        for (const [ps, tight, share] of [[0, false, SHARE], [2, true, 0.45], [2, false, Infinity]] as [number, boolean, number][]) { if (t) break; if (SKIP.includes(tight ? "n" : String(ps))) continue; pass = ps; narrow = tight; failed = new Map(); rulesOf = new Map(); normCs = new Map(); until = from + room * share;
          deep = true; for (let d = 0; d <= top0 && !t && deep && !late(); d++) { lastD = d; deep = false; stuck = []; t = prove({ root: k, ctx: [], G: typeOf.get(k)!, args: [], nx: 0 }, d, []); } }
        narrow = false;
        if (!t && greedy) { const g = greedy as { v: V; t: number; p: P }; notes.push(`${nice(k)}: a step of a proof uses ${show(g.v.v)} : ${show(ty(g.v))} ${g.v.q ? "more than once" : "though it is erased"}: ${show(g.t)}. It would pass with ${g.v.q ? "+" : "no -"} on it`); }
        if (!t) { near.push(done.map(([k, t]) => `${nice(k)} = ${show(t)}`).join("; ") + ` passes all ${tests.length} tests, but no proof of ${nice(k)} was found`); return { s: setOf(all), cut: true }; }
        const why = verify(k, t); if (why) { notes.push(`${nice(k)}: the found proof was refused: ${why}: ${show(t)}`); return { s: setOf(all), cut: true }; }
        got.push([k, t]);
      }
      done.push(...got); if (!progs.length) return null;
      if (!first) { first = { done, at: count().steps }; limit(Math.min(q.fuel, first.at * 4 + 20000)); return { s: setOf(all), cut: true }; }
      other = differ(first.done, done); return other ? null : { s: setOf(all), cut: true };
    } finally { progs.forEach((k, i) => { body[k] = keep[i]!; }); clearSoft(); S.fixed = false; }
  };
  const keepLeft = () => { const seen = new Set<string>(); leftOver = []; for (const { p } of stuck) { if (leftOver.length >= 200) break; if (size(p.G, 120) >= 120) continue;
    // the goal as a law of its own: over the variables that it names; and once more with the equations that speak of only these
    const need = new Set<number>(); const all = (t: number) => { for (const v of p.ctx) if (!need.has(v.v) && occurs(t, v.v)) { need.add(v.v); all(ty(v)); } }; all(p.G);
    const eqs = p.ctx.filter((v) => !need.has(v.v) && tg(whnf(ty(v))) === T.EQL && p.ctx.every((u) => need.has(u.v) || !occurs(ty(v), u.v)));
    for (const more of eqs.length ? [false, true] : [false]) { let g = p.G; for (const v of [...p.ctx].reverse()) if (need.has(v.v) || more && eqs.includes(v)) g = mk(T.ALL, v.q, ty(v), abst(g, v.v, 0)); if (loose(g) || top(g) || size(g, 200) >= 200) continue; const tree = ser(g), key = JSON.stringify(tree); if (!seen.has(key)) { seen.add(key); leftOver.push({ key, tree, size: size(g, 200), text: pretty(g) }); } } } };
  const goalNotes = () => { const seen = new Set<number>(); for (const { p } of stuck.sort((x, y) => y.d - x.d)) { if (seen.has(p.G) || seen.size >= 3) continue; seen.add(p.G); notes.push(`left to prove: ${show(p.G)}` + (p.ctx.length ? `  with ${p.ctx.map((v) => show(v.v) + " : " + show(ty(v))).join(", ")}` : "")); } };
  try {
    for (;; L += 1) {
      const r = go(0); const f = first as { done: [number, number][] } | null; if (f && (!r || L > 12 || !r.cut)) return { kind: "found", bodies: f.done, why: other && "not pinned down: " + other, notes }; if (!r) return { kind: "found", bodies: done, why: "", notes };
      if (r.s === 0 && !r.cut) { const t = tests.find((t) => runTest(t) === 1); goalNotes(); keepLeft(); return { kind: t ? "none" : "unknown", bodies: [], why: t ? `${nice(t.law)} is false at ${t.at.map(show).join(", ") || "()"}: ${show(norm(t.a))} is not ${show(norm(t.b))}` : "no body passes the tests", notes }; }
      if (!progs.length || near.length > 40) break;
      nogoods = new Map([...nogoods].map(([k, n]) => [k, n.filter((x) => !x.cut)]));
    }
    goalNotes(); keepLeft();
  } catch (e) { if (!(e instanceof Stop || e instanceof Full || e instanceof RangeError)) throw e; setRoom(1e9); notes.push(`the fuel ended at size ${L}`); limit(1e12); const f = first as { done: [number, number][] } | null; if (f) return { kind: "found", bodies: f.done, why: other && "not pinned down: " + other, notes }; if (stuck.length) { goalNotes(); keepLeft(); } }
  return { kind: "unknown", bodies: best, why: near[0] ?? `the best partial passes ${Math.max(0, bestDepth)} of ${tests.length} tests`, notes };
};
// drops what a weak head of the book remembers of the filled bodies
const clear0 = () => { nfm = new Map(); sfm = new Map(); vhm = new Map(); plain = new Map(); };
const clearSoft = () => { nfm = new Map(); sfm = new Map(); vhm = new Map(); plain = new Map(); forget(); };

// To read
export const pretty = (t0: number): string => {
  let n = 0, c = 0; const go = (t: number, vs: string[]): string => { if (++c > 600) return "…";
    const g = (x: number) => go(x, vs);
    switch (tg(t)) {
      case T.VAR: return vs[vs.length - 1 - a1(t)] ?? "#" + a1(t);
      case T.FVAR: return "v" + a1(t); case T.REF: { const s = names[a1(t)]!; return s[0] === "?" ? "?" : nice(a1(t)).split(":").pop()!; }
      case T.LAB: return a1(t) === nm("()") ? "()" : "." + nice(a1(t)).split(":").pop(); case T.RFL: return "{==}"; case T.EFQ: return "λ{}"; case T.TYP: return "*";
      case T.APP: { const xs: string[] = []; let f = t; while (tg(f) === T.APP) { if (qu(f)) xs.unshift(g(a2(f))); f = a1(f); } const k = tg(f); const s = g(f); if (k === T.REF && s === "?") return "?"; if (k === T.PRJ || k === T.MAT) return `match ${xs[0]} { ${arms(f, vs).join("; ")} }${xs.length > 1 ? "(" + xs.slice(1).join(", ") + ")" : ""}`; return `${s}(${xs.join(", ")})`; }
      case T.TUP: { if (tg(a1(t)) === T.LAB) { const xs: string[] = []; let r = a2(t); while (tg(r) === T.TUP) { xs.push(g(a1(r))); r = a2(r); } if (tg(r) === T.SUC) xs.push(g(r)); const l = nice(a1(a1(t))).split(":").pop()!; return l === "Zero" ? "0n" : `${l}{${xs.join(", ")}}`; } return `(${g(a1(t))}, ${g(a2(t))})`; }
      case T.SUC: { const r = g(a2(t)); return r === "0n" ? a1(t) + "n" : `${a1(t)}n+${r}`; }
      case T.LAM: { const x = "abcdefghijklmnopqrstuvwxyz"[n++ % 26]! + (n > 26 ? Math.floor((n - 1) / 26) : ""); return `${qu(t) ? "" : "-"}${x} => ${go(a1(t), [...vs, x])}`; }
      case T.PRJ: case T.MAT: return `λ{ ${arms(t, vs).join("; ")} }`;
      case T.EQL: return `{${g(a1(t))} == ${g(a2(t))}}`; case T.ANN: return g(a1(t)); case T.RWT: return `%${g(a1(t))}; ${g(a3(t))}`;
      case T.ALL: { const x = "abcdefghijklmnopqrstuvwxyz"[n++ % 26]!; return `∀${x}:${g(a1(t))}. ${go(a2(t), [...vs, x])}`; } case T.SIG: return "Σ.."; case T.ENU: return "<..>";
    }
    return "_";
  };
  const arms = (f: number, vs: string[]): string[] => {
    if (tg(f) === T.PRJ && tg(a1(f)) !== T.MAT) { const e = (u: number, vs: string[], xs: string[]): string => { if (++c > 600) return "…"; if (tg(u) === T.PRJ && tg(a1(u)) === T.LAM) { const x = "abcdefghijklmnopqrstuvwxyz"[n++ % 26]!; return e(a1(a1(u)), [...vs, x], [...xs, x]); } if (tg(u) === T.MAT && a1(u) === nm("()")) return `${xs.join(", ")} -> ${go(a2(u), vs)}`; return `${xs.join(", ")} -> ${go(u, vs)}`; }; return ["(" + e(f, vs, []) + ")"]; }
    const out: string[] = []; let m = tg(f) === T.PRJ ? a1(f) : f;
    while (tg(m) === T.MAT) { let u = a2(m), xs: string[] = [], ws = vs; while (tg(u) === T.PRJ && tg(a1(u)) === T.LAM) { const x = "abcdefghijklmnopqrstuvwxyz"[n++ % 26]!; xs.push(x); ws = [...ws, x]; u = a1(a1(u)); } if (tg(u) === T.MAT && a1(u) === nm("()")) u = a2(u); out.push(`${nice(a1(m)).split(":").pop()}${xs.length ? "{" + xs.join(", ") + "}" : ""} -> ${go(u, ws)}`); m = a3(m); }
    return out;
  };
  return go(t0, []);
};

// A question on a book: open these defs, and find them again
export const valsAt = (y: number, d: number) => vals(y, d), normal = (t: number) => norm(t);
export const setup = (file: string): void => {
  load(readFileSync(file)); for (const d of defs) if (!typeOf.has(d.k)) typeOf.set(d.k, d.T);
  freeze(); for (const s of ["add", "sub", "mul", "double", "cmp"]) for (const d of defs) if (nice(d.k).endsWith("Nat." + s)) FAST.add(d.k);
  enter(defs.map((d) => d.k));
};
const enter = (ks: number[]): void => {
  let n = 0; const ds = ks.map((k) => defs[index[k]!]!);
  for (const d of ds) {
    let z = d.T, eq = false; while (tg(z) === T.ALL) { eq ||= tg(a1(z)) === T.EQL; z = a2(z); }
    const put = (m: Map<number, number[]>, hs: number[]) => { for (const h of new Set(hs)) if (h >= 0) { const l = m.get(h) ?? []; l.push(d.k); m.set(h, l); } };
    if (tg(z) !== T.EQL && headRef(z) < 0) continue; begin(); limit(3000); setRoom(100000); const two = (f: () => number[]): number[] => { try { return f(); } catch { return []; } };
    if (tg(z) !== T.EQL) { put(byHead, [headRef(z)]); continue; }
    const r = openRule(ref(d.k), d.T, false, ""), C = r.C, raw = [headRef(a1(z)), headRef(a2(z))]; put(byHead, [...raw, ...two(() => [headRef(soft(a1(C))), headRef(soft(a2(C))), ...heads(a1(C)), ...heads(a2(C))])]);
    if (eq && (tg(a1(z)) === T.VAR || tg(a2(z)) === T.VAR)) put(fwd, r.ps.flatMap((x) => { const X = a2(x.v); return tg(X) === T.EQL ? [headRef(a1(X)), headRef(a2(X)), ...two(() => [headRef(soft(a1(X))), headRef(soft(a2(X))), ...heads(a1(X)), ...heads(a2(X))])] : []; }));
    if (++n % 500 === 0) { clear(); clearSoft(); rulesOf = new Map(); normCs = new Map(); }
  }
  begin(); limit(1e9); setRoom(1e9); clear(); clearSoft(); rulesOf = new Map(); normCs = new Map(); likeFor = -1; topFor = -1; learn(ds.filter((d) => { let z = d.T; while (tg(z) === T.ALL) z = a2(z); return tg(z) === T.EQL; }).map((d) => d.k));
};
export const ask = (open: string[], use: string[], laws: string[], fuel: number): A & { ms: number } => {
  const by = (s: string) => { const d = defs.find((d) => nice(d.k) === s || nice(d.k).endsWith(":" + s)); if (!d) throw new Error("no def " + s); return d.k; };
  return askK(open.map(by), use.map(by), laws.map(by), fuel);
};
export const eqProofs = () => defs.filter((d) => !d.o && isProof(d.k) && body[d.k]! >= 0 && typeOf.get(d.k) === d.T).map((d) => d.k);
export const askK = (ks: number[], use: number[], laws: number[], fuel: number): A & { ms: number } => {
  begin(); limit(1e9); asked = new Set(); narrow = false;
  const old = ks.map((k) => body[k]!); clear(); clearSoft(); valm = new Map(); rulesOf = new Map(); normCs = new Map(); proven = new Map(); failed = new Map(); stuck = []; valm = new Map();
  for (const k of Object.keys(stat) as (keyof typeof stat)[]) stat[k] = 0; const t0 = performance.now();
  const r = solve({ open: ks, use, fuel }, laws, pretty); const ms = performance.now() - t0; ks.forEach((k, i) => { hole[k] = 0; body[k] = old[i]!; });
  if (r.kind === "found") { S.fixed = false; forget(); clearKeep(); for (const [k, t] of r.bodies) body[k] = t; limit(1e9); try { for (const [k, t] of r.bodies) { check(t, 0, 0, typeOf.get(k)!); if (!isLive(k, t)) throw new Error("live"); } } catch (e) { r.why = "WRONG ANSWER " + (e as Error).message; } ks.forEach((k, i) => { body[k] = old[i]!; }); clearKeep(); }
  return { ...r, ms };
};
if (import.meta.main) {
  setup(process.argv[2]!); const qs = readFileSync(process.argv[3]!, "utf8").split("\n").filter((l) => l && l[0] !== "#");
  for (const l of qs) { const [o, u, w] = l.split("|").map((x) => x.trim().split(/[ ,]+/).filter(Boolean)); const f = Number(process.env.FUEL ?? 3e6);
    try { const r = ask(o!, u ?? [], w ?? [], f); console.log(`${r.kind.toUpperCase()} ${o!.join(" + ")}  ${r.ms.toFixed(1)} ms  [${count().steps} steps, ${stat.fills} fills, ${stat.tests} tests, ${stat.cuts} cut, ${stat.jumps} jumps, ${stat.cands} candidates, ${stat.goals} goals]`);
      if (r.why) console.log("   " + r.why.slice(0, 400)); for (const [k, t] of r.bodies) console.log(`   ${nice(k).split(":").pop()} = ${pretty(t).slice(0, 400)}`); if (r.kind !== "found" || process.env.NOTES) for (const n of r.notes.slice(0, 5)) console.log("   - " + n.slice(0, 400)); } catch (e) { console.log("ERR", l, (e as Error).stack?.slice(0, 700)); } }
}
