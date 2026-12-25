// The check, on the store. Scratch prototype, no proofs
import { T, R, mk, names, defs, parse, lab, T1, T2, QS, RFL, Q0L, Q1L, Q2L, CAP, N, MARK, freeze, drop, suc, isTup, fst, snd, qt, SL, UL, nm, type Def } from "./store.ts";
let BUDGET = Number(process.env.BUDGET ?? 3e6); export const limit = (n: number) => { BUDGET = n; };
export class Stop extends Error {}
export class No extends Error {}
export const no = (w: string): never => { throw new No(w); };
let steps = 0; const tick = () => { if (++steps > BUDGET) throw new Stop(); };

// Lossy cache of the operations: (op, a, b, c) -> result
let gen = 0; const KB = Number(process.env.KB ?? 17), K = new Int32Array(5 << KB);
const slotOf = (o: number, a: number, b: number, c: number) => { let h = Math.imul(a, 0x9e3779b1) ^ Math.imul(b, 0x85ebca6b) ^ Math.imul(c * 8 + o, 0xc2b2ae35); h ^= h >>> 15; return (Math.imul(h, 0x27d4eb2f) >>> (32 - KB)) * 5; };

// t with its free indexes from d on replaced by the values of env, which have no free index
export const inst = (t: number, env: number, d: number): number => {
  if (R[((t) << 3) + 4]! <= d) return t;
  const k = (R[(t) << 3]! & 255);
  if (k === T.VAR) { let i = R[((t) << 3) + 1]! - d; while (i-- > 0) env = R[((env) << 3) + 2]!; return R[((env) << 3) + 1]!; }
  const s = slotOf(1, t, env, d);
  if (K[s] === t && K[s + 1] === env && K[s + 2] === d && K[s + 3] === gen + 1) return K[s + 4]!;
  tick();
  const r = map(t, k, inst, env, d);
  K[s] = t; K[s + 1] = env; K[s + 2] = d; K[s + 3] = gen + 1; K[s + 4] = r; return r;
};
type Op = (t: number, x: number, d: number) => number;
const map = (t: number, k: number, f: Op, x: number, d: number): number => {
  const a = R[((t) << 3) + 1]!, b = R[((t) << 3) + 2]!, c = R[((t) << 3) + 3]!, q = (R[(t) << 3]! >> 8);
  switch (k) {
    case T.ANN: case T.MIN: case T.APP: case T.TUP: return mk(k, q, f(a, x, d), f(b, x, d));
    case T.ALL: case T.SIG: case T.LET: return mk(k, q, f(a, x, d), f(b, x, d + 1));
    case T.LAM: return mk(k, q, f(a, x, d + 1));
    case T.SUC: return suc(a, f(b, x, d));
    case T.TYP: case T.PRJ: return mk(k, q, f(a, x, d));
    case T.MAT: return mk(k, q, a, f(b, x, d), f(c, x, d));
    case T.EQL: return mk(k, q, f(a, x, d), f(b, x, d), f(c, x, d));
    case T.RWT: return mk(k, q, f(a, x, d), f(b, x, d + 2), f(c, x, d));
  }
  return t;
};
// the variable v as the index d
export const abst = (t: number, v: number, d: number): number => {
  if (t === v) return mk(T.VAR, 0, d);
  if (R[((t) << 3) + 5]! <= R[((v) << 3) + 1]!) return t;
  const s = slotOf(2, t, v, d);
  if (K[s] === t && K[s + 1] === v && K[s + 2] === d && K[s + 3] === gen + 2) return K[s + 4]!;
  tick(); const r = map(t, (R[(t) << 3]! & 255), abst, v, d);
  K[s] = t; K[s + 1] = v; K[s + 2] = d; K[s + 3] = gen + 2; K[s + 4] = r; return r;
};
// P[(r #1, #0)], where P has the one free index d
const pair = (t: number, r: number, d: number): number => {
  if (R[((t) << 3) + 4]! <= d) return t;
  if ((R[(t) << 3]! & 255) === T.VAR) return mk(T.TUP, r, mk(T.VAR, 0, d + 1), mk(T.VAR, 0, d));
  const s = slotOf(3 + r, t, 0, d);
  if (K[s] === t && K[s + 1] === 0 && K[s + 2] === d && K[s + 3] === gen + 3 + r) return K[s + 4]!;
  tick(); const y = map(t, (R[(t) << 3]! & 255), pair, r, d);
  K[s] = t; K[s + 1] = 0; K[s + 2] = d; K[s + 3] = gen + 3 + r; K[s + 4] = y; return y;
};
export const env1 = (v: number, e = 0) => mk(T.ENV, 0, v, e);
export const ins1 = (t: number, v: number) => R[((t) << 3) + 4]! ? inst(t, env1(v), 0) : t;

// What a def used: 1 the body of the name, 2 its type. The nursery dies with the def, so no result of another def hides a use
const seen = new Int32Array(1 << 20); let mark = 0; let used: number[] = [];
const read = (k: number, w: number) => { if (seen[k]! >> 2 !== mark) { seen[k] = mark << 2; } if (!(seen[k]! & w)) { seen[k] |= w; used.push(k * 4 + w); } };
// Holes: open defs. A run notes which filled ones it used (dep, a set) and which open one stopped it
export const hole = new Uint8Array(1 << 20);
const sets: number[][] = [[]], setIx = new Map<string, number>([["", 0]]), uniM = new Map<number, number>();
export const setOf = (xs: number[]): number => { const s = xs.join(); let i = setIx.get(s); if (i === undefined) { i = sets.length; sets.push(xs); setIx.set(s, i); } return i; };
export const elems = (s: number): number[] => sets[s]!;
export const uni = (a: number, b: number): number => {
  if (a === b || !b) return a; if (!a) return b; if (a > b) { const c = a; a = b; b = c; }
  const k = a * 0x4000000 + b; let r = uniM.get(k);
  if (r === undefined) { r = setOf([...new Set([...sets[a]!, ...sets[b]!])].sort((x, y) => x - y)); uniM.set(k, r); } return r;
};
export const S = { dep: 0, blk: -1, touch: 0, fixed: false }; // fixed: no hole changes until forget()
let tDep: number[] = [0], tBlk: number[] = [-1]; export let tainted: number[] = [];
const taintOf = (t: number) => R[(t << 3) + 7]!;
const taint = (t: number, d: number, b: number) => { const i = tDep.length; tDep.push(d); tBlk.push(b); R[(t << 3) + 7] = i; tainted.push(t); };
// after the hole k is open again: forget what used it, from the place p of the list on
export const untaint = (p: number, k: number): void => {
  let w = p; for (let i = p; i < tainted.length; i++) { const t = tainted[i]!, x = taintOf(t); if (!x) continue; if (sets[tDep[x]!]!.includes(k)) { R[(t << 3) + 6] = 0; R[(t << 3) + 7] = 0; } else tainted[w++] = t; }
  tainted.length = w;
};
// Evaluation
export const body = new Int32Array(1 << 20).fill(-1), type = new Int32Array(1 << 20).fill(-1);
let bookW: number[] = []; // the rows of the book with a weak head
export const takes = (t: number) => { const k = (R[(t) << 3]! & 255); return k === T.LAM || k === T.PRJ || k === T.MAT || k === T.EFQ; };
export const isNode = (t: number) => { if ((R[(t) << 3]! & 255) !== T.APP) return takes(t); const x = R[((t) << 3) + 2]!; if ((R[(x) << 3]! & 255) !== T.VAR && (R[(x) << 3]! & 255) !== T.FVAR) return false; while ((R[(t) << 3]! & 255) === T.APP) t = R[((t) << 3) + 1]!; return takes(t); };
export const live = (q: number) => q !== 0, fld = (r: number, q: number) => r === 1 ? q : r;
const qmin = (a: number, b: number): number => {
  const la = (R[(a) << 3]! & 255) === T.LAB ? R[((a) << 3) + 1]! : -1, lb = (R[(b) << 3]! & 255) === T.LAB ? R[((b) << 3) + 1]! : -1;
  return la === Q2L ? b : lb === Q2L ? a : la === Q0L ? a : lb === Q0L ? b : la === Q1L && lb === Q1L ? a : mk(T.MIN, 0, a, b);
};
const fast = new Uint8Array(1 << 20); // the defs of numbers whose steps are taken many at once
const FAST = ["Nat.add", "Nat.double", "Nat.cmp", "Nat.sub", "Nat.mul"]; FAST.forEach((s, i) => { fast[nm(s)] = i + 1; });
const ZERO = mk(T.TUP, 1, lab(nm("Zero")), UL);
// the reduct of the call of h, whose arguments it takes from xs; 0 when there is none that is fast
const jump = (f: number, h: number, xs: number[]): number => {
  const n = xs.length; if (n < (f === 2 ? 2 : 4)) return 0;
  const x = whnf(xs[n - 1]!); if ((R[(x) << 3]! & 255) !== T.SUC) return 0;
  const q = xs[n - 2]!, k = R[((x) << 3) + 1]!, r = R[((x) << 3) + 2]!;
  if (f === 2) { xs.length = n - 2; return suc(k < 1 << 29 ? 2 * k : 2, mk(T.APP, q, h, k < 1 << 29 ? r : fst(snd(x)))); }
  const y = xs[n - 3]!, p = xs[n - 4]!;
  if (f === 1) { xs.length = n - 4; return suc(k, mk(T.APP, p, mk(T.APP, q, h, r), y)); }
  const w = whnf(y); if ((R[(w) << 3]! & 255) !== T.SUC) return 0;
  const m = R[((w) << 3) + 1]!, s = R[((w) << 3) + 2]!;
  if (f === 5) { if (s !== ZERO || k * m >= 1 << 30) return 0; xs.length = n - 4; return suc(k * m, mk(T.APP, p, mk(T.APP, q, h, r), w)); }
  const c = Math.min(k, m); xs[n - 1] = suc(k - c, r); xs[n - 3] = suc(m - c, s); return h;
};
export let unfolds = 0, whnfs = 0;
export const whnf = (t0: number): number => {
  const m = R[(t0 << 3) + 6]!; let h = t0;
  if (m) {
    const x = R[(t0 << 3) + 7]!; if (!x) { S.blk = -1; return m; }
    S.touch++; const b = tBlk[x]!, d = tDep[x]!;
    if (b < 0 || body[b]! < 0) { S.dep = uni(S.dep, d); S.blk = b; return m; }
    const d0 = S.dep; S.dep = d; h = ev(m); return done(t0, h, d0); // the hole that stopped it is filled: go on from there
  }
  switch (R[t0 << 3]! & 255) { case T.APP: case T.REF: case T.ANN: case T.LET: case T.RWT: case T.MIN: case T.FVAR: break; default: S.blk = -1; return t0; }
  const d0 = S.dep; S.dep = 0; h = ev(t0); return done(t0, h, d0);
};
const done = (t0: number, h: number, d0: number): number => {
  const k = R[h << 3]! & 255; if (k !== T.APP && k !== T.REF && k !== T.RWT && k !== T.MIN) S.blk = -1;
  if (t0 < MARK) bookW.push(t0); if (h < MARK) bookW.push(h);
  const p = t0 << 3, q = h << 3, c = S.dep || S.blk >= 0; R[p + 6] = h; R[p + 7] = 0; if (c) taint(t0, S.dep, S.blk);
  if (h !== t0) { R[q + 6] = h; R[q + 7] = 0; if (c && (k === T.APP || k === T.REF || k === T.RWT || k === T.MIN)) taint(h, S.dep, S.blk); }
  S.dep = uni(d0, S.dep); return h;
};
const ev = (t0: number): number => {
  tick(); whnfs++; S.blk = -1;
  let h = t0; const xs: number[] = []; // q and argument, the next one last
  loop: for (;;) switch ((R[(h) << 3]! & 255)) {
    case T.APP: xs.push((R[(h) << 3]! >> 8), R[((h) << 3) + 2]!); h = R[((h) << 3) + 1]!; break;
    case T.ANN: h = R[((h) << 3) + 1]!; break;
    case T.LET: h = ins1(R[((h) << 3) + 2]!, R[((h) << 3) + 1]!); break;
    case T.FVAR: if (R[((h) << 3) + 3]!) { h = R[((h) << 3) + 3]!; break; } break loop;
    case T.RWT: { const e = whnf(R[((h) << 3) + 1]!); if (e === RFL) { h = R[((h) << 3) + 3]!; break; } if (e !== R[((h) << 3) + 1]!) h = mk(T.RWT, 0, e, R[((h) << 3) + 2]!, R[((h) << 3) + 3]!); break loop; }
    case T.MIN: { const r = qmin(whnf(R[((h) << 3) + 1]!), whnf(R[((h) << 3) + 2]!)); if (r === h || (R[(r) << 3]! & 255) === T.MIN) { h = r; break loop; } h = r; break; }
    case T.REF: {
      const v = body[R[((h) << 3) + 1]!]!; if (v < 0) { S.blk = -1; if (hole[R[(h << 3) + 1]!]) { S.touch++; S.blk = R[(h << 3) + 1]!; } break loop; } if (hole[R[(h << 3) + 1]!]) { S.touch++; S.dep = uni(S.dep, setOf([R[(h << 3) + 1]!])); } read(R[((h) << 3) + 1]!, 1);
      const f = fast[R[((h) << 3) + 1]!]!; if (f) { const y = jump(f, h, xs); if (y) { unfolds++; tick(); S.blk = -1; h = y; break; } }
      // the walk of the case tree; ys: the arguments that are left
      let t = v, e = 0; const ys = xs.slice(); let ok = true;
      walk: for (;;) switch ((R[(t) << 3]! & 255)) {
        case T.LAM: if (!ys.length) { ok = false; break walk; } e = env1(ys.pop()!, e); ys.pop(); t = R[((t) << 3) + 1]!; break;
        case T.PRJ: { if (!ys.length) { ok = false; break walk; } const x = whnf(ys.pop()!), q = ys.pop()!; if (((R[(x) << 3]! & 255)) === T.SUC) { // n+y: many rounds at once
          let n = R[((x) << 3) + 1]!, u = t, c = 0;
          while (c < n && (R[u << 3]! & 255) === T.PRJ) { const m = R[(u << 3) + 1]!; if ((R[m << 3]! & 255) !== T.MAT || lab(R[(m << 3) + 1]!) !== SL) break; const p = R[(m << 3) + 2]!; if ((R[p << 3]! & 255) !== T.PRJ) break; u = R[(p << 3) + 1]!; c++; }
          if (c) { for (let i = 0; i < c; i++) ys.push(q, UL); ys.push(q, suc(n - c, R[((x) << 3) + 2]!)); t = u; break; }
        }
        if (!isTup(x)) { ok = false; break walk; } ys.push(q, snd(x), fld(qt(x), q), fst(x)); t = R[((t) << 3) + 1]!; break; }
        case T.MAT: { if (!ys.length) { ok = false; break walk; } const x = whnf(ys.pop()!); if ((R[(x) << 3]! & 255) !== T.LAB) { ok = false; break walk; } if (R[((x) << 3) + 1]! === R[((t) << 3) + 1]!) { ys.pop(); t = R[((t) << 3) + 2]!; } else { ys.push(x); t = R[((t) << 3) + 3]!; } break; }
        case T.EFQ: ok = false; break walk;
        case T.APP: if (isNode(t)) { let i = R[((R[((t) << 3) + 2]!) << 3) + 1]!, f = e; while (i-- > 0) f = R[((f) << 3) + 2]!; ys.push((R[(t) << 3]! >> 8), R[((f) << 3) + 1]!); t = R[((t) << 3) + 1]!; break; } break walk;
        default: break walk;
      }
      if (!ok) break loop;
      unfolds++; tick(); S.blk = -1; xs.length = 0; for (const y of ys) xs.push(y); h = inst(t, e, 0); break;
    }
    case T.LAM: { let e = 0; while ((R[(h) << 3]! & 255) === T.LAM && xs.length) { e = env1(xs.pop()!, e); xs.pop(); h = R[((h) << 3) + 1]!; } if (!e) break loop; h = inst(h, e, 0); break; }
    case T.PRJ: { if (!xs.length) break loop; const x = whnf(xs[xs.length - 1]!); if (!isTup(x)) break loop; xs.pop(); const q = xs.pop()!; xs.push(q, snd(x), fld(qt(x), q), fst(x)); h = R[((h) << 3) + 1]!; break; }
    case T.MAT: { if (!xs.length) break loop; const x = whnf(xs[xs.length - 1]!); if ((R[(x) << 3]! & 255) !== T.LAB) break loop; if (R[((x) << 3) + 1]! === R[((h) << 3) + 1]!) { xs.length -= 2; h = R[((h) << 3) + 2]!; } else { xs[xs.length - 1] = x; h = R[((h) << 3) + 3]!; } break; }
    default: break loop;
  }
  for (let i = xs.length - 1; i > 0; i -= 2) h = mk(T.APP, xs[i - 1], h, xs[i]);
  return h;
};

// Equality
 export let convs = 0;
export const fv = (l: number, ty: number, v = 0) => mk(T.FVAR, 0, l, ty, v);
export const headOf = (t: number) => { while ((R[(t) << 3]! & 255) === T.APP) t = R[((t) << 3) + 1]!; return t; };
const spine = (a: number, b: number): boolean => { // calls of one def, argument by argument
  for (;;) {
    if (a === b) return true;
    if ((R[(a) << 3]! & 255) !== T.APP || (R[(b) << 3]! & 255) !== T.APP || (R[(a) << 3]! >> 8) !== (R[(b) << 3]! >> 8)) return false;
    if (!conv(R[((a) << 3) + 2]!, R[((b) << 3) + 2]!)) return false; a = R[((a) << 3) + 1]!; b = R[((b) << 3) + 1]!;
  }
};
export const conv = (a: number, b: number): boolean => {
  if (a === b) return true;
  if (a > b) { const c = a; a = b; b = c; }
  const s = slotOf(6, a, b, 0); if (K[s] === a && K[s + 1] === b && K[s + 3] === gen + 8) return K[s + 4] === 1;
  tick(); convs++;
  const h = S.touch, r = conv0(a, b); if (h !== S.touch && !S.fixed) return r; K[s] = a; K[s + 1] = b; K[s + 3] = gen + 8; K[s + 4] = r ? 1 : 0; return r;
};
const conv0 = (a: number, b: number): boolean => {
  const ha = headOf(a);
  if ((R[(ha) << 3]! & 255) === T.REF && ha === headOf(b) && spine(a, b)) return true;
  const x = whnf(a), y = whnf(b);
  if (x === y) return true;
  if (x !== a || y !== b) return conv(x, y);
  if ((R[(x) << 3]! & 255) !== (R[(y) << 3]! & 255)) return isTup(x) && isTup(y) && qt(x) === qt(y) && conv(fst(x), fst(y)) && conv(snd(x), snd(y));
  if ((R[(x) << 3]! & 255) === T.SUC) { const c = Math.min(R[((x) << 3) + 1]!, R[((y) << 3) + 1]!); return conv(suc(R[((x) << 3) + 1]! - c, R[((x) << 3) + 2]!), suc(R[((y) << 3) + 1]! - c, R[((y) << 3) + 2]!)); }
  const l = Math.max(R[((x) << 3) + 5]!, R[((y) << 3) + 5]!);
  switch ((R[(x) << 3]! & 255)) {
    case T.APP: return (R[(x) << 3]! >> 8) === (R[(y) << 3]! >> 8) && conv(R[((x) << 3) + 1]!, R[((y) << 3) + 1]!) && conv(R[((x) << 3) + 2]!, R[((y) << 3) + 2]!);
    case T.ALL: case T.SIG: { if ((R[(x) << 3]! >> 8) !== (R[(y) << 3]! >> 8) || !conv(R[((x) << 3) + 1]!, R[((y) << 3) + 1]!)) return false; const v = fv(l, R[((x) << 3) + 1]!); return conv(ins1(R[((x) << 3) + 2]!, v), ins1(R[((y) << 3) + 2]!, v)); }
    case T.LAM: { if (live((R[(x) << 3]! >> 8)) !== live((R[(y) << 3]! >> 8))) return false; const v = fv(l, 0); return conv(ins1(R[((x) << 3) + 1]!, v), ins1(R[((y) << 3) + 1]!, v)); }
    case T.TUP: return (R[(x) << 3]! >> 8) === (R[(y) << 3]! >> 8) && conv(R[((x) << 3) + 1]!, R[((y) << 3) + 1]!) && conv(R[((x) << 3) + 2]!, R[((y) << 3) + 2]!);
    case T.PRJ: case T.TYP: return conv(R[((x) << 3) + 1]!, R[((y) << 3) + 1]!);
    case T.MIN: return conv(R[((x) << 3) + 1]!, R[((y) << 3) + 1]!) && conv(R[((x) << 3) + 2]!, R[((y) << 3) + 2]!);
    case T.MAT: return R[((x) << 3) + 1]! === R[((y) << 3) + 1]! && conv(R[((x) << 3) + 2]!, R[((y) << 3) + 2]!) && conv(R[((x) << 3) + 3]!, R[((y) << 3) + 3]!);
    case T.EQL: return conv(R[((x) << 3) + 1]!, R[((y) << 3) + 1]!) && conv(R[((x) << 3) + 2]!, R[((y) << 3) + 2]!) && conv(R[((x) << 3) + 3]!, R[((y) << 3) + 3]!);
    case T.RWT: { if (!conv(R[((x) << 3) + 1]!, R[((y) << 3) + 1]!)) return false; const e = env1(fv(l + 1, 0), env1(fv(l, 0))); return conv(inst(R[((x) << 3) + 2]!, e, 0), inst(R[((y) << 3) + 2]!, e, 0)) && conv(R[((x) << 3) + 3]!, R[((y) << 3) + 3]!); }
  }
  return false;
};
const isL = (t: number, k: number) => (R[(t) << 3]! & 255) === T.LAB && R[((t) << 3) + 1]! === k;
const qge = (g: number, h: number): boolean => {
  g = whnf(g); h = whnf(h);
  if ((R[(g) << 3]! & 255) === T.MIN) return qge(R[((g) << 3) + 1]!, h) && qge(R[((g) << 3) + 2]!, h);
  if ((R[(h) << 3]! & 255) === T.MIN) return qge(g, R[((h) << 3) + 1]!) || qge(g, R[((h) << 3) + 2]!);
  return isL(g, Q2L) || isL(h, Q0L) || isL(h, Q1L) || conv(g, h);
};
const has = (ks: number, k: number): boolean => { for (; ks; ks = R[((ks) << 3) + 2]!) if (R[((ks) << 3) + 1]! === k) return true; return false; };
const erase = (ks: number, k: number): number => R[((ks) << 3) + 1]! === k ? R[((ks) << 3) + 2]! : mk(T.KS, 0, R[((ks) << 3) + 1]!, erase(R[((ks) << 3) + 2]!, k));
export const fits = (u: number, t: number): boolean => {
  if (u === t) return true;
  const x = whnf(u), y = whnf(t);
  if (x === y) return true;
  if ((R[(x) << 3]! & 255) === T.TYP && (R[(y) << 3]! & 255) === T.TYP) return qge(R[((x) << 3) + 1]!, R[((y) << 3) + 1]!);
  if ((R[(x) << 3]! & 255) === T.ENU && (R[(y) << 3]! & 255) === T.ENU) { for (let ks = R[((x) << 3) + 1]!; ks; ks = R[((ks) << 3) + 2]!) if (!has(R[((y) << 3) + 1]!, R[((ks) << 3) + 1]!)) return false; return true; }
  if ((R[(x) << 3]! & 255) === T.ALL && (R[(y) << 3]! & 255) === T.ALL) { if ((R[(x) << 3]! >> 8) !== (R[(y) << 3]! >> 8) || !fits(R[((y) << 3) + 1]!, R[((x) << 3) + 1]!)) return false; const v = fv(Math.max(R[((x) << 3) + 5]!, R[((y) << 3) + 5]!), R[((y) << 3) + 1]!); return fits(ins1(R[((x) << 3) + 2]!, v), ins1(R[((y) << 3) + 2]!, v)); }
  return conv(u, t);
};

const TN = "nil env var fvar ref ann let typ min all lam app sig tup prj enu lab mat efq eql rfl rwt ks suc".split(" ");
export const show = (t: number, n: number): string => { const k = (R[(t) << 3]! & 255); if (k === T.REF || k === T.LAB) return "." + names[R[((t) << 3) + 1]!]!.slice(-18); if (k === T.VAR) return "#" + R[((t) << 3) + 1]!; if (k === T.FVAR) return "v" + R[((t) << 3) + 1]! + (R[((t) << 3) + 3]! ? "=" + show(R[((t) << 3) + 3]!, n - 1) : ""); if (!n) return "_"; const s = (x: number) => show(x, n - 1); return "(" + TN[k] + (R[(t) << 3]! >> 8) + " " + (k === T.MAT ? names[R[((t) << 3) + 1]!]!.slice(-9) + " " + s(R[((t) << 3) + 2]!) + " " + s(R[((t) << 3) + 3]!) : [R[((t) << 3) + 1]!, R[((t) << 3) + 2]!, R[((t) << 3) + 3]!].filter((x) => x).map(s).join(" ")) + ")"; };

// The rules. A term t has its free indexes in env; a type has none
const kindof = (q: number, k: number) => q === 0 ? T1 : q === 1 ? k : T2;
const at = (env: number, i: number) => { while (i-- > 0) env = R[((env) << 3) + 2]!; return R[((env) << 3) + 1]!; };
export const infer = (t: number, env: number, l: number): number => {
  tick(); const a = R[((t) << 3) + 1]!, b = R[((t) << 3) + 2]!;
  switch ((R[(t) << 3]! & 255)) {
    case T.VAR: return R[((at(env, a)) << 3) + 2]!;
    case T.FVAR: return b;
    case T.REF: { read(a, 2); const d = type[a]!; return d < 0 ? no("unknown def " + names[a]) : d; }
    case T.ANN: { check(b, env, l, T1); const y = inst(b, env, 0); check(a, env, l, y); return y; }
    case T.TYP: check(a, env, l, QS); return T1;
    case T.MIN: check(a, env, l, QS); check(b, env, l, QS); return QS;
    case T.ALL: check(a, env, l, kindof((R[(t) << 3]! >> 8), T1)); check(b, env1(fv(l, inst(a, env, 0)), env), l + 1, T1); return T1;
    case T.APP: {
      const F = whnf(infer(a, env, l)); if ((R[(F) << 3]! & 255) !== T.ALL) no("a function");
      if ((R[(F) << 3]! >> 8) !== (R[(t) << 3]! >> 8)) no("an argument of its binder's quantity");
      check(b, env, l, R[((F) << 3) + 1]!); if (!R[((R[((F) << 3) + 2]!) << 3) + 4]!) return R[((F) << 3) + 2]!;
      const x = inst(b, env, 0); return ins1(R[((F) << 3) + 2]!, takes(x) ? mk(T.ANN, 0, x, R[((F) << 3) + 1]!) : x);
    }
    case T.ENU: return T2;
    case T.EQL: { check(R[((t) << 3) + 3]!, env, l, T1); const y = inst(R[((t) << 3) + 3]!, env, 0); check(a, env, l, y); check(b, env, l, y); return T2; }
  }
  return no("an annotated term " + show(t, 4));
};
const all = (y: number): number => { const F = whnf(y); return (R[(F) << 3]! & 255) === T.ALL ? F : no("a function type"); };
export const check = (t: number, env: number, l: number, y: number): void => {
  tick(); const a = R[((t) << 3) + 1]!, b = R[((t) << 3) + 2]!, q = (R[(t) << 3]! >> 8);
  switch ((R[(t) << 3]! & 255)) {
    case T.LET: { const V = whnf(infer(a, env, l)); if (q === 2) check(V, 0, l, T2); check(b, env1(fv(l, V, inst(a, env, 0)), env), l + 1, y); return; }
    case T.LAM: { const F = all(y), D = R[((F) << 3) + 1]!; if (live(q) !== live((R[(F) << 3]! >> 8))) no("a λ of its binder's liveness"); if (q === 2) check(whnf(D), 0, l, T2); const v = fv(l, D); check(a, env1(v, env), l + 1, ins1(R[((F) << 3) + 2]!, v)); return; }
    case T.SIG: { const G = whnf(y); if ((R[(G) << 3]! & 255) !== T.TYP) no("a kind"); check(a, env, l, kindof(q, G)); check(b, env1(fv(l, inst(a, env, 0)), env), l + 1, G); return; }
    case T.TUP: { const G = whnf(y); if ((R[(G) << 3]! & 255) !== T.SIG) no("a Σ type"); if (q !== (R[(G) << 3]! >> 8)) no("a field of its Σ's quantity"); check(a, env, l, R[((G) << 3) + 1]!); check(b, env, l, R[((R[((G) << 3) + 2]!) << 3) + 4]! ? ins1(R[((G) << 3) + 2]!, inst(a, env, 0)) : R[((G) << 3) + 2]!); return; }
    case T.SUC: { // a run needs one round when the type of the field is the type of the whole
      const G = whnf(y); if ((R[(G) << 3]! & 255) !== T.SIG || (R[(G) << 3]! >> 8) !== 1) no("a Σ type");
      check(SL, env, l, R[((G) << 3) + 1]!); const F = whnf(ins1(R[((G) << 3) + 2]!, SL)); if ((R[(F) << 3]! & 255) !== T.SIG || (R[(F) << 3]! >> 8) !== 1) no("a Σ type");
      const x = a === 1 ? b : suc(a - 1, b); check(UL, env, l, R[((R[((F) << 3) + 2]!) << 3) + 4]! ? ins1(R[((F) << 3) + 2]!, inst(x, env, 0)) : R[((F) << 3) + 2]!);
      check(whnf(R[((F) << 3) + 1]!) === G ? b : x, env, l, R[((F) << 3) + 1]!); return;
    }
    case T.LAB: { const G = whnf(y); if ((R[(G) << 3]! & 255) !== T.ENU || !has(R[((G) << 3) + 1]!, a)) no("a label"); return; }
    case T.PRJ: { const F = all(y), r = (R[(F) << 3]! >> 8), D = whnf(R[((F) << 3) + 1]!); if ((R[(D) << 3]! & 255) !== T.SIG) no("a Σ type"); if (!live(r)) no("a live scrutinee"); check(a, env, l, mk(T.ALL, fld((R[(D) << 3]! >> 8), r), R[((D) << 3) + 1]!, mk(T.ALL, r, R[((D) << 3) + 2]!, pair(R[((F) << 3) + 2]!, (R[(D) << 3]! >> 8), 0)))); return; }
    case T.MAT: { const F = all(y), r = (R[(F) << 3]! >> 8), D = whnf(R[((F) << 3) + 1]!); if ((R[(D) << 3]! & 255) !== T.ENU || !has(R[((D) << 3) + 1]!, a)) no("an enum with the label"); if (!live(r)) no("a live scrutinee"); check(b, env, l, ins1(R[((F) << 3) + 2]!, lab(a))); check(R[((t) << 3) + 3]!, env, l, mk(T.ALL, r, mk(T.ENU, 0, erase(R[((D) << 3) + 1]!, a)), R[((F) << 3) + 2]!)); return; }
    case T.EFQ: { const F = all(y), D = whnf(R[((F) << 3) + 1]!); if ((R[(D) << 3]! & 255) !== T.ENU || R[((D) << 3) + 1]! !== 0 || !live((R[(F) << 3]! >> 8))) no("an empty enum"); return; }
    case T.RFL: { const G = whnf(y); if ((R[(G) << 3]! & 255) !== T.EQL) no("an equation"); if (!conv(R[((G) << 3) + 1]!, R[((G) << 3) + 2]!)) no("equal sides"); return; }
    case T.RWT: {
      const E = whnf(infer(a, env, l)); if ((R[(E) << 3]! & 255) !== T.EQL) no("an equation");
      const x = fv(l, R[((E) << 3) + 3]!), h = fv(l + 1, mk(T.EQL, 0, R[((E) << 3) + 1]!, x, R[((E) << 3) + 3]!));
      check(b, env1(h, env1(x, env)), l + 2, T1);
      if (!fits(inst(b, env1(inst(a, env, 0), env1(R[((E) << 3) + 2]!, env)), 0), y)) no("the motive");
      check(R[((t) << 3) + 3]!, env, l, inst(b, env1(RFL, env1(R[((E) << 3) + 1]!, env)), 0)); return;
    }
    case T.APP: if (isNode(t)) { const v = (R[(b) << 3]! & 255) === T.VAR ? at(env, R[((b) << 3) + 1]!) : b; check(a, env, l, mk(T.ALL, q, R[((v) << 3) + 2]!, abst(y, v, 0))); return; }
  }
  const u = infer(t, env, l); if (!fits(u, y)) no("the type");
};

// The live check of a def (bendtt.lean, Termination)
export const usesOf = (t: number, i: number): number => { // at most 2
  if (R[((t) << 3) + 4]! <= i) return 0;
  const a = R[((t) << 3) + 1]!, b = R[((t) << 3) + 2]!, q = (R[(t) << 3]! >> 8);
  if ((R[(t) << 3]! & 255) === T.VAR) return a === i ? 1 : 0;
  const s = slotOf(7, t, i, 0); if (K[s] === t && K[s + 1] === i && K[s + 3] === gen + 7) return K[s + 4]!;
  let r = 0;
  switch ((R[(t) << 3]! & 255)) {
    case T.ANN: case T.PRJ: r = usesOf(a, i); break;
    case T.SUC: r = usesOf(b, i); break;
    case T.LET: r = (live(q) ? usesOf(a, i) : 0) + usesOf(b, i + 1); break;
    case T.LAM: r = usesOf(a, i + 1); break;
    case T.APP: r = usesOf(a, i) + (live(q) ? usesOf(b, i) : 0); break;
    case T.TUP: r = (live(q) ? usesOf(a, i) : 0) + usesOf(b, i); break;
    case T.MAT: r = usesOf(b, i) + usesOf(R[((t) << 3) + 3]!, i); break;
    case T.RWT: r = usesOf(a, i) + usesOf(R[((t) << 3) + 3]!, i); break;
    case T.MIN: r = usesOf(a, i) + usesOf(b, i); break;
  }
  r = Math.min(r, 2); K[s] = t; K[s + 1] = i; K[s + 3] = gen + 7; K[s + 4] = r; return r;
};
const allows = (q: number, n: number) => q === 2 || n <= q;
type Path = { b: boolean; up: Path } | null; // the innermost step first
type Tag = { j: number; p: Path } | null;
type Pat = { a: Pat; b: Pat } | null;
type G = { self: number; cols: boolean[]; tags: { t: Tag; up: G["tags"] } | null; hits: { j: number; p: Path; k: number; up: G["hits"] } | null };
const sameP = (a: Path, b: Path): boolean => { while (a && b) { if (a === b) return true; if (a.b !== b.b) return false; a = a.up; b = b.up; } return a === b; };
export const index = new Int32Array(1 << 20).fill(-1);
const steps2 = (p: Path): boolean[] => { const r: boolean[] = []; for (; p; p = p.up) r.push(p.b); return r.reverse(); };
const ins = (s: boolean[], i: number, p: Pat): Pat => { if (i === s.length) return p; const a = p ? p.a : null, b = p ? p.b : null; return s[i] ? { a, b: ins(s, i + 1, b) } : { a: ins(s, i + 1, a), b }; };
const patOf = (g: G, j: number): Pat => { let r: Pat = null; for (let t = g.tags; t; t = t.up) if (t.t && t.t.j === j) r = ins(steps2(t.t.p), 0, r); for (let h = g.hits; h; h = h.up) if (h.j === j) r = ins(steps2(h.p), 0, r); return r; };
const isAt = (g: G, j: number, p: Path, x: number): boolean => {
  if ((R[(x) << 3]! & 255) === T.VAR) { let t = g.tags; for (let i = R[((x) << 3) + 1]!; i > 0 && t; i--) t = t.up; return !!t && !!t.t && t.t.j === j && sameP(t.t.p, p); }
  if ((R[(x) << 3]! & 255) === T.LAB) { for (let h = g.hits; h; h = h.up) if (h.j === j && h.k === R[((x) << 3) + 1]! && sameP(h.p, p)) return true; }
  return false;
};
// -1 smaller, 0 the same, 1 maybe bigger
const cmpP = (g: G, j: number, p: Pat, at: Path, x: number): number => { const f = fields(g, j, p, at, x); if (typeof f === "number") return f; return p && visit(g, j, f.bad, p.b, { b: true, up: at }, x) ? -1 : 1; };
const fields = (g: G, j: number, p: Pat, at: Path, x: number): number | { bad: Path } => {
  if (isAt(g, j, at, x)) return 0;
  if (!p || !isTup(x)) return { bad: at };
  const l: Path = { b: false, up: at };
  const o = live(qt(x)) ? cmpP(g, j, p.a, l, fst(x)) : isAt(g, j, l, fst(x)) ? 0 : 1;
  if (o === 1) return { bad: l };
  const f = fields(g, j, p.b, { b: true, up: at }, snd(x)); return typeof f === "number" ? (o !== 0 ? o : f) : f;
};
const visit = (g: G, j: number, bad: Path, q: Pat, at: Path, x: number): boolean => {
  if (!q) return false; const l: Path = { b: false, up: at };
  return (!sameP(bad, l) && cmpP(g, j, q.a, l, x) !== 1) || visit(g, j, bad, q.b, { b: true, up: at }, x);
};
const called = (g: G, t: number): boolean => {
  const xs: number[] = []; let h = t; while ((R[(h) << 3]! & 255) === T.APP) { xs.push((R[(h) << 3]! >> 8), R[((h) << 3) + 2]!); h = R[((h) << 3) + 1]!; }
  if ((R[(h) << 3]! & 255) !== T.REF) return true; const d = index[R[((h) << 3) + 1]!]!; if (d < 0) return false; if (d !== g.self) return d < g.self;
  for (let j = 0; xs.length; j++) {
    const x = xs.pop()!, q = xs.pop()!; let o = 0;
    if (g.cols[j] !== live(q)) o = 1; else if (live(q)) o = cmpP(g, j, patOf(g, j), null, x);
    if (o) return o < 0;
  }
  return false;
};
const under = (g: G, t: Tag): G => ({ ...g, tags: { t, up: g.tags } });
const liveT = (g: G, top: boolean, t: number): boolean => {
  const a = R[((t) << 3) + 1]!, b = R[((t) << 3) + 2]!, q = (R[(t) << 3]! >> 8);
  switch ((R[(t) << 3]! & 255)) {
    case T.APP: return (!top || called(g, t)) && liveT(g, false, a) && (!live(q) || liveT(g, true, b));
    case T.REF: return !top || called(g, t);
    case T.ANN: case T.PRJ: return liveT(g, true, a);
    case T.SUC: return liveT(g, true, b);
    case T.LET: return allows(q, usesOf(b, 0)) && (!live(q) || liveT(g, true, a)) && liveT(under(g, null), true, b);
    case T.LAM: return allows(q, usesOf(a, 0)) && liveT(under(g, null), true, a);
    case T.TUP: return (!live(q) || liveT(g, true, a)) && liveT(g, true, b);
    case T.MAT: return liveT(g, true, b) && liveT(g, true, R[((t) << 3) + 3]!);
    case T.RWT: return liveT(g, true, a) && liveT(g, true, R[((t) << 3) + 3]!);
    case T.MIN: return liveT(g, true, a) && liveT(g, true, b);
  }
  return true;
};
type L = { t: Tag; up: L } | null;
const tree = (g: G, ps: L, t: number): boolean => {
  const a = R[((t) << 3) + 1]!, q = (R[(t) << 3]! >> 8), k = (R[(t) << 3]! & 255);
  if (k === T.EFQ) return true;
  if (k === T.LAM || k === T.PRJ || k === T.MAT) {
    let p: Tag; if (ps) { p = ps.t; ps = ps.up; } else { p = { j: g.cols.length, p: null }; g = { ...g, cols: [...g.cols, k === T.LAM ? live(q) : true] }; }
    if (k === T.LAM) return allows(q, usesOf(a, 0)) && tree(under(g, p), ps, a);
    if (k === T.PRJ) return tree(g, { t: p && { j: p.j, p: { b: false, up: p.p } }, up: { t: p && { j: p.j, p: { b: true, up: p.p } }, up: ps } }, a);
    return tree(p ? { ...g, hits: { j: p.j, p: p.p, k: a, up: g.hits } } : g, ps, R[((t) << 3) + 2]!) && tree(g, { t: p, up: ps }, R[((t) << 3) + 3]!);
  }
  if (k === T.APP && isNode(t)) { let u = g.tags; for (let i = R[((R[((t) << 3) + 2]!) << 3) + 1]!; i > 0 && u; i--) u = u.up; return tree(g, { t: u ? u.t : null, up: ps }, a); }
  return liveT(g, true, t);
};


export const load = (s: Uint8Array): void => {
  parse(s);
  for (const [i, d] of defs.entries()) if (type[d.k]! < 0) { index[d.k] = i; type[d.k] = d.T; if (!d.o) body[d.k] = d.v; }
};
export const clear = () => { for (const t of bookW) { R[(t << 3) + 6] = 0; R[(t << 3) + 7] = 0; } bookW = []; tainted.length = 0; tDep.length = 1; tBlk.length = 1; gen += 16; drop(); };
export const spend = (n: number) => { steps += n; tick(); };
export const begin = () => { steps = 0; mark++; used = []; };
export const count = () => ({ steps, used, whnfs, unfolds, convs });
export const isLive = (d: number, v: number) => tree({ self: index[d]!, cols: [], tags: null, hits: null }, null, v);

// forgets all that used a hole
export const forget = (): void => { for (const t of tainted) { R[(t << 3) + 6] = 0; R[(t << 3) + 7] = 0; } tainted.length = 0; gen += 16; };

// forgets each weak head, and keeps the terms
export const clearKeep = (): void => { for (const t of bookW) { R[(t << 3) + 6] = 0; R[(t << 3) + 7] = 0; } bookW = []; for (let i = MARK; i < N; i++) { R[(i << 3) + 6] = 0; R[(i << 3) + 7] = 0; } tainted.length = 0; gen += 16; };
