// The store: each term once, under a number. Scratch prototype.
export const enum T { NIL, ENV, VAR, FVAR, REF, ANN, LET, TYP, MIN, ALL, LAM, APP, SIG, TUP, PRJ, ENU, LAB, MAT, EFQ, EQL, RFL, RWT, KS, SUC }
// A row of 8 words: tag and quantity, a, b, c, loose, 1 + top level, weak head, free
export const CAP = 1 << 26; export const R = new Int32Array(CAP * 8);
let BB = 23, BH = new Int32Array(1 << BB);           // the finder of the book, which no check changes
let HB = 13, H = new Int32Array(1 << HB);            // the finder of the nursery
export let N = 1, MARK = CAP;                        // from MARK on: the nursery
export class Full extends Error {}
let room = CAP; export const setRoom = (n: number) => { room = Math.min(CAP, N + n); };
export let SL = -1, UL = -1;
const mx = Math.max, dn = (n: number, k: number) => n > k ? n - k : 0;
const mix = (t: number, a: number, b: number, c: number): number => {
  let h = Math.imul(a ^ (t * 0x9e3779b1), 0x85ebca6b); h ^= h >>> 15;
  h = Math.imul(h ^ b, 0xc2b2ae35); h ^= h >>> 13; h = Math.imul(h ^ c, 0x27d4eb2f); return h ^ (h >>> 16);
};
export const suc = (n: number, x: number): number => {
  if ((R[(x) << 3]! & 255) === T.SUC && n + R[((x) << 3) + 1]! < 1 << 30) { n += R[((x) << 3) + 1]!; x = R[((x) << 3) + 2]!; }
  return n ? mk(T.SUC, 0, n, x) : x;
};
export const mk = (t: number, q = 0, a = 0, b = 0, c = 0): number => {
  if (t === T.TUP && a === SL && q === 1 && (R[(b) << 3]! & 255) === T.TUP && (R[(b) << 3]! >> 8) === 1 && R[((b) << 3) + 2]! === UL) return suc(1, R[((b) << 3) + 1]!);
  const w = t | (q << 8), x = mix(w, a, b, c); let h = x >>> (32 - HB);
  if (MARK !== CAP) for (let i; (i = H[h]!) !== 0; h = (h + 1) & ((1 << HB) - 1)) { const o = i << 3; if (R[o + 1] === a && R[o + 2] === b && R[o] === w && R[o + 3] === c) return i; }
  let l = 0, f = 0, m = 0;
  switch (t) {
    case T.VAR: l = a + 1; break;
    case T.FVAR: f = a + 1; m = CAP; break;
    case T.ANN: case T.MIN: case T.APP: case T.TUP: case T.ENV: l = mx(R[((a) << 3) + 4]!, R[((b) << 3) + 4]!); f = mx(R[((a) << 3) + 5]!, R[((b) << 3) + 5]!); m = mx(a, b); break;
    case T.ALL: case T.SIG: case T.LET: l = mx(R[((a) << 3) + 4]!, dn(R[((b) << 3) + 4]!, 1)); f = mx(R[((a) << 3) + 5]!, R[((b) << 3) + 5]!); m = mx(a, b); break;
    case T.LAM: l = dn(R[((a) << 3) + 4]!, 1); f = R[((a) << 3) + 5]!; m = a; break;
    case T.SUC: l = R[((b) << 3) + 4]!; f = R[((b) << 3) + 5]!; m = b; break;
    case T.TYP: case T.PRJ: case T.ENU: l = R[((a) << 3) + 4]!; f = R[((a) << 3) + 5]!; m = a; break;
    case T.MAT: l = mx(R[((b) << 3) + 4]!, R[((c) << 3) + 4]!); f = mx(R[((b) << 3) + 5]!, R[((c) << 3) + 5]!); m = mx(b, c); break;
    case T.KS: m = b; break;
    case T.EQL: l = mx(R[((a) << 3) + 4]!, R[((b) << 3) + 4]!, R[((c) << 3) + 4]!); f = mx(R[((a) << 3) + 5]!, R[((b) << 3) + 5]!, R[((c) << 3) + 5]!); m = mx(a, b, c); break;
    case T.RWT: l = mx(R[((a) << 3) + 4]!, dn(R[((b) << 3) + 4]!, 2), R[((c) << 3) + 4]!); f = mx(R[((a) << 3) + 5]!, R[((b) << 3) + 5]!, R[((c) << 3) + 5]!); m = mx(a, b, c); break;
  }
  let g = -1;
  if (m < MARK) for (g = x >>> (32 - BB); ; g = (g + 1) & ((1 << BB) - 1)) { const i = BH[g]!; if (i === 0) break; const o = i << 3; if (R[o + 1] === a && R[o + 2] === b && R[o] === w && R[o + 3] === c) return i; }
  const i = N++, o = i << 3; if (N >= room) throw new Full("store full");
  R[o] = w; R[o + 1] = a; R[o + 2] = b; R[o + 3] = c; R[o + 4] = l; R[o + 5] = f; R[o + 6] = 0; R[o + 7] = 0;
  if (MARK === CAP) { BH[g] = i; return i; }
  H[h] = i; if ((i - MARK) * 2 > 1 << HB) { // twice as large
    HB++; H = new Int32Array(1 << HB); for (let j = MARK; j < N; j++) { const p = j << 3; let k = mix(R[p]!, R[p + 1]!, R[p + 2]!, R[p + 3]!) >>> (32 - HB); while (H[k]) k = (k + 1) & ((1 << HB) - 1); H[k] = j; }
  }
  return i;
};
export const freeze = () => { MARK = N; };
// the nursery joins the book, for laws that a run adds
export const promote = (): void => {
  for (let i = MARK; i < N; i++) { const p = i << 3; R[p + 6] = 0; R[p + 7] = 0; let g = mix(R[p]!, R[p + 1]!, R[p + 2]!, R[p + 3]!) >>> (32 - BB); while (BH[g]) g = (g + 1) & ((1 << BB) - 1); BH[g] = i; }
  H.fill(0); MARK = N;
};
export const drop = (): void => {
  if (HB > 16) { HB = 13; H = new Int32Array(1 << HB); } else if ((N - MARK) * 6 > 1 << HB) H.fill(0);
  else for (let i = N - 1; i >= MARK; i--) { const p = i << 3; let h = mix(R[p]!, R[p + 1]!, R[p + 2]!, R[p + 3]!) >>> (32 - HB); while (H[h] !== i) h = (h + 1) & ((1 << HB) - 1); H[h] = 0; }
  N = MARK;
};
export const names: string[] = []; const nameIx = new Map<string, number>();
export const nm = (s: string): number => { let i = nameIx.get(s); if (i === undefined) { i = names.length; names.push(s); nameIx.set(s, i); } return i; };
export const [Q0L, Q1L, Q2L, UNIT] = [nm("Q0"), nm("Q1"), nm("Q2"), nm("()")] as [number, number, number, number];
export const lab = (k: number) => mk(T.LAB, 0, k);
SL = lab(nm("Succ")); UL = lab(UNIT);
export const T1 = mk(T.TYP, 0, lab(Q1L)), T2 = mk(T.TYP, 0, lab(Q2L)), EFQ = mk(T.EFQ), RFL = mk(T.RFL);
export const QS = mk(T.ENU, 0, mk(T.KS, 0, Q0L, mk(T.KS, 0, Q1L, mk(T.KS, 0, Q2L, 0))));
export type Def = { k: number; T: number; v: number; o: boolean };
export const defs: Def[] = [];

// Parser of the text of bend -o; q: 0, 1, 2
export const parse = (s: Uint8Array): void => {
  let p = 0; const vs: number[] = [];
  const isN = (c: number) => (c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c === 95 || c === 46;
  const ws = () => { while (s[p] === 32 || s[p] === 10) p++; };
  const is = (c: string): boolean => { ws(); if (s[p] === c.charCodeAt(0)) { p++; return true; } return false; };
  const eat = (w: string) => { ws(); for (let i = 0; i < w.length; i++) if (s[p + i] !== w.charCodeAt(i)) throw new Error(`expected ${w} at ${Buffer.from(s.subarray(p, p + 60))}`); p += w.length; };
  // names by a hash of the bytes, to make no string twice
  const HN = 1 << 20; const slot = new Int32Array(HN).fill(-1); const at = new Int32Array(HN * 2);
  const name = (): number => {
    ws(); const b = p; let h = 0; while (isN(s[p]!)) { h = Math.imul(h ^ s[p]!, 0x01000193); p++; }
    if (b === p) throw new Error(`name at ${Buffer.from(s.subarray(p, p + 60))}`);
    let i = (h ^ (h >>> 13)) & (HN - 1); const n = p - b;
    for (;;) {
      const k = slot[i]!;
      if (k < 0) { const r = nm(Buffer.from(s.subarray(b, p)).toString("latin1")); slot[i] = r; at[2 * i] = b; at[2 * i + 1] = n; return r; }
      if (at[2 * i + 1] === n) { let j = 0; const o = at[2 * i]!; while (j < n && s[o + j] === s[b + j]) j++; if (j === n) return k; }
      i = (i + 1) & (HN - 1);
    }
  };
  const quan = () => is("-") ? 0 : is("+") ? 2 : 1;
  const label = (key: boolean): number => { ws(); if (s[p] === 40 && s[p + 1] === 41) { p += 2; return UNIT; } if (key) eat("."); return name(); };
  const bind = (t: number): number => { const q = quan(), k = name(); eat(":"); const a = term(); eat("->"); vs.push(k); const b = term(); vs.pop(); return mk(t, q, a, b); };
  const tup = (top: boolean): number => {
    const q = quan(), a = term();
    if (is(",")) { const b = tup(false); return mk(T.TUP, q, a, b); }
    if (q !== 1) throw new Error("pair");
    if (!top) { eat(")"); return a; }
    ws(); if (s[p] === 60 && s[p + 1] === 38) { p += 3; const b = term(); eat(")"); return mk(T.MIN, 0, a, b); }
    let f = a; while (!is(")")) { const r = quan(); f = mk(T.APP, r, f, term()); } return f;
  };
  const enu = (): number => { if (is(">")) return 0; const k = label(false); is(","); const r = enu(); return mk(T.KS, 0, k, r); };
  const term = (): number => {
    ws(); const c = s[p]!;
    if (c >= 128) {
      if (c === 0xe2) { p += 3; return bind(T.ALL); }
      if (s[p + 1] === 0xa3) { p += 2; return bind(T.SIG); }
      p += 2;
      if (is("{")) {
        if (is("}")) return EFQ;
        ws(); if (s[p] === 40 && s[p + 1] === 44) { p += 3; eat(":"); const h = term(); eat("}"); return mk(T.PRJ, 0, h); }
        const k = label(true); eat(":"); const h = term(); eat(";"); const m = term(); eat("}"); return mk(T.MAT, 0, k, h, m);
      }
      const q = quan(), k = name(); eat("=>"); vs.push(k); const f = term(); vs.pop(); return mk(T.LAM, q, f);
    }
    switch (c) {
      case 123: { p++; ws(); if (s[p] === 61) { eat("==}"); return RFL; } const a = term(); ws(); if (s[p] === 61) { p += 2; const b = term(); eat(":"); const t = term(); eat("}"); return mk(T.EQL, 0, a, b, t); } eat(":"); const t = term(); eat("}"); return mk(T.ANN, 0, a, t); }
      case 42: { p++; if (is("(")) { const q = term(); eat(")"); return mk(T.TYP, 0, q); } if (is("2")) return T2; eat("1"); return T1; }
      case 33: { p++; const q = quan(), k = name(); eat("="); const v = term(); eat(";"); vs.push(k); const f = term(); vs.pop(); return mk(T.LET, q, v, f); }
      case 40: { p++; if (is(")")) return lab(UNIT); return tup(true); }
      case 60: p++; return mk(T.ENU, 0, enu());
      case 46: return lab(label(true));
      case 37: { p++; const e = term(); eat(":"); const x = name(); eat(","); const h = name(); eat("=>"); vs.push(x, h); const P = term(); vs.length -= 2; eat(";"); const f = term(); return mk(T.RWT, 0, e, P, f); }
    }
    const k = name(); for (let i = vs.length - 1; i >= 0; i--) if (vs[i] === k) return mk(T.VAR, 0, vs.length - 1 - i);
    return mk(T.REF, 0, k);
  };
  for (ws(); p < s.length; ws()) {
    let k = name(), o = false; ws(); if (names[k] === "opaque" && s[p] !== 58) { o = true; k = name(); }
    eat(":"); const t = term(); eat("="); const v = term(); defs.push({ k, T: t, v, o });
  }
};

export const isTup = (x: number) => (R[(x) << 3]! & 255) === T.TUP || (R[(x) << 3]! & 255) === T.SUC;
export const fst = (x: number) => (R[(x) << 3]! & 255) === T.SUC ? SL : R[((x) << 3) + 1]!;
export const snd = (x: number) => (R[(x) << 3]! & 255) === T.SUC ? mk(T.TUP, 1, R[((x) << 3) + 1]! === 1 ? R[((x) << 3) + 2]! : mk(T.SUC, 0, R[((x) << 3) + 1]! - 1, R[((x) << 3) + 2]!), UL) : R[((x) << 3) + 2]!;
export const qt = (x: number) => (R[(x) << 3]! & 255) === T.SUC ? 1 : (R[(x) << 3]! >> 8);
