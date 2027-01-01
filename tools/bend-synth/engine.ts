// engine.ts: bend-synth's worker. It loads one Bend (bend.ts patched in memory, never on disk), keeps
// books warm, and searches for def bodies: proofs by proof-number search over an AND/OR tree of goals,
// programs by evidence-guided enumeration. Only synth.ts's supervisor talks to it (IPC); it never
// listens on a port and never writes a source file.
//
// THE ONE IDEA: the checker makes the goals. Bend's term_check reaches every ?TODO with its exact
// expected type, context, quantity and lhs (the descent columns); a hook (patch 1) records them. A
// tactic is a fragment of text with ?TODO in it, checked at its goal: the holes it leaves are its
// subgoals, exact by construction, and a recursive call is judged by the same descent rule as the def
// check. Nothing here rebuilds a context by hand. A def check of the target is ~0.1 ms, a local check
// less; a whole-book check (with Base) is ~25 ms, so nothing here checks the whole book in a loop.
//
// The rest is a port of what made gen3 strong, with each trick kept for its principle: goals keyed by
// a bounded normal form (cycles, transpositions), one fact list (hypotheses plus symmetry, injectivity,
// clash, forward steps), a lemma index by conclusion head, rewrites with printed motives, helpers that
// lift a goal over its context (splits inside holes, generalized stuck calls), fuel everywhere.
//
// Programs are not proofs: any value of a data type checks. So a data def is accepted only on
// evidence (the laws that name it and --spec examples, on small inputs), and a partial program is
// refuted early by evaluating it with its holes opaque: a clash that does not depend on a hole is a
// clash for every completion.

import * as fs from "node:fs";
import * as path from "node:path";
import { createHash } from "node:crypto";
import { pathToFileURL } from "node:url";

type Term = any;
let B: Term;

// ---- Bend: the patch, the surface ----
// The bridge object exists before bend.ts evaluates; the patched module reads it once at its top.
const BR: Term = ((globalThis as Term).__bendSynth = {
  f: Infinity,
  t: 0,
  out: () => {},
  hole: null,
});
const PATCHES: Array<[string, string]> = [
  // 1. every ?TODO reached by a check reports its goal
  [
    '      if (tm.k === "TODO") {\n        return Check(tm, ty, uses_nil());',
    '      if (tm.k === "TODO") {\n        __B2.hole?.({ book, lhs, qt, ty, ctx, d, tm });\n        return Check(tm, ty, uses_nil());',
  ],
  // 2. fuel: each unfolding of a def inside the machine, and 3. each check step
  [
    '      case "Ref": {\n        const tld = book.tlds[tm.k];',
    '      case "Ref": {\n        if (--__B2.f < 0 || (++__B2.t & 4095) === 0) __B2.out();\n        const tld = book.tlds[tm.k];',
  ],
  [
    "export function term_check(book: Book, lhs: LHS, tm: HTerm, qt: Quant, ty: HTerm, ctx: Ctx, d: number): Check {\n",
    "export function term_check(book: Book, lhs: LHS, tm: HTerm, qt: Quant, ty: HTerm, ctx: Ctx, d: number): Check {\n  if (--__B2.f < 0 || (++__B2.t & 4095) === 0) __B2.out();\n",
  ],
];
const PRELUDE = "const __B2 = (globalThis as any).__bendSynth;\n";
// 4. the parser state has one constructor, which parse_new exports with the fields Bend gives it: the
// fork (MattCozendey/bend) adds an index of the scope (idx) and the tried annotations (ann)
const PARSE_NEW = /^  const p: Parse = (\{ book, dir, str: src, [^\n]*\});$/gm;
// 5. a binder at a level: the fork exports parse_push; the release keeps the scope as [name, level]
// pairs, which parse_open pushes inline
const STK_PAIRS = "stk: Array<[Name, number]>;";
const PARSE_PUSH =
  "\nexport function parse_push(p: Parse, k: Name, i: number): void {\n  p.stk.push([k, i]);\n}\n";
const drift = (dir: string, what: string) =>
  new Error(
    "Bend drift: bend-synth expects " +
      what +
      "\nin " +
      path.join(dir, "bend.ts"),
  );
const SURFACE = [
  "book_nil",
  "book_load",
  "book_adt",
  "book_valid",
  "def_check",
  "term_check",
  "term_infer",
  "term_wnf",
  "term_snf",
  "term_compare",
  "term_lower",
  "term_higher",
  "term_show",
  "term_key",
  "term_force",
  "term_strip",
  "term_unapply",
  "term_apply",
  "parse_new",
  "parse_push",
  "parse_block",
  "parse_body",
  "parse_tele",
  "parse_skip",
  "parse_fail",
  "parse_book",
  "body_flatten",
  "ctx_nil",
  "ctx_bind",
  "ctx_scope",
  "pmap_get",
  "pmap_to_array",
  "list_set",
  "quant_join",
  "quant_dem",
  "quant_add",
  "quant_show",
  "name_show",
  "lit_step",
  "term_descend",
  "u32_from_term",
  "lhs_ext",
  "tele_fill",
  "tele_head",
  "tele_unbind",
  "err_show",
  "Var",
  "Ref",
  "App",
  "Ctr",
  "ADT",
  "Lit",
  "Eql",
  "Rfl",
  "All",
  "Lam",
  "Hol",
  "Typ",
  "Qua",
  "None",
  "Lone",
  "Many",
];

export const patchedSource = (dir: string): string => {
  let src = fs
    .readFileSync(path.join(dir, "bend.ts"), "utf8")
    .replaceAll("\r\n", "\n");
  for (const [from, to] of PATCHES) {
    if (src.split(from).length !== 2)
      throw drift(dir, "exactly one\n" + from.slice(0, 160));
    src = src.replace(from, to);
  }
  const ctor = [...src.matchAll(PARSE_NEW)];
  if (ctor.length !== 1)
    throw drift(
      dir,
      "exactly one\n  const p: Parse = { book, dir, str: src, ... };",
    );
  src = src.replace(
    PARSE_NEW,
    "  const p: Parse = parse_new(book, dir, src, ns, al);",
  );
  let epilogue =
    "\nexport function parse_new(book: Book, dir: string, src: string, ns: string, al: Record<Name, Name>): Parse {\n" +
    "  return " +
    ctor[0][1] +
    ";\n}\n";
  if (
    !src.includes(
      "\nexport function parse_push(p: Parse, k: Name, i: number): void {\n",
    )
  ) {
    if (src.split(STK_PAIRS).length !== 2)
      throw drift(dir, "either parse_push or exactly one\n" + STK_PAIRS);
    epilogue += PARSE_PUSH;
  }
  return PRELUDE + src + epilogue;
};
const loadBend = async (dir: string) => {
  const file = path.join(dir, "bend.ts");
  const real = fs.realpathSync(file).toLowerCase();
  const contents = patchedSource(dir);
  Bun.plugin({
    name: "bend-synth",
    setup(b) {
      b.onLoad(
        { filter: /[\\/]bend\.ts$/ },
        (a) =>
          (fs.realpathSync(a.path).toLowerCase() === real
            ? { loader: "ts", contents }
            : undefined) as Term,
      );
    },
  });
  B = await import(pathToFileURL(file).href);
  const missing = SURFACE.filter((k) => typeof B[k] !== "function");
  if (missing.length)
    throw new Error(
      "Bend drift: bend.ts no longer exports " + missing.join(", "),
    );
};

// ---- fuel, time, memory ----
class Stop {
  constructor(readonly why: string) {}
}
const OOF = new Stop("out of fuel"),
  TIMEOUT = new Stop("out of time"),
  LIN = new Stop("a binder used beyond its quantity");
const FUEL_CHECK = 300000,
  FUEL_NF = 100000,
  FUEL_FINAL = 50000000,
  FUEL_PARTIAL = 5000000,
  FUEL_NFS = 40000,
  NF_NODES = 3000;
const META = 1 << 20,
  FRESH = 1e7;
// holdMs: how long past its slice a slice may keep the worker, for a step that earned more fuel than a
// slice; holdUntil: when this slice's hold ends (0 until a step takes it)
let deadline = Infinity,
  jobDeadline = Infinity,
  holdMs = 0,
  holdUntil = 0,
  memCap = Infinity,
  overMem = false;
// the worker's memory as its limit counts it (contain gives it: committed memory on Windows)
let memUsed = () => process.memoryUsage.rss();
BR.out = () => {
  if (BR.f < 0) throw OOF;
  if (performance.now() > deadline) throw TIMEOUT;
  // past the share: collect first (what counts is what is live), then stop
  if ((BR.t & 0xffff) === 0 && memUsed() > memCap) {
    Bun.gc(true);
    if (memUsed() > memCap) {
      overMem = true;
      throw TIMEOUT;
    }
  }
};
// f under at most n units, taken from the units left (limits nest); what it used is charged to the caller
const withFuel = <T>(n: number, f: () => T): T => {
  const old = BR.f,
    start = Math.min(n, old);
  BR.f = start;
  try {
    return f();
  } finally {
    BR.f = old - Math.max(0, Math.min(start, start - BR.f));
  }
};
// f with its own n units: a memo computed once per book must not depend on the caller's fuel
const withOwnFuel = <T>(n: number, f: () => T): T => {
  const old = BR.f;
  BR.f = n;
  try {
    return f();
  } finally {
    BR.f = old;
  }
};
let lastErr: Term = null;
// f, or undefined when it runs out of fuel, overflows or Bend refuses (lastErr keeps why); time stops all
const attempt = <T>(n: number, f: () => T): T | undefined => {
  try {
    return withFuel(n, f);
  } catch (e) {
    if (e === TIMEOUT) throw e;
    lastErr = e;
    return undefined;
  }
};
const late = () => performance.now() > deadline || overMem;
// the worker's own memory, between steps (Bend's fuel ticks see only Bend's work): the caches go first,
// then other files' books and the cold sessions (the running job keeps its book and search); a slice
// still over its share stops with what it has, before the OS limit kills the worker
const memoryGuard = (keep: string): boolean => {
  if (!(memCap < Infinity) || memUsed() < memCap * 0.8) return false;
  dropCaches();
  if (underShare()) return false;
  dropOthers(keep);
  if (underShare()) return false;
  overMem = true;
  return true;
};
const underShare = () => memUsed() < memCap * 0.9;
const dropCaches = () => {
  if (BK) {
    BK.nfs.clear();
    shareConsts();
  }
  if (S) S.facts.clear();
  nfObj = new WeakMap();
  patMemo = new WeakMap();
  eqGraphs = new WeakMap();
  smemo.clear();
  nfHeld = 0;
  Bun.gc(true);
};
// a cold session goes without dropTemps: that would drop the running session's helpers of the same book
const dropOthers = (keep: string) => {
  for (const id of [...sessions.keys()]) if (id !== keep) sessions.delete(id);
  for (const [e, L] of [...books]) if (L !== BK) books.delete(e);
  Bun.gc(true);
};

// ---- terms (lowered: de Bruijn levels) ----
let BK: Book;
const canon = (t: Term): Term => {
  switch (t.$) {
    case "Ctr": {
      const x = t.x.map(canon);
      if (t.k === "Zero" && x.length === 0) return B.Lit("Nat", 0);
      if (
        t.k === "Succ" &&
        x.length === 1 &&
        x[0].$ === "Lit" &&
        x[0].k === "Nat"
      )
        return B.Lit("Nat", x[0].v + 1);
      const c = B.Ctr(t.k, x);
      if (t.k === "U32") {
        const u = B.u32_from_term(c);
        if (u !== null) return B.Lit("U32", u);
      }
      return c;
    }
    case "App":
      return B.App(canon(t.f), canon(t.x));
    case "Eql":
      return B.Eql(canon(t.a), canon(t.b), canon(t.T));
    case "ADT":
      return B.ADT(t.k, t.x.map(canon), undefined, t.r);
    case "All":
      return B.All(t.q, t.k, t.i, canon(t.A), canon(t.B));
    case "Lam":
      return B.Lam(t.k, t.i, canon(t.f), undefined, t.q);
    case "Ann":
      return canon(t.x);
    case "Var":
      return t.v !== undefined && t.i >= 0 ? B.Var(t.k, t.i) : t;
    case "Ref": {
      const a = BK.raw[t.k];
      return a?.$ === "ADT" && a.n === 0 ? B.ADT(t.k, [], undefined, []) : t;
    }
    default:
      return t;
  }
};
// term_lower with a node budget: a term is a graph, its tree can be exponential. cut: "…" past it
const BIG = new Stop("a term too large");
const lowerB = (h: Term, d: number, b: { n: number }, cut = false): Term => {
  if (--b.n < 0) {
    if (cut) return B.Ref("…");
    throw BIG;
  }
  const t = B.term_force(h);
  const c = BK && foldOf(t);
  if (c) return B.Ref(c);
  const go = (x: Term, dd = d) => lowerB(x, dd, b, cut);
  if (cut && /^(Let|Sub|Mat|Rwt)$/.test(t.$)) return B.Ref("…");
  switch (t.$) {
    case "Let": {
      const xs = t.k.map((k: string, j: number) => B.Var(k, d + j));
      return B.Let(
        t.k,
        xs.map((_: Term, j: number) => d + j),
        t.v.map((v: Term) => go(v)),
        go(t.f(xs), d + t.k.length),
        t.s,
        t.q,
      );
    }
    case "Typ":
      return B.Typ(go(t.g), t.s);
    case "Min":
      return B.Min(go(t.a), go(t.b), t.s);
    case "All":
      return B.All(t.q, t.k, d, go(t.A), go(t.B(B.Var(t.k, d)), d + 1), t.s);
    case "Lam":
      return B.Lam(t.k, d, go(t.f(B.Var(t.k, d)), d + 1), t.s, t.q);
    case "App":
      return B.App(go(t.f), go(t.x), t.s);
    case "ADT":
      return B.ADT(
        t.k,
        t.x.map((x: Term) => go(x)),
        t.s,
        t.r,
      );
    case "Ctr":
      return B.Ctr(
        t.k,
        t.x.map((x: Term) => go(x)),
        t.s,
      );
    case "Mat":
      return B.Mat(t.k, go(t.h), go(t.m), t.s);
    case "Eql":
      return B.Eql(go(t.a), go(t.b), go(t.T), t.s);
    case "Rwt":
      return B.Rwt(go(t.e), go(t.p), go(t.f), t.s);
    case "Ann":
      return B.Ann(go(t.x), go(t.T), t.s);
    default:
      return t;
  }
};
const lower0 = (h: Term, d: number): Term => {
  readConsts();
  return lowerB(h, d, { n: 20000 });
};
const lower = (h: Term, d: number): Term => canon(lower0(h, d));

// structural hashes (52 bits, memoized per node): keys never compare term strings
const hmemo = new WeakMap<object, number>();
const smemo = new Map<string, number>();
let ha = 0,
  hb = 0;
const tok = (x: number) => {
  ha = Math.imul(ha ^ x, 16777619);
  hb = Math.imul(hb ^ x, 0x5bd1e995) ^ (hb >>> 13);
};
const tokH = (h: number) => {
  tok(h % 4294967296);
  tok(Math.floor(h / 4294967296));
};
const strH = (s: string): number => {
  let r = smemo.get(s);
  if (r === undefined) {
    let a = 2166136261;
    for (let i = 0; i < s.length; i++)
      a = Math.imul(a ^ s.charCodeAt(i), 16777619);
    r = a >>> 0;
    if (s.length <= 64) smemo.set(s, r);
  }
  return r;
};
const H = (t: Term): number => {
  const m = hmemo.get(t);
  if (m !== undefined) return m;
  const kids: number[] = [];
  let tag = 0,
    s = "";
  switch (t.$) {
    case "Var":
      tag = 1;
      kids.push(t.i);
      break;
    case "Ref":
      tag = 2;
      s = t.k;
      break;
    case "App":
      tag = 3;
      kids.push(H(t.f), H(t.x));
      break;
    case "Ctr":
      tag = 4;
      s = t.k;
      for (const x of t.x) kids.push(H(x));
      break;
    case "ADT":
      tag = 5;
      s = t.k + "-" + t.r.join(",");
      for (const x of t.x) kids.push(H(x));
      break;
    case "Lit":
      tag = 6;
      s = t.k + ":" + String(t.v);
      break;
    case "Eql":
      tag = 7;
      kids.push(H(t.a), H(t.b), H(t.T));
      break;
    case "All":
      tag = 8;
      s = t.q.$;
      kids.push(t.i, H(t.A), H(t.B));
      break;
    case "Lam":
      tag = 9;
      kids.push(t.i, H(t.f));
      break;
    default:
      tag = 10;
      s = B.term_key(t);
  }
  ha = 2166136261;
  hb = 0x9747b28c;
  tok(tag);
  if (s) tok(strH(s));
  for (const k of kids) tokH(k);
  const r = (ha >>> 0) * 1048576 + ((hb >>> 0) & 0xfffff);
  hmemo.set(t, r);
  return r;
};
const mixH = (...xs: number[]): number => {
  ha = 2166136261;
  hb = 0x9747b28c;
  for (const x of xs) tokH(x);
  return (ha >>> 0) * 1048576 + ((hb >>> 0) & 0xfffff);
};
const NO_KIDS: Term[] = [];
const kidsT = (t: Term): Term[] => {
  switch (t.$) {
    case "App":
      return [t.f, t.x];
    case "Ctr":
    case "ADT":
      return t.x;
    case "Eql":
      return [t.a, t.b, t.T];
    case "All":
      return [t.A, t.B];
    case "Lam":
      return [t.f];
    case "Typ":
      return [t.g];
    default:
      return NO_KIDS;
  }
};
const some = (t0: Term, test: (t: Term) => boolean): boolean => {
  const st: Term[] = [t0];
  while (st.length) {
    const t = st.pop();
    if (test(t)) return true;
    st.push(...kidsT(t));
  }
  return false;
};
const size = (t0: Term, cap = 100000): number => {
  let n = 0;
  some(t0, () => ++n > cap);
  return n;
};
const varsOf = (t0: Term, out: Set<number>) => {
  some(t0, (t) => {
    if (t.$ === "Var" && t.i < META) out.add(t.i);
    return false;
  });
  return out;
};
const hasMeta = (t0: Term): boolean =>
  some(t0, (t) => t.$ === "Var" && t.i >= META);
const closedBelow = (t: Term, d: number, bound: number[] = []): boolean => {
  switch (t.$) {
    case "Var":
      return t.i < d || bound.includes(t.i);
    case "App":
      return closedBelow(t.f, d, bound) && closedBelow(t.x, d, bound);
    case "Ctr":
    case "ADT":
      return t.x.every((x: Term) => closedBelow(x, d, bound));
    case "Eql":
      return (
        closedBelow(t.a, d, bound) &&
        closedBelow(t.b, d, bound) &&
        closedBelow(t.T, d, bound)
      );
    case "All":
      return closedBelow(t.A, d, bound) && closedBelow(t.B, d, [...bound, t.i]);
    case "Lam":
      return closedBelow(t.f, d, [...bound, t.i]);
    case "Let":
    case "Mat":
    case "Use":
      return false;
    default:
      return true;
  }
};
// rewrite walks enter values (call arguments, equation sides, lambda bodies), never an equation's type
const replace = (
  t: Term,
  h: number,
  by: Term,
  at = -1,
  seen = { n: 0 },
): Term => {
  if (H(t) === h) return at < 0 || seen.n++ === at ? by : t;
  const go = (x: Term) => replace(x, h, by, at, seen);
  switch (t.$) {
    case "App": {
      const f = go(t.f);
      return B.App(f, go(t.x));
    }
    case "Ctr":
      return B.Ctr(t.k, t.x.map(go));
    case "Eql": {
      const a = go(t.a);
      return B.Eql(a, go(t.b), t.T);
    }
    case "ADT":
      return B.ADT(t.k, t.x.map(go), undefined, t.r);
    case "Lam":
      return B.Lam(t.k, t.i, go(t.f), undefined, t.q);
    default:
      return t;
  }
};
const occurrences = (t: Term, h: number): number => {
  if (H(t) === h) return 1;
  switch (t.$) {
    case "App":
      return occurrences(t.f, h) + occurrences(t.x, h);
    case "Ctr":
    case "ADT":
      return t.x.reduce((s: number, x: Term) => s + occurrences(x, h), 0);
    case "Eql":
      return occurrences(t.a, h) + occurrences(t.b, h);
    case "Lam":
      return occurrences(t.f, h);
    default:
      return 0;
  }
};
const contains = (t: Term, h: number): boolean => occurrences(t, h) > 0;
const subterms = (t: Term, out: Map<number, Term>, d = Infinity) => {
  if (!(d < Infinity) || closedBelow(t, d)) out.set(H(t), t);
  switch (t.$) {
    case "Lam":
      subterms(t.f, out, Math.min(d, t.i));
      return;
    case "App": {
      const [h, xs] = B.term_unapply(t);
      if (h.$ !== "Ref") subterms(t.f, out, d);
      xs.forEach((x: Term) => subterms(x, out, d));
      break;
    }
    case "Ctr":
    case "ADT":
      t.x.forEach((x: Term) => subterms(x, out, d));
      break;
    case "Eql":
      subterms(t.a, out, d);
      subterms(t.b, out, d);
      break;
  }
};
const litStep = (t: Term): Term =>
  t.$ === "Lit" && (t.k === "Nat" || t.k === "U32") ? B.lit_step(t) : null;
// first-order matching of p (metavariables >= META) against t; sol filled in place
const match = (p: Term, t: Term, sol: (Term | null)[], d: number): boolean => {
  if (p.$ === "Var" && p.i >= META) {
    const s = sol[p.i - META];
    if (s) return H(s) === H(t);
    if (!closedBelow(t, d)) return false;
    sol[p.i - META] = t;
    return true;
  }
  switch (p.$) {
    case "Var":
      return t.$ === "Var" && t.i === p.i;
    case "Ref":
      return t.$ === "Ref" && t.k === p.k;
    case "App":
      return (
        t.$ === "App" && match(p.f, t.f, sol, d) && match(p.x, t.x, sol, d)
      );
    case "Ctr": {
      const u = t.$ === "Lit" ? litStep(t) : t;
      return (
        !!u &&
        u.$ === "Ctr" &&
        u.k === p.k &&
        u.x.length === p.x.length &&
        p.x.every((x: Term, i: number) => match(x, u.x[i], sol, d))
      );
    }
    case "Lit": {
      if (t.$ === "Lit") return t.k === p.k && t.v === p.v;
      const s = t.$ === "Ctr" ? litStep(p) : null;
      return s !== null && match(s, t, sol, d);
    }
    case "Eql": {
      if (t.$ !== "Eql" || !match(p.a, t.a, sol, d) || !match(p.b, t.b, sol, d))
        return false;
      const s2 = sol.slice();
      if (match(p.T, t.T, s2, d))
        for (let i = 0; i < sol.length; i++) sol[i] = s2[i];
      return true;
    }
    case "ADT":
      return (
        t.$ === "ADT" &&
        t.k === p.k &&
        t.x.length === p.x.length &&
        t.r.join() === p.r.join() &&
        p.x.every((x: Term, i: number) => match(x, t.x[i], sol, d))
      );
    case "All":
      return (
        t.$ === "All" &&
        t.q.$ === p.q.$ &&
        match(p.A, t.A, sol, d) &&
        match(p.B, t.B, sol, d)
      );
    case "Lam":
      return t.$ === "Lam" && match(p.f, t.f, sol, d);
    case "Typ":
      return t.$ === "Typ" && match(p.g, t.g, sol, d);
    default:
      return H(p) === H(t);
  }
};
const headKey = (t: Term): string => {
  switch (t.$) {
    case "App": {
      const [h] = B.term_unapply(t);
      return h.$ === "Ref"
        ? "R:" + h.k
        : h.$ === "Var" && h.i >= META
          ? "*"
          : "V";
    }
    case "Ref":
      return "R:" + t.k;
    case "Ctr":
      return "C:" + t.k;
    case "Lit":
      return t.k === "Nat" ? (t.v === 0 ? "C:Zero" : "C:Succ") : "C:" + t.k;
    case "Var":
      return t.i >= META ? "*" : "V";
    case "ADT":
      return "A:" + t.k;
    case "Eql":
      return "E|" + headKey(t.a);
    case "All":
      return "P";
    default:
      return t.$;
  }
};

// ---- normal forms ----
// bounded strong normal form: stuck calls keep their arguments normalized, a closed constant unfolds only
// when tiny, past the node budget the raw term stays. atoms: a call that decides a branch (a def whose
// result is an enumeration, on small arguments) stays folded, so a goal reads as the source does
const wnf = (h: Term): Term => attempt(FUEL_NF, () => B.term_wnf(BK.book, h));
type NfBudget = { n: number; atoms: boolean };
const enumDef = (k: string): boolean => {
  let r = BK.enums.get(k);
  if (r === undefined) {
    const t = BK.raw[k];
    r =
      withOwnFuel(40000, () => {
        const o =
          t?.$ === "Def" && t.n > 0
            ? attempt(20000, () => openMeta(t.T, t.n))
            : null;
        const w = o && wnf(o.concl);
        const adt = w?.$ === "ADT" ? BK.raw[w.k] : null;
        return (
          adt?.$ === "ADT" &&
          adt.c.length >= 2 &&
          adt.c.length <= 8 &&
          adt.c.every((c: Term) => c.n === 0)
        );
      }) === true;
    BK.enums.set(k, r);
  }
  return r;
};
// a call of a def: its name and arguments
type Call = { k: string; xs: Term[] };
const callOf = (t: Term): Call | null => {
  if (t.$ !== "App") return null;
  const [hd, xs] = B.term_unapply(t);
  const f = B.term_strip(hd);
  return f.$ === "Ref" ? { k: f.k, xs } : null;
};
const isAtom = (s: Term, d: number): boolean => {
  const call = callOf(s);
  return (
    !!call &&
    enumDef(call.k) &&
    call.xs.every(
      (x: Term) =>
        attempt(FUEL_NF, () => lowerB(x, d, { n: 16 })) !== undefined,
    )
  );
};
const wnfShared = (h: Term): Term => {
  if (BR.f <= 0) return undefined;
  try {
    return B.term_wnf(BK.book, h);
  } catch (e) {
    if (e === TIMEOUT) throw e;
    return undefined;
  }
};
const nfGo = (h: Term, d: number, b: NfBudget): Term => {
  b.n--;
  const s = B.term_strip(h);
  if (!(b.atoms && s.$ === "App" && isAtom(s, d))) return nfStep(h, s, d, b);
  const inner = nfStep(h, s, d, b);
  const decides = (t: Term) => {
    if (t === inner || t.$ !== "App") return false;
    const f = B.term_unapply(t)[0];
    return f.$ === "Ref" && enumDef(f.k);
  };
  if (some(inner, decides)) return inner;
  const [hd, xs] = B.term_unapply(s);
  return xs.reduce(
    (r: Term, x: Term) => B.App(r, nfArg(x, d, b)),
    B.Ref(B.term_strip(hd).k),
  );
};
const nfStep = (h: Term, s: Term, d: number, b: NfBudget): Term => {
  const w = wnfShared(h) ?? s;
  switch (w.$) {
    case "App": {
      const call = callOf(w);
      return call
        ? call.xs.reduce(
            (r: Term, x: Term) => B.App(r, nfArg(x, d, b)),
            B.Ref(call.k),
          )
        : lower0(w, d);
    }
    case "Ctr":
      return B.Ctr(
        w.k,
        w.x.map((x: Term) => nfArg(x, d, b)),
      );
    case "Eql":
      return B.Eql(nfArg(w.a, d, b), nfArg(w.b, d, b), lower0(w.T, d));
    default:
      return lower0(w, d);
  }
};
const nfArg = (x: Term, d: number, b: NfBudget): Term => {
  if (b.n <= 0) return lower0(x, d);
  const s = stripFolded(x);
  return isConst(s) ? (constNf(s, d, b.atoms) ?? B.Ref(s.k)) : nfGo(x, d, b);
};
const isConst = (s: Term): boolean => {
  const t = s.$ === "Ref" ? BK.raw[s.k] : null;
  return t?.$ === "Def" && t.n === 0 && t.v !== null;
};
// a closed constant unfolds only when tiny: its normal form, or null when it stays folded
const constNf = (s: Term, d: number, atoms: boolean): Term | null => {
  const lb = { n: 24, atoms };
  const r = nfGo(s, d, lb);
  return lb.n <= 0 ? null : r;
};
let nfObj = new WeakMap<object, Map<number, Term>>();
let nfHeld = 0;
const nf = (h: Term, d: number, atoms = false, cap = FUEL_NFS): Term => {
  const sub = mixH(d, atoms ? 1 : 0, cap);
  const byObj = typeof h === "object" && h ? nfObj.get(h) : undefined;
  if (byObj?.has(sub)) return byObj.get(sub);
  const whole = BR.f >= cap;
  const raw = attempt(FUEL_NF, () => lower0(h, d));
  if (!raw) return undefined;
  const k = mixH(H(raw), d, atoms ? 1 : 0, cap);
  let r = BK.nfs.get(k);
  if (r === undefined && !BK.nfs.has(k)) {
    r = attempt(cap, () => canon(nfGo(h, d, { n: NF_NODES, atoms })));
    if (!whole) return r;
    // the cache is bounded by the terms it holds, not by how many
    nfHeld += r ? size(r, 20000) : 1;
    if (nfHeld > 1500000) {
      BK.nfs.clear();
      nfHeld = 0;
    }
    BK.nfs.set(k, r);
  }
  if (whole && typeof h === "object" && h) {
    const m = byObj ?? new Map();
    m.set(sub, r);
    if (!byObj) nfObj.set(h, m);
  }
  return r;
};
// the term as written, unfolded only on the way to s (by its hash): a part whose normal form names s
// unfolds as nf unfolds it, any other part stays folded. Its occurrences of s are nf's, in nf's order. A
// motive printed from it names only what the goal and that path name: a whole normal form is large and
// can name a def that the goal's file does not import, which no text can name
const exposing = (h: Term, d: number, s: number, atoms: boolean): Term => {
  const nfOf = (x: Term): Term => {
    const n = nf(x, d, atoms);
    if (n === undefined) throw OOF;
    return n;
  };
  // what nf leaves as written: a part without s, a closed constant too large to unfold
  const kept = (n: Term, st: Term) =>
    !contains(n, s) || (isConst(st) && constNf(st, d, atoms) === null);
  // the weak head nf goes on from: an atom that it keeps folded is entered as written
  const head = (x: Term, st: Term, n: Term) =>
    atoms && isAtom(st, d) && callOf(n)?.k === callOf(st)?.k
      ? st
      : (wnfShared(x) ?? st);
  // a call stuck as written keeps each argument as written where the machine's has the same normal form
  const args = (own: Call | null, call: Call) =>
    call.xs.map((a, i) =>
      own?.k === call.k &&
      own.xs.length === call.xs.length &&
      H(nfOf(own.xs[i])) === H(nfOf(a))
        ? own.xs[i]
        : a,
    );
  const go = (x: Term): Term => {
    const n = nfOf(x);
    if (H(n) === s) return n;
    const st = stripFolded(x);
    if (kept(n, st)) return lower(x, d);
    const w = head(x, st, n);
    const call = callOf(w);
    if (call)
      return args(callOf(st), call).reduce(
        (r: Term, a: Term) => B.App(r, go(a)),
        B.Ref(call.k),
      );
    switch (w.$) {
      case "Ctr":
        return canon(B.Ctr(w.k, w.x.map(go)));
      case "Eql":
        return B.Eql(go(w.a), go(w.b), lower(w.T, d));
      default:
        return lower(w, d);
    }
  };
  return go(h);
};
// the parameter a def's body matches first, and every parameter its case tree matches
const strictOf = (k: string): number | null => {
  if (BK.strict.has(k)) return BK.strict.get(k)!;
  let r: number | null = null;
  const t0 = BK.raw[k];
  if (t0?.$ === "Def" && t0.v !== null) {
    let t: Term = t0.v;
    for (let j = 0; j <= t0.n; j++) {
      t = B.term_strip(t);
      if (t.$ === "Lam") {
        t = t.f(B.Var("_", FRESH + j));
        continue;
      }
      if ((t.$ === "Mat" || t.$ === "Efq") && j < t0.n) r = j;
      break;
    }
  }
  BK.strict.set(k, r);
  return r;
};
const matchedOf = (k: string): Set<number> => {
  let r = BK.matched.get(k);
  if (r) return r;
  const out = new Set<number>();
  const t0 = BK.raw[k];
  if (t0?.$ === "Def" && t0.v !== null) {
    let budget = 400;
    const walk = (t: Term, q: number[]) => {
      if (--budget < 0) return;
      t = B.term_strip(t);
      if (t.$ === "Lam") {
        walk(t.f(B.Var("_", FRESH)), q.slice(1));
        return;
      }
      if (t.$ !== "Mat") return;
      if (q[0] !== undefined && q[0] >= 0) out.add(q[0]);
      const ctr = BK.raw[t.k] === undefined ? BK.book.ctrs[t.k] : null;
      walk(t.h, [...new Array(ctr ? ctr.n : 0).fill(-1), ...q.slice(1)]);
      walk(t.m, q);
    };
    try {
      withOwnFuel(20000, () =>
        walk(
          t0.v,
          Array.from({ length: t0.n }, (_, i) => i),
        ),
      );
    } catch (e) {
      if (e === TIMEOUT) throw e;
    }
  }
  BK.matched.set(k, out);
  return out;
};
// syntactic summary of a recursive def's parameters: which change across self-calls, which stay
// unchanged (frame parameters), and which update callees appear in changing slots
type RecInfo = {
  recursive: boolean;
  changing: Set<number>;
  unchanged: Set<number>;
  updaters: Map<number, Set<string>>;
};
const EMPTY_REC: RecInfo = {
  recursive: false,
  changing: new Set(),
  unchanged: new Set(),
  updaters: new Map(),
};
const recordSelfCall = (
  k: string,
  n: number,
  xs: Term[],
  info: RecInfo,
  stays: Set<number>,
) => {
  info.recursive = true;
  for (let j = 0; j < n; j++) {
    const a = B.term_strip(xs[j]);
    if (a.$ === "Var" && a.i === FRESH + j) continue;
    stays.delete(j);
    info.changing.add(j);
    if (a.$ === "App") {
      const uh = B.term_strip(B.term_unapply(a)[0]);
      if (uh.$ === "Ref" && uh.k !== k) {
        let s = info.updaters.get(j);
        if (!s) info.updaters.set(j, (s = new Set()));
        s.add(uh.k);
      }
    }
  }
};
const recInfoOf = (k: string): RecInfo => {
  const hit = BK.recInfo.get(k);
  if (hit) return hit;
  const t0 = BK.raw[k];
  if (t0?.$ !== "Def" || t0.v === null || t0.n === 0) {
    BK.recInfo.set(k, EMPTY_REC);
    return EMPTY_REC;
  }
  const info: RecInfo = {
    recursive: false,
    changing: new Set(),
    unchanged: new Set(),
    updaters: new Map(),
  };
  const stays = new Set(Array.from({ length: t0.n }, (_, i) => i));
  let budget = 400;
  const walk = (t: Term) => {
    if (--budget < 0) return;
    t = B.term_strip(t);
    switch (t.$) {
      case "Lam":
        walk(t.f(B.Var("_", FRESH + 999)));
        break;
      case "Mat":
        walk(t.h);
        walk(t.m);
        break;
      case "App": {
        const [hd, xs] = B.term_unapply(t);
        const f = B.term_strip(hd);
        if (f.$ === "Ref" && f.k === k && xs.length >= t0.n)
          recordSelfCall(k, t0.n, xs, info, stays);
        else if (f.$ !== "Ref") walk(f);
        for (const x of xs) walk(x);
        break;
      }
      case "Ctr":
        for (const x of t.x) walk(x);
        break;
      case "Let":
        for (const v of t.v) walk(v);
        walk(t.f(t.k.map(() => B.Var("_", FRESH + 999))));
        break;
      case "Rwt":
        walk(t.e);
        walk(t.f);
        break;
    }
  };
  let body = t0.v;
  for (let j = 0; j < t0.n; j++) {
    body = B.term_strip(body);
    if (body.$ !== "Lam") break;
    body = body.f(B.Var("p" + j, FRESH + j));
  }
  try {
    withOwnFuel(20000, () => walk(body));
  } catch (e) {
    if (e === TIMEOUT) throw e;
  }
  if (info.recursive) info.unchanged = stays;
  BK.recInfo.set(k, info.recursive ? info : EMPTY_REC);
  return info.recursive ? info : EMPTY_REC;
};
// what blocks evaluation: the strict argument of a stuck call, a variable or a stuck call there
const blockers = (t: Term, out: Term[]) => {
  switch (t.$) {
    case "App": {
      const [h, xs] = B.term_unapply(t);
      if (h.$ === "Ref") {
        const j = strictOf(h.k);
        const blk = (a: Term) =>
          a.$ === "Var" || (a.$ === "App" && B.term_unapply(a)[0].$ === "Ref");
        const ms =
          j !== null && j < xs.length && blk(xs[j])
            ? new Set([j])
            : matchedOf(h.k);
        xs.forEach((a: Term, i: number) => {
          if (!ms.has(i)) return;
          if (blk(a)) out.push(a);
          else if (a.$ === "Ctr")
            for (const f of a.x) if (f.$ === "Var") out.push(f);
        });
      }
      xs.forEach((x: Term) => blockers(x, out));
      break;
    }
    case "Ctr":
    case "ADT":
      t.x.forEach((x: Term) => blockers(x, out));
      break;
    case "Eql":
      blockers(t.a, out);
      blockers(t.b, out);
      break;
  }
};

// ---- propositions ----
// A proposition is a type of which any value is as good as another: that Bend's checker accepts a value
// is all that is wanted of it. It is judged on what the type unfolds to (its weak normal form, as the
// checker sees it), never on how it is written, so a def that names one (Lists.Bundle(laws), Pair(A, B),
// Lists.Some(A, P, xs)) is one when what it unfolds to is:
// - an equation, Empty or Unit, or a function to a proposition
// - a datatype of propositions (A & B, Or<A, B>; a family parameter x => P(x) by its body), in which a
//   parameter that is data is a witness when a later family names its binder (Exists(Nat, i => P(i)):
//   any index with its proof is a proof)
// - a stuck call of a def whose every case gives one, the cases read with the call's own arguments
//   (LE(a, b), Lists.After.At(A, P, xs, i)). Inside the analysis of a def a call of it counts as a
//   proposition, as a recursive type would (coinduction); the verdict without arguments is kept per def
// A judgement is bounded (PROP_NODES types, and fuel); a part that runs out is no answer (null), which a
// false part overrules. With no answer, a type counts as a proposition.
type Verdict = boolean | null;
const PROP_NODES = 4096,
  PROP_VAR = FRESH + 1000000,
  PRED_CASES = 64,
  NAME_NODES = 4000;
const isProp = (h: Term): boolean => prop(h, { n: PROP_NODES }) ?? true;
const prop = (h: Term, b: { n: number }): Verdict => {
  if (--b.n < 0) return null;
  const w = wnf(h);
  if (!w) return null;
  switch (w.$) {
    case "Eql":
      return true;
    case "All":
      return prop(w.B(B.Var("_", PROP_VAR + b.n)), b);
    case "ADT": {
      const t = BK.raw[w.k];
      if (t?.$ !== "ADT") return false;
      if (t.c.length === 0 || (t.c.length === 1 && t.c[0].n === 0)) return true;
      if (t.c.length > 4 || !w.x.length) return false;
      // a quantity parameter (Sigma<a, b, ..>) says nothing
      const xs: Term[] = w.x.map(wnf);
      let props = 0,
        open = false;
      for (const [i, wa] of xs.entries()) {
        if (!wa) {
          open = true;
          continue;
        }
        if (wa.$ === "Qua" || wa.$ === "Qnt" || wa.$ === "Min") continue;
        const p = prop(
          wa.$ === "Lam" ? wa.f(B.Var("_", PROP_VAR + b.n)) : wa,
          b,
        );
        if (p === true) props++;
        else if (p === null) open = true;
        else if (
          wa.$ === "Lam" ||
          !xs.slice(i + 1).some((f) => f?.$ === "Lam" && namesBinder(f, b))
        )
          return false;
      }
      return open ? null : props > 0;
    }
    case "Ref":
    case "App": {
      const [hd, args] = B.term_unapply(w);
      const f = B.term_strip(hd);
      if (f.$ !== "Ref") return false;
      const t = BK.raw[f.k];
      if (t?.$ !== "Def" || t.v === null) return false;
      if (within.has(f.k)) return true;
      // the verdict without arguments is kept only when it assumes no other def
      const free = within.size === 0;
      const memo = predDefs.get(f.k) ?? casesProp(f.k, t.v, [], b);
      if (memo !== null && free) predDefs.set(f.k, memo);
      return memo === true || args.length === 0
        ? memo
        : casesProp(f.k, t.v, args, b);
    }
    default:
      return false;
  }
};
// the family's body names its binder (Exists(Nat, i => P(i)), not Pair's _ => B). Breadth first: a
// binder is named near the top (an argument of the body's call), before the values the call holds
const namesBinder = (f: Term, b: { n: number }): boolean => {
  const i = PROP_VAR + b.n,
    x = B.Var("_", i),
    y = B.Var("_", 2 * FRESH);
  const seen = new Set<Term>();
  let todo: Term[] = [f.f(x)];
  for (let left = NAME_NODES; todo.length && left > 0;) {
    const next: Term[] = [];
    for (const h of todo) {
      const t = B.term_force(h);
      if (seen.has(t) || --left < 0) continue;
      seen.add(t);
      switch (t.$) {
        case "Var":
          if (t.i === i) return true;
          break;
        case "App":
          next.push(t.f, t.x);
          break;
        case "Ctr":
        case "ADT":
          next.push(...t.x);
          break;
        case "Eql":
          next.push(t.a, t.b, t.T);
          break;
        case "All":
          next.push(t.A, t.B(y));
          break;
        case "Lam":
          next.push(t.f(y));
          break;
        case "Ann":
          next.push(t.x);
          break;
      }
    }
    todo = next;
  }
  return false;
};
// every case of def k, applied to args (fresh variables past them), gives a proposition. A case whose
// constructor's fields are unknown is read without the arguments after its match; a def of more than
// PRED_CASES cases is not a predicate
const predDefs = new Map<string, boolean>();
const within = new Set<string>();
const casesProp = (
  k: string,
  v: Term,
  args: Term[],
  b: { n: number },
): Verdict => {
  const leaves: Term[] = [];
  let budget = PRED_CASES,
    vars = 0;
  const fresh = () => B.Var("_", PROP_VAR + PROP_NODES + vars++);
  const walk = (x: Term, xs: Term[]) => {
    if (--budget < 0) return;
    x = B.term_strip(x);
    if (x.$ === "Lam") walk(x.f(xs[0] ?? fresh()), xs.slice(1));
    else if (x.$ === "Mat") {
      const n = BK.book.ctrs[x.k]?.n;
      walk(
        x.h,
        n === undefined
          ? []
          : [...Array.from({ length: n }, fresh), ...xs.slice(1)],
      );
      walk(x.m, xs);
    } else if (x.$ !== "Efq")
      leaves.push(xs.reduce((r: Term, a: Term) => B.App(r, a), x));
  };
  within.add(k);
  try {
    walk(v, args);
    if (budget < 0 || leaves.length === 0) return false;
    let open = false;
    for (const l of leaves) {
      const p = prop(l, b);
      if (p === false) return false;
      if (p === null) open = true;
    }
    return open ? null : true;
  } finally {
    within.delete(k);
  }
};
const isPrem = (A: Term, d: number): boolean => {
  if (isProp(A)) return true;
  if (attempt(FUEL_NF, () => hasMeta(lower(A, d))) !== true) return false;
  const w = wnf(A);
  return !!w && w.$ !== "Typ" && w.$ !== "Qnt" && w.$ !== "Qua";
};
type Dom = { q: Term; k: string; A: Term };
const asAll = (t: Term): Term => {
  const s = B.term_strip(t);
  if (s.$ === "All") return s;
  const w = wnf(t);
  return w?.$ === "All" ? w : null;
};
const arity = (T: Term, n: number): number => {
  let t = T,
    k = 0;
  for (; k < n + 8; k++) {
    const s = asAll(t);
    if (!s) break;
    t = s.B(B.Var("_", META + k));
  }
  return Math.max(k, n);
};
const openMeta = (
  T: Term,
  n: number,
  sol: (Term | null)[] = [],
): { doms: Dom[]; concl: Term } | null => {
  let t = T;
  const doms: Dom[] = [];
  for (let j = 0; j < n; j++) {
    const s = asAll(t);
    if (!s) return null;
    doms.push({ q: s.q, k: s.k, A: s.A });
    t = s.B(sol[j] ?? B.Var("?" + j, META + j));
  }
  return { doms, concl: t };
};
// k's result is a sort (Type, Data, a kind): a type definition, not a program to search
const returnsSort = (k: string): boolean => {
  const t = BK.raw[k];
  const o = t?.$ === "Def" ? attempt(FUEL_NF, () => openMeta(t.T, t.n)) : null;
  const w = o && wnf(o.concl);
  return !!w && (w.$ === "Typ" || w.$ === "Qnt");
};
// k's result (after its parameters) is a proposition: proven, not synthesized
const isLemmaType = (k: string): boolean => {
  const t = BK.raw[k];
  const o =
    t?.$ === "Def"
      ? withOwnFuel(FUEL_NF * 2, () =>
          attempt(FUEL_NF * 2, () => openMeta(t.T, t.n)),
        )
      : null;
  return (
    !!o &&
    withOwnFuel(FUEL_NF * 4, () =>
      attempt(FUEL_NF * 4, () => !!wnf(o.concl) && isProp(o.concl)),
    ) === true
  );
};

// ---- books ----
type Lemma = {
  k: string;
  order: number;
  n: number;
  np: number;
  guarded: boolean;
};
// stub: a law with no def yet, whose def goes at the end of the file
type Src = {
  file: string;
  header: string;
  body: string;
  bodyLine: number;
  stub?: true;
};
type Book = {
  entry: string;
  top: string;
  book: Term;
  raw: Record<string, Term>;
  n0: number;
  order: Map<string, number>;
  files: Map<string, Term>;
  texts: Map<string, string>;
  src: Map<string, Src | null>;
  seen: string[];
  stamp: string;
  hashes: Record<string, string>;
  nfs: Map<number, Term>;
  enums: Map<string, boolean>;
  strict: Map<string, number | null>;
  matched: Map<string, Set<number>>;
  recInfo: Map<string, RecInfo>;
  apply: Map<string, Lemma[]>;
  rw: Map<string, { L: Lemma; side: 0 | 1 }[]>;
  fwd: Map<string, { L: Lemma; j: number }[]>;
  zero: Map<Term, RegExp | null>;
  hidden: Map<string, Term>;
  temps: string[];
  consts: Map<string, Term>;
  cells: Map<string, Term>;
  unread: [string, Term][];
  folds: WeakMap<object, { k: string; w: Term }>;
};
const books = new Map<string, Book>();
let baseBook: Term = null;
const stampOf = (files: string[]) =>
  files
    .map((f) => {
      try {
        const s = fs.statSync(f);
        return s.mtimeMs + ":" + s.size;
      } catch {
        return "-";
      }
    })
    .join(",");
const DEF_LINE = /^(?:@unsafe\s+)?def\s+([A-Za-z0-9_.]+)\??\(/;
const nsOf = (k: string) => (k.includes(":") ? k.slice(0, k.indexOf(":")) : "");
const shortOf = (k: string) =>
  k.includes(":") ? k.slice(k.indexOf(":") + 1) : k;
const lineOf = (str: string, at: number) => str.slice(0, at).split("\n").length;
const todoAt = (body: string): number[] => {
  const out: number[] = [];
  let at = 0;
  for (const line of body.split("\n")) {
    const code = line.replace(/#.*$/, "");
    for (
      let i = code.indexOf("?TODO");
      i >= 0;
      i = code.indexOf("?TODO", i + 1)
    )
      out.push(at + i);
    at += line.length + 1;
  }
  return out;
};
const sha = (s: string) =>
  createHash("sha256").update(s).digest("hex").slice(0, 16);
const spanFile = (t: Term, n = 0): Term => {
  if (!t || typeof t !== "object" || n > 6) return undefined;
  if (t.s?.file) return t.s.file;
  for (const k of ["f", "x", "A", "h", "a"]) {
    const r = typeof t[k] === "object" ? spanFile(t[k], n + 1) : undefined;
    if (r) return r;
  }
  return undefined;
};
const loadBook = async (file: string): Promise<Book | string> => {
  if (!fs.existsSync(file) || !fs.statSync(file).isFile())
    return "no such file: " + file;
  const entry = B.path_slash
    ? B.path_slash(fs.realpathSync(file))
    : fs.realpathSync(file).replaceAll("\\", "/");
  const had = books.get(entry);
  if (had && stampOf(had.seen) === had.stamp) {
    books.delete(entry);
    books.set(entry, had);
    return had;
  }
  if (!baseBook) {
    baseBook = B.book_nil();
    await B.book_load(baseBook, B.BASE_BEND, "", new Map());
  }
  // Base once per worker: each book starts from a copy of its declarations (bend's own book_seed)
  const book = B.book_nil();
  for (const k of Object.keys(baseBook.tlds))
    book.tlds[k] = { ...baseBook.tlds[k] };
  Object.assign(book.ctrs, baseBook.ctrs);
  for (const k of Object.keys(baseBook.tmps))
    book.tmps[k] = new Map(baseBook.tmps[k]);
  book.order.push(...baseBook.order);
  const seen = new Map<string, string | null>([[B.BASE_BEND, ""]]);
  const top = entry.slice(0, entry.lastIndexOf("/") + 1);
  let n0: number;
  try {
    n0 = await B.book_load(book, entry, "", seen, undefined, top);
  } catch (e) {
    return "the file does not load:\n" + errText(e);
  }
  const raw: Record<string, Term> = book.tlds;
  const order = new Map<string, number>();
  book.order.forEach((k: string, i: number) => order.set(k, i));
  const files = new Map<string, Term>();
  for (const k of book.order) {
    const t = raw[k];
    const f =
      t?.$ === "Def"
        ? (spanFile(t.v) ?? spanFile(t.T))
        : t?.$ === "ADT"
          ? spanFile(t.T)
          : undefined;
    if (f) files.set(k, f);
  }
  const deps = [...seen.keys()].filter((f) => f !== B.BASE_BEND);
  const texts = new Map<string, string>(),
    hashes: Record<string, string> = {};
  for (const f of deps) {
    try {
      const t = fs.readFileSync(f, "utf8");
      texts.set(f, t);
      hashes[f] = sha(t);
    } catch {
      /* gone */
    }
  }
  const L: Book = {
    entry,
    top,
    book,
    raw,
    n0,
    order,
    files,
    texts,
    src: new Map(),
    seen: deps,
    stamp: "",
    hashes,
    nfs: new Map(),
    enums: new Map(),
    strict: new Map(),
    matched: new Map(),
    recInfo: new Map(),
    apply: new Map(),
    rw: new Map(),
    fwd: new Map(),
    zero: new Map(),
    hidden: new Map(),
    temps: [],
    consts: new Map(),
    cells: new Map(),
    unread: [],
    folds: new WeakMap(),
  };
  L.stamp = stampOf(L.seen);
  BK = L;
  predDefs.clear();
  // a def with a ?TODO in its source is opaque: computing through a hole makes any two calls equal
  for (const k of book.order)
    if (raw[k]?.$ === "Def" && raw[k].v !== null && !raw[k].b && isOpen(k))
      raw[k] = { ...raw[k], v: null };
  for (const k of book.order)
    if (raw[k]?.$ === "Def" && raw[k].n === 0 && !raw[k].x && raw[k].v !== null)
      L.consts.set(k, raw[k]);
  shareConsts();
  withOwnFuel(FUEL_FINAL, () => {
    try {
      buildIndex();
    } catch (e) {
      if (e === TIMEOUT) throw e;
    }
  });
  books.set(entry, L);
  if (books.size > 3) books.delete(books.keys().next().value!);
  return L;
};
// A def with no parameters (a constant) is one value, but Bend unfolds a def afresh at every use: a goal
// over a large constant holds its own evaluated copy, and every term walk of that goal (its key, its
// normal forms, its targets) walks the whole value, past the node budget, and fails. The search's book
// holds each constant as one lazy cell (Bend's own memo: the machine evaluates a cell once and keeps its
// weak head normal form, with cells for fields), so every goal shares one value, and once a cell is
// evaluated its value reads back as the constant's name, as the source writes it (folds). A cell is its
// content, so a check's verdict is the same; what is claimed PROVEN is checked again on the book as
// written (asWritten). A change to any def's value (hiding, installing) makes the cells fresh: a cell may
// hold a value computed through that def
let written = false;
const shareConsts = () => {
  BK.cells = new Map();
  BK.folds = new WeakMap();
  for (const [k, d] of BK.consts) {
    const cur = BK.raw[k];
    if (cur.v === null || installed.has(k)) continue;
    const v = B.term_cell(d.v);
    BK.cells.set(k, v);
    BK.raw[k] = { ...cur, v };
  }
  BK.unread = [...BK.cells];
};
// a value is keyed by itself, a constructor by its first field: the machine copies a constructor when a
// cell keeps it, but not its fields
const foldKey = (w: Term): object | undefined =>
  w.$ === "Ctr" || w.$ === "ADT" ? w.x[0] : w;
// the evaluated constants, each folded unless it is tiny (a tiny one reads as its value, as constNf unfolds it)
const readConsts = () => {
  if (!BK?.unread.some(([, c]) => c.i !== -1)) return;
  BK.unread = BK.unread.filter(([k, c]) => {
    if (c.i === -1) return true;
    const w = B.term_strip(c);
    const key = foldKey(w);
    if (key && attempt(FUEL_NF, () => lowerB(w, 0, { n: 24 })) === undefined)
      BK.folds.set(key, { k, w });
    return false;
  });
};
// the constant whose evaluated value t is (the same fields, not only equal ones), if any
const foldOf = (t: Term): string | null => {
  const key = foldKey(t);
  const f = key && BK.folds.get(key);
  if (!f) return null;
  if (f.w === t) return f.k;
  return f.w.$ === t.$ &&
    f.w.k === t.k &&
    f.w.x.length === t.x.length &&
    f.w.x.every((x: Term, i: number) => x === t.x[i])
    ? f.k
    : null;
};
// term_strip, with an evaluated constant read as its name
const stripFolded = (x: Term): Term => {
  const s = B.term_strip(x),
    c = foldOf(s);
  return c ? B.Ref(c) : s;
};
const asWritten = <T>(f: () => T): T => {
  const shared = [...BK.cells]
    .filter(([k, c]) => BK.raw[k].v === c)
    .map(([k]) => [k, BK.raw[k]] as const);
  for (const [k, cur] of shared) BK.raw[k] = { ...cur, v: BK.consts.get(k)!.v };
  const was = written;
  written = true;
  try {
    return f();
  } finally {
    written = was;
    for (const [k, cur] of shared) BK.raw[k] = cur;
  }
};
const fileOfDef = (k: string): string =>
  (BK.order.get(k) ?? -1) >= BK.n0 || nsOf(k) === ""
    ? BK.entry
    : BK.top + nsOf(k) + ".bend";
const fileText = (f: string): string => {
  let t = BK.texts.get(f);
  if (t === undefined) {
    t = fs.existsSync(f) ? fs.readFileSync(f, "utf8") : "";
    BK.texts.set(f, t);
  }
  return t;
};
const brackets = (l: string) => {
  let b = 0;
  for (const ch of l.replace(/#.*$/, "")) {
    if ("([{".includes(ch)) b++;
    else if (")]}".includes(ch)) b--;
  }
  return b;
};
const defLine = (lines: string[], name: string): number => {
  let alt = -1;
  for (let i = 0; i < lines.length; i++) {
    const m = DEF_LINE.exec(lines[i]);
    if (!m) continue;
    if (m[1] === name) return i;
    if (alt < 0 && m[1].slice(m[1].indexOf(".") + 1) === name) alt = i;
  }
  return alt;
};
const defSrc = (k: string): Src | null => {
  if (BK.src.has(k)) return BK.src.get(k)!;
  const file = fileOfDef(k);
  const lines = fileText(file).split("\n");
  const li = defLine(lines, shortOf(k));
  let res: Src | null = null;
  if (li >= 0) {
    let he = li;
    for (let depth = 0; he < lines.length; he++) {
      depth += brackets(lines[he]);
      if (depth <= 0 && /:\s*$/.test(lines[he].replace(/#.*$/, ""))) break;
    }
    let be = he + 1;
    for (
      let bd = 0;
      be < lines.length &&
      (lines[be].startsWith(" ") || lines[be].trim() === "" || bd > 0);
      be++
    )
      bd += brackets(lines[be]);
    while (
      be > he + 1 &&
      (lines[be - 1].trim() === "" || lines[be - 1].trim().startsWith("#"))
    )
      be--;
    res = {
      file,
      header: lines.slice(li, he + 1).join("\n"),
      body: lines.slice(he + 1, be).join("\n"),
      bodyLine: he + 1,
    };
  }
  const out = res ?? lawStub(k, file);
  BK.src.set(k, out);
  return out;
};
// a law with no def yet: its fill as Bend reads one, `def NAME(clause names):` (bare names, one per `for`
// clause), with the body ?TODO
const lawStub = (k: string, file: string): Src | null => {
  const t = BK.raw[k];
  if (t?.$ !== "Def" || t.l !== true || t.v !== null) return null;
  const names: string[] = [];
  let T: Term = t.T;
  for (let j = 0; j < t.n; j++) {
    const s = B.term_strip(T);
    if (s.$ !== "All") return null;
    let x = /^[A-Za-z_]\w*$/.test(s.k) && !KEYWORD.test(s.k) ? s.k : "x" + j;
    while (names.includes(x)) x += "_";
    names.push(x);
    T = s.B(B.Var(x, FRESH + j));
  }
  return {
    file,
    header: "def " + shortOf(k) + "(" + names.join(", ") + "):",
    body: "  ?TODO",
    bodyLine: -1,
    stub: true,
  };
};
const openNames = new Map<string, Set<string>>();
const isOpen = (k: string): boolean => {
  const source = BK.files.get(k)?.str;
  if (!source) return false;
  let names = openNames.get(source);
  if (!names) {
    names = new Set();
    let current = "";
    for (const line of source.split("\n")) {
      const def = DEF_LINE.exec(line);
      if (def) current = def[1];
      else if (/^\S/.test(line)) current = "";
      else if (current && todoAt(line).length) {
        names.add(current);
        names.add(current.slice(current.indexOf(".") + 1));
      }
    }
    openNames.set(source, names);
  }
  return names.has(shortOf(k));
};
const ownDefs = (): string[] =>
  [...new Set<string>(BK.book.order.slice(BK.n0))].filter(
    (k) => BK.raw[k]?.$ === "Def" && !k.includes("~") && !BK.raw[k].b,
  );
const resolveDef = (nm: string): string | string[] => {
  const own = ownDefs();
  const exact = own.filter((x) => shortOf(x) === nm || x === nm);
  const local = nm.includes(".") ? nm.slice(nm.indexOf(".") + 1) : nm;
  const m = exact.length
    ? exact
    : own.filter((x) => shortOf(x) === local || shortOf(x).endsWith("." + nm));
  return m.length === 1 ? m[0] : m.map(shortOf);
};

// ---- the lemma index: by the head of each conclusion, of each equation side, of each premise ----
const buildIndex = () => {
  BK.apply = new Map();
  BK.rw = new Map();
  BK.fwd = new Map();
  for (const k of Object.keys(BK.raw)) {
    try {
      indexLemma(k);
    } catch (e) {
      if (e === TIMEOUT) throw e;
    }
  }
  sortIndex();
};
const indexLemma = (k: string) => {
  const add = <V>(m: Map<string, V[]>, key: string, v: V) => {
    let a = m.get(key);
    if (!a) m.set(key, (a = []));
    a.push(v);
  };
  const t = BK.raw[k];
  if (
    t?.$ !== "Def" ||
    (t.v === null && t.b !== true) ||
    t.i ||
    k.includes("~")
  )
    return;
  const L: Lemma = {
    k,
    order: BK.order.get(k) ?? -1,
    n: arity(t.T, t.n),
    np: t.n,
    guarded: false,
  };
  const o = withOwnFuel(FUEL_NF * 2, () =>
    attempt(FUEL_NF * 2, () => openMeta(t.T, L.n)),
  );
  const c = o && attempt(20000, () => lower(o.concl, 0));
  if (!o || !c) return;
  L.guarded = withOwnFuel(FUEL_NF, () =>
    o.doms.some((dm) => attempt(FUEL_NF / 4, () => isProp(dm.A)) === true),
  );
  const hk = headKey(c);
  if (hk === "V" || hk === "*" || hk === "Typ") return;
  add(BK.apply, hk, L);
  const cn = t.n > 0 ? nf(o.concl, 0) : null;
  const nk = cn ? headKey(cn) : "*";
  if (nk !== hk && !/^(\*|V|E\|\*|E\|V)$/.test(nk)) add(BK.apply, nk, L);
  for (const e of [c, cn]) {
    if (e?.$ !== "Eql") continue;
    for (const side of [0, 1] as const) {
      const sk = headKey(side === 0 ? e.a : e.b);
      const ok =
        sk.startsWith("R:") ||
        (t.n === 0 && (sk.startsWith("C:") || sk.startsWith("A:")));
      if (
        ok &&
        !(BK.rw.get(sk) ?? []).some((x) => x.L.k === k && x.side === side)
      )
        add(BK.rw, sk, { L, side });
    }
  }
  if (t.x === 0)
    o.doms.forEach((dm, j) => {
      const P = attempt(20000, () => lower(dm.A, 0));
      const pk = P && headKey(P);
      // a premise with a head says which facts select the lemma; a bare {?a == ?b} says nothing
      if (pk && !/^(\*|V|E\|\*|E\|V)$/.test(pk) && hasMeta(P))
        add(BK.fwd, pk, { L, j });
    });
};
// the head index is a fast path; a pattern whose head is a bare variable waits in the wildcard bucket
// of its kind ("E|*" for an equation, "*" otherwise), consulted by every lookup
const wildOf = (key: string) => (key.startsWith("E|") ? "E|*" : "*");
const bucket = <V>(m: Map<string, V[]>, key: string): V[] => {
  const w = wildOf(key);
  return w === key
    ? (m.get(key) ?? [])
    : [...(m.get(key) ?? []), ...(m.get(w) ?? [])];
};
const sortIndex = () => {
  for (const v of BK.apply.values()) v.sort((a, b) => b.order - a.order);
  for (const v of BK.rw.values()) v.sort((a, b) => b.L.order - a.L.order);
  for (const v of BK.fwd.values()) v.sort((a, b) => b.L.order - a.L.order);
};
// a lemma a goal may call: above the goal's def in file order (Bend checks defs in order)
// a template lemma is usable anywhere: Bend instantiates it at closed ~ arguments (unification or a closed
// constant gives them; a step whose ~ argument is not closed is refused by Bend's own rule)
const usableLemma = (g: Goal, L: Lemma): boolean =>
  L.order < g.own.order && L.k !== g.own.k && !BK.hidden.has(L.k);

// ---- printing, errors ----
const zeroFix = (s: string, file: Term): string => {
  let re = BK.zero.get(file);
  if (re === undefined) {
    const names = Object.keys(BK.raw)
      .filter((k) => BK.raw[k]?.$ === "Def" && BK.raw[k].n === 0 && BK.raw[k].v)
      .map((k) => B.name_show(file, k))
      .filter((n: string) => /^[A-Za-z_][\w.]*$/.test(n));
    re = names.length
      ? new RegExp(
          "(?<![\\w.])(" +
            names
              .sort((a, b) => b.length - a.length)
              .map((n) => n.replace(/\./g, "\\."))
              .join("|") +
            ")(?![\\w.(])",
          "g",
        )
      : null;
    BK.zero.set(file, re);
  }
  const t = re ? s.replace(re, "$1()") : s;
  // a template's constant prints as its name (comm3~op as op)
  return constNames.size && t.includes("~")
    ? t.replace(
        /(?<![\w.])([A-Za-z_][\w.]*)~([A-Za-z_]\w*)/g,
        (m, a: string, b: string) =>
          constNames.get(a + "~" + b) ??
          constNames.get(a.slice(a.indexOf(".") + 1) + "~" + b) ??
          m,
      )
    : t;
};
type RenMap = Map<number, { k: string; i: number }>;
const EMPTY_STR_SET = new Set<string>();
const pickBinder = (base: string, used: Set<string>): string => {
  const raw = base.replace(/\^.*$/, "").replace(/[^A-Za-z0-9_]/g, "");
  const b = raw && !/^\d/.test(raw) && raw !== "_" ? raw : "v";
  for (let i = 0; ; i++) {
    const nm = i === 0 ? b : b + String(i);
    if (!used.has(nm) && !KEYWORD.test(nm)) {
      used.add(nm);
      return nm;
    }
  }
};
const withRenames = <T>(
  ren: RenMap,
  used: Set<string>,
  oldIs: number[],
  oldKs: string[],
  dep: number,
  f: (ks: string[], is: number[]) => T,
): T => {
  const ks: string[] = [],
    is: number[] = [],
    prevs: ({ k: string; i: number } | undefined)[] = [];
  for (let j = 0; j < oldKs.length; j++) {
    const k = pickBinder(oldKs[j], used);
    ks.push(k);
    is.push(dep + j);
    prevs.push(ren.get(oldIs[j]));
    ren.set(oldIs[j], { k, i: dep + j });
  }
  try {
    return f(ks, is);
  } finally {
    for (let j = 0; j < prevs.length; j++)
      if (prevs[j]) ren.set(oldIs[j], prevs[j]!);
      else ren.delete(oldIs[j]);
  }
};
const staleVar = (t: Term, names: string[]): boolean =>
  t.$ === "Var" &&
  t.i >= 0 &&
  t.i < names.length &&
  !!names[t.i] &&
  names[t.i] !== "_" &&
  t.k !== names[t.i];
const needsAlpha = (
  t0: Term,
  names: string[],
  used: Set<string>,
  dep0: number,
): boolean => {
  const walk = (t: Term, dep: number): boolean => {
    switch (t.$) {
      case "Var":
        return staleVar(t, names);
      case "App":
        return walk(t.f, dep) || walk(t.x, dep);
      case "Ctr":
      case "ADT":
        return t.x.some((x: Term) => walk(x, dep));
      case "Eql":
        return walk(t.a, dep) || walk(t.b, dep) || walk(t.T, dep);
      case "Typ":
        return walk(t.g, dep);
      case "Min":
        return walk(t.a, dep) || walk(t.b, dep);
      case "Ann":
        return walk(t.x, dep) || walk(t.T, dep);
      case "Mat":
        return walk(t.h, dep) || walk(t.m, dep);
      case "Rwt":
        return walk(t.e, dep) || walk(t.p, dep) || walk(t.f, dep);
      case "All":
        return (
          t.i !== dep ||
          badBinder(t.k, used) ||
          walk(t.A, dep) ||
          walk(t.B, dep + 1)
        );
      case "Lam":
        return t.i !== dep || badBinder(t.k, used) || walk(t.f, dep + 1);
      case "Let":
        return (
          t.k.some(
            (k: string, j: number) => t.i[j] !== dep + j || badBinder(k, used),
          ) ||
          t.v.some((v: Term) => walk(v, dep)) ||
          walk(t.f, dep + t.k.length)
        );
      default:
        return false;
    }
  };
  return walk(t0, dep0);
};
const badBinder = (k: string, used: Set<string>): boolean =>
  !k ||
  k === "_" ||
  used.has(k) ||
  KEYWORD.test(k) ||
  !/^[A-Za-z_]\w*$/.test(k);
const hasStaleOrBinder = (t0: Term, names: string[]): 0 | 1 | 2 => {
  let r: 0 | 1 | 2 = 0;
  some(t0, (x) => {
    if (x.$ === "Lam" || x.$ === "All" || x.$ === "Let") {
      r = 2;
      return true;
    }
    if (staleVar(x, names)) r = 1;
    return false;
  });
  return r;
};
// alpha-rename inner binders and sync stale Var names (from BK.nfs) so term_show never emits `name^i` or `ref^`
const alphaClean = (t0: Term, names: string[], file: Term): Term => {
  const kind = hasStaleOrBinder(t0, names);
  if (kind === 0) return t0;
  const used = kind === 2 ? new Set<string>(names) : EMPTY_STR_SET;
  if (kind === 2) {
    some(t0, (x) => {
      if (x.$ === "Ref") used.add(B.name_show(file, x.k));
      return false;
    });
    if (!needsAlpha(t0, names, used, names.length)) return t0;
  }
  const ren: RenMap = new Map();
  const go = (t: Term, dep: number): Term => {
    const sub = (x: Term) => go(x, dep);
    switch (t.$) {
      case "Var": {
        const r = ren.get(t.i);
        return r
          ? B.Var(r.k, r.i)
          : staleVar(t, names)
            ? B.Var(names[t.i], t.i)
            : t;
      }
      case "App":
        return B.App(sub(t.f), sub(t.x), t.s);
      case "Ctr":
        return B.Ctr(t.k, t.x.map(sub), t.s);
      case "ADT":
        return B.ADT(t.k, t.x.map(sub), t.s, t.r);
      case "Eql":
        return B.Eql(sub(t.a), sub(t.b), sub(t.T), t.s);
      case "Typ":
        return B.Typ(sub(t.g), t.s);
      case "Min":
        return B.Min(sub(t.a), sub(t.b), t.s);
      case "Ann":
        return B.Ann(sub(t.x), sub(t.T), t.s);
      case "Mat":
        return B.Mat(t.k, sub(t.h), sub(t.m), t.s);
      case "Rwt":
        return B.Rwt(sub(t.e), sub(t.p), sub(t.f), t.s);
      case "All": {
        const A = sub(t.A);
        return withRenames(ren, used, [t.i], [t.k], dep, ([k]) =>
          B.All(t.q, k, dep, A, go(t.B, dep + 1), t.s),
        );
      }
      case "Lam":
        return withRenames(ren, used, [t.i], [t.k], dep, ([k]) =>
          B.Lam(k, dep, go(t.f, dep + 1), t.s, t.q),
        );
      case "Let": {
        const vs = t.v.map(sub);
        return withRenames(ren, used, t.i, t.k, dep, (ks, is) =>
          B.Let(ks, is, vs, go(t.f, dep + ks.length), t.s, t.q),
        );
      }
      default:
        return t;
    }
  };
  return go(t0, names.length);
};
const clip = (s: string, n: number) =>
  s.length > n ? s.slice(0, n) + " … [" + (s.length - n) + " more chars]" : s;
const show = (t: Term, names: string[], file: Term): string =>
  zeroFix(
    B.term_show(alphaClean(t, names, file), -1, names.slice(), file),
    file,
  );
const showCut = (
  t: Term,
  d: number,
  names: string[],
  file: Term,
  nodes = 400,
): string => {
  try {
    return B.term_show(
      lowerB(t, d, { n: nodes }, true),
      -1,
      names.slice(),
      file,
    );
  } catch (e) {
    return (
      "<not printable: " + String((e as Error)?.message ?? e).slice(0, 80) + ">"
    );
  }
};
const errText = (e: Term): string => {
  if (e instanceof Stop) return "not decided: " + e.why;
  if (e?.$ !== "Err") return String(e?.message ?? e).slice(0, 1500);
  const file = e.spn?.file;
  const names: string[] = B.ctx_scope(e.ctx);
  const d = names.length;
  try {
    return withFuel(FUEL_FINAL, () => {
      const out: string[] = ["Error:"];
      const ex = (x: Term) =>
        typeof x === "string" ? x : clip(showCut(x, d, names, file), 1200);
      if (e.obs === undefined) out.push("- message  : " + ex(e.exp));
      else out.push("- expected : " + ex(e.exp), "- observed : " + ex(e.obs));
      for (const [i, a] of B.pmap_to_array(e.ctx).sort(
        (x: Term, y: Term) => x[0] - y[0],
      ))
        out.push(
          "- " +
            a.k +
            " : " +
            clip(showCut(a.T, i, names.slice(0, i), file, 2000), 400),
        );
      if (e.spn) {
        const at = lineOf(e.spn.file.str, e.spn.beg),
          lns = e.spn.file.str.split("\n");
        out.push(
          "Location: " +
            (e.def ? B.name_show(file, e.def) : "") +
            "\n" +
            lns
              .slice(Math.max(0, at - 2), at + 1)
              .map((l: string, j: number) => {
                const i = Math.max(0, at - 2) + j + 1;
                return (
                  String(i).padStart(5) +
                  (i === at ? ">| " : " | ") +
                  clip(l, 300)
                );
              })
              .join("\n"),
        );
      }
      return out.join("\n") + (e.nte ? "\n" + e.nte : "");
    });
  } catch {
    return (
      "Error: " +
      (typeof e.exp === "string" ? e.exp : "(not printable within its budget)")
    );
  }
};
const firstLine = (e: Term) =>
  errText(e).split("\n").slice(0, 3).join(" ").slice(0, 300);

// ---- goals: what the checker reports at a ?TODO ----
type Raw = {
  book: Term;
  lhs: Term;
  qt: Term;
  ty: Term;
  ctx: Term;
  d: number;
  tm: Term;
};
let sink: Raw[] | null = null;
BR.hole = (h: Raw) => {
  if (sink) sink.push(h);
};
// a def whose body is searched: the target, or a helper made by a lift (level: helpers above it)
// consts: a template's ~ parameters, which Bend makes constants (k~name, opaque, reusable), named as the
// header names them: in scope for every step's text, printed back by name, and hypotheses like any other
type Owner = {
  k: string;
  short: string;
  root: string;
  T: Term;
  n: number;
  x: number;
  order: number;
  file: Term;
  level: number;
  consts: { name: string; key: string }[];
};
const constNames = new Map<string, string>(); // short key (comm3~op) -> its name (op)
// pend: binders the goal still has to bind, named pnames (a def's parameters, a case's fields): they can
// be split with descent (Bend refines lhs at a match on them); a goal with pend 0 is a leaf
type Goal = {
  own: Owner;
  book: Term;
  lhs: Term;
  qt: Term;
  ty: Term;
  ctx: Term;
  d: number;
  names: string[];
  env: Term;
  ckey: number;
  pend: number;
  pnames: string[];
  split: boolean;
  path: string;
  prefer?: string;
  unpacked?: ReadonlySet<number>;
};
const LD = (g: Goal) => g.d + 1; // a goal's terms are lowered one level below its context: `_` is level d
const sh = (g: Goal, t: Term): string => show(t, [...g.names, "_"], g.own.file);
const ann = (g: Goal, i: number): Term => B.pmap_get(g.ctx, i);
const qn = (q: Term): number => (q.$ === "None" ? 0 : q.$ === "Lone" ? 1 : 2);
const owner = (k: string, level = 0, root = shortOf(k)): Owner => {
  const t = BK.raw[k];
  const consts: { name: string; key: string }[] = [];
  if (t.x > 0) {
    const header = headerNames(k, t.n);
    let T: Term = t.T;
    for (let j = 0; j < t.x; j++) {
      const s = B.term_strip(T);
      if (s.$ !== "All") break;
      const key = k + "~" + s.k;
      consts.push({ name: header?.[j] ?? s.k, key });
      constNames.set(shortOf(key), header?.[j] ?? s.k);
      T = s.B(B.Ref(key));
    }
  }
  return {
    k,
    short: shortOf(k),
    root,
    T: t.T,
    n: t.n,
    x: t.x ?? 0,
    order: BK.order.get(k) ?? BK.book.order.length,
    file: BK.files.get(k),
    level,
    consts,
  };
};
const goalOf = (
  h: Raw,
  own: Owner,
  pnames: string[],
  split: boolean,
  path: string,
): Goal => {
  const names = B.ctx_scope(h.ctx).slice(0, h.d);
  while (names.length < h.d) names.push("_");
  let env = null,
    ckey = 0;
  for (let i = 0; i < h.d; i++) {
    const a = B.pmap_get(h.ctx, i);
    env = B.list_set(env, i, B.Var(names[i], i));
    ckey = mixH(
      ckey,
      a ? qn(a.q) : 3,
      strH(names[i]),
      a ? (attempt(FUEL_NF, () => H(lower(a.T, i))) ?? 0) : 0,
    );
  }
  const pend = Math.min(pnames.length, h.lhs?.n ?? 0);
  return {
    own,
    book: h.book,
    lhs: h.lhs,
    qt: h.qt,
    ty: h.ty,
    ctx: h.ctx,
    d: h.d,
    names,
    env,
    ckey,
    pend,
    pnames: pnames.slice(0, pend),
    split,
    path,
  };
};
let unkeyed = 0;
const goalKey = (g: Goal, N: Term): number =>
  attempt(FUEL_NF, () =>
    mixH(
      g.ckey,
      qn(g.qt),
      g.pend,
      strH(g.pnames.join(",")),
      H(N ?? lower(g.ty, LD(g))),
    ),
  ) ?? -++unkeyed;
const dirOf = (f: string) =>
  f.slice(0, Math.max(f.lastIndexOf("/"), f.lastIndexOf("\\")) + 1);
const parserAt = (
  str: string,
  file: Term,
  names: string[],
  pos = 0,
  dir = BK.top,
  consts: { name: string }[] = [],
): Term => {
  const p = B.parse_new(BK.book, dir, str, file?.ns ?? "", file?.al ?? {});
  p.pos = pos;
  p.frs = names.length + consts.length;
  // consts first (outermost: a context name of the same spelling shadows them), at levels past the context
  consts.forEach((c, j) => B.parse_push(p, c.name, names.length + j));
  names.forEach((k, i) => {
    if (k !== "_") B.parse_push(p, k, i);
  });
  return p;
};
const withHols = <T>(f: () => T): T => {
  const h = BK.book.hols;
  try {
    return f();
  } finally {
    BK.book.hols = h;
  }
};
const parseAt = (g: Goal, text: string): { tm: Term; p: Term } => {
  const consts = g.own.consts ?? [];
  const p = parserAt(text, g.own.file, g.names, 0, BK.top, consts);
  let env = g.env;
  consts.forEach((c, j) => {
    env = B.list_set(env, g.names.length + j, B.Ref(c.key));
  });
  const lt = withHols(() => {
    const t = B.parse_block(p);
    B.parse_skip(p);
    if (p.pos < text.length) B.parse_fail(p, "the end of the fragment");
    return t;
  });
  return { tm: B.term_higher(lt, env), p };
};
// text checked at g: its holes in text order (each with its exact goal), or a throw (Err or Stop). A
// binder of g's context used beyond its quantity fails here (Bend closes it outside the hole)
type Captured = { holes: Raw[]; us: Term };
const capture = (g: Goal, text: string): Captured => {
  const { tm, p } = parseAt(g, text);
  const saved = sink,
    mine: Raw[] = [];
  sink = mine;
  let c: Term;
  try {
    c = B.term_check(g.book, g.lhs, tm, g.qt, g.ty, g.ctx, g.d);
  } finally {
    sink = saved;
  }
  if (g.qt.$ !== "None") {
    for (const [i, a] of B.pmap_to_array(g.ctx)) {
      const u = B.pmap_get(c.us, i) ?? B.None();
      if (B.quant_join(u, a.q).$ !== a.q.$) throw LIN;
    }
  }
  const seen = new Set<number>();
  const holes = mine
    .filter(
      (h) =>
        h.tm.s?.file === p && !seen.has(h.tm.s.beg) && seen.add(h.tm.s.beg),
    )
    .sort((a, b) => a.tm.s.beg - b.tm.s.beg);
  return { holes, us: c.us };
};
const tryCapture = (
  g: Goal,
  text: string,
  fuel = FUEL_CHECK,
): Captured | undefined => attempt(fuel, () => capture(g, text));
const tryText = (g: Goal, text: string): boolean =>
  tryCapture(g, text) !== undefined;
// a body for def k (indented, under its header): its value and its holes (offsets into the body)
type Checked = { v: Term; holes: { raw: Raw; at: number }[] };
const checkDef = (k: string, body: string, header?: string): Checked => {
  const def = BK.raw[k],
    file = BK.files.get(k),
    ds = defSrc(k);
  const head = header ?? ds!.header;
  const str = head + "\n" + body + "\n";
  const p = parserAt(
    str,
    file,
    [],
    str.indexOf("(") + 1,
    dirOf(ds?.file ?? BK.entry),
  );
  const v = withHols(() => {
    const tele = B.parse_tele(p, ")");
    p.pos = head.length;
    const vars = tele.map((c: Term) => ({
      $: "PVar",
      k: c[1],
      i: c[2],
      q: B.Lone(),
      s: c[4],
    }));
    const b = B.body_flatten(B.parse_body(p), vars, () => p.frs++);
    B.parse_skip(p);
    if (p.pos < str.length) B.parse_fail(p, "the end of the body");
    return B.term_higher(b);
  });
  const saved = sink,
    mine: Raw[] = [];
  sink = mine;
  try {
    B.def_check(BK.book, k, { ...def, v });
  } finally {
    sink = saved;
  }
  const seen = new Set<number>();
  const holes = mine
    .filter(
      (h) =>
        h.tm.s?.file === p && !seen.has(h.tm.s.beg) && seen.add(h.tm.s.beg),
    )
    .sort((a, b) => a.tm.s.beg - b.tm.s.beg)
    .map((raw) => ({ raw, at: raw.tm.s.beg - head.length - 1 }));
  return { v, holes };
};
const checkErr = (
  k: string,
  body: string,
  header?: string,
  cap = FUEL_FINAL,
): Term => {
  try {
    withFuel(cap, () => checkDef(k, body, header));
    return null;
  } catch (e) {
    return e ?? "error";
  }
};
const stmtErr = (k: string): Term => {
  const t = BK.raw[k];
  if (t?.$ !== "Def") return null;
  try {
    withFuel(FUEL_FINAL, () =>
      B.term_check(
        BK.book,
        { t: B.Ref(k), n: 0, def: k, qs: [], u: t.u },
        t.T,
        B.None(),
        B.Typ(B.Qua(B.Lone())),
        B.ctx_nil(),
        0,
      ),
    );
    return null;
  } catch (e) {
    return e === OOF ? null : e;
  }
};
const KEYWORD =
  /^(def|type|law|match|case|do|return|for|exs|where|is|import|Type|Data|Kind|Quant|if|else|with)$/;
const fresh = (g: Goal, base: string, used: Set<string>): string => {
  const b = base.replace(/[^A-Za-z0-9_]/g, "") || "x";
  for (let i = 0; ; i++) {
    const nm = i === 0 ? b : b + String(i);
    const q = (g.own.file?.ns ?? "") === "" ? nm : g.own.file.ns + ":" + nm;
    if (
      !used.has(nm) &&
      !(q in BK.raw) &&
      !(nm in BK.raw) &&
      nm !== "_" &&
      !KEYWORD.test(nm) &&
      !/^\d/.test(nm)
    ) {
      used.add(nm);
      return nm;
    }
  }
};
// the parameter names as k's header writes them (a law's fill renames them)
const headerNames = (k: string, n: number): string[] | null => {
  const ds = defSrc(k),
    file = BK.files.get(k);
  if (!ds || !file) return null;
  const p = parserAt(ds.header, file, [], ds.header.indexOf("(") + 1);
  const tele = attempt(FUEL_NF, () => withHols(() => B.parse_tele(p, ")")));
  return tele && tele.length === n ? tele.map((c: Term) => c[1]) : null;
};
// the root goal of def k: Bend's own def check reaches its body, a bare ?TODO, with every parameter
// pending (a template's ~ parameters are consumed first, as Bend does)
const rootGoal = (own: Owner): Goal | null => {
  const def = BK.raw[own.k];
  let v: Term = B.Hol("TODO");
  for (let j = 0; j < own.x; j++) {
    const inner = v;
    v = B.Lam("_", 0, () => inner);
  }
  const saved = sink,
    mine: Raw[] = [];
  sink = mine;
  try {
    attempt(FUEL_CHECK, () => B.def_check(BK.book, own.k, { ...def, v }));
  } finally {
    sink = saved;
  }
  const h = mine[0];
  if (!h) return null;
  const names = headerNames(own.k, def.n)?.slice(own.x) ?? [];
  let t = h.ty;
  for (let j = names.length; j < (h.lhs?.n ?? 0); j++) {
    const s = asAll(t);
    if (!s) break;
    names.push(s.k || "x" + j);
    t = s.B(B.Var(s.k, FRESH + j));
  }
  return goalOf(h, own, names, false, "");
};
// the next pending binder bound by a lambda: +x (reusable) where Bend allows it, else x
const introOne = (
  g: Goal,
  reusable: boolean,
): { g: Goal; x: string; plus: boolean } | null => {
  const x = g.pnames[0];
  const t = asAll(g.ty);
  const tryPlus = reusable && t?.q.$ === "Lone";
  for (const mark of tryPlus ? ["+", ""] : [""]) {
    const r = tryCapture(g, mark + x + " => ?TODO");
    if (r?.holes.length === 1)
      return {
        g: goalOf(r.holes[0], g.own, g.pnames.slice(1), g.split, g.path),
        x,
        plus: mark === "+",
      };
  }
  return null;
};
type Bound = { x: string; plus: boolean };
const introAll = (g0: Goal): { g: Goal; xs: Bound[] } | null => {
  let g = g0;
  const xs: Bound[] = [];
  while (g.pend > 0) {
    const r = introOne(g, true);
    if (!r) return null;
    xs.push({ x: r.x, plus: r.plus });
    g = r.g;
  }
  return { g, xs };
};
const leafOf = (g: Goal): Goal => (g.pend > 0 ? (introAll(g)?.g ?? g) : g);
// a match on pending binder j: the first j bound, then a λ-match whose arms Bend types (refining lhs)
type ArmInfo = {
  ctr: string;
  label: string;
  fields: string[];
  nat: boolean;
  g: Goal;
};
type Split = { pre: Bound[]; x: string; arms: ArmInfo[] };
const split = (g0: Goal, j: number): Split | null => {
  let g = g0;
  const pre: Bound[] = [];
  for (let i = 0; i < j; i++) {
    const r = introOne(g, true);
    if (!r) return null;
    pre.push({ x: r.x, plus: r.plus });
    g = r.g;
  }
  const t = wnf(g.ty);
  if (!t || t.$ !== "All" || t.q.$ === "None") return null;
  const A = wnf(t.A);
  const adt =
    A?.$ === "ADT"
      ? attempt(FUEL_NF, () => B.book_adt(g.book, A, g.ctx, g.own.k))
      : null;
  if (!adt || adt.c.length === 0 || adt.c.length > 12) return null;
  const labels = adt.c.map((c: Term) => B.name_show(g.own.file, c.k));
  const r = tryCapture(
    g,
    "\\{" + labels.map((l: string) => l + ": ?TODO").join("; ") + "}",
  );
  if (!r || r.holes.length !== adt.c.length) return null;
  const used = new Set([...g.names, ...g.pnames]);
  const sname = g.pnames[0];
  const arms = adt.c.map((c: Term, i: number): ArmInfo => {
    const h = r.holes[i];
    const isNat = c.k === "Succ" || c.k === "Zero";
    const fields: string[] = [];
    let cur = h.ty;
    for (let f = 0; f < c.n; f++) {
      const s = asAll(cur);
      const base = isNat
        ? sname.length <= 2
          ? sname + "p"
          : "p"
        : s?.k || "f" + f;
      fields.push(fresh(g, base, used));
      cur = s ? s.B(B.Var("_", FRESH + f)) : cur;
    }
    return {
      ctr: c.k,
      label: labels[i],
      fields,
      nat: isNat,
      g: goalOf(
        h,
        g.own,
        [...fields, ...g.pnames.slice(1)],
        true,
        g.path + "/" + shortOf(c.k),
      ),
    };
  });
  return { pre, x: g.pnames[0], arms };
};
const isData = (g: Goal, A: Term) =>
  attempt(FUEL_NF, () => {
    B.term_check(
      g.book,
      g.lhs,
      A,
      B.None(),
      B.Typ(B.Qua(B.Many())),
      g.ctx,
      g.d,
    );
    return true;
  }) === true;
// the pending binders worth a split: those that block evaluation (in the goal or a hypothesis), then
// enumerations, then records (one arm: no branching)
const MAX_SIGMA_UNPACK = 4;
const isSigma = (A: Term): boolean => A?.$ === "ADT" && A.k === "Sigma";
const sigmaSplits = (path: string): number =>
  path.match(/\/Tuple/g)?.length ?? 0;
const frameDrivers = (
  t: Term,
  d0: number,
  pend: number,
): { drivers: Set<number>; frames: Set<number> } => {
  const drivers = new Set<number>(),
    frames = new Set<number>();
  let left = 64;
  some(t, (x) => {
    if (--left < 0) return true;
    if (x.$ !== "App") return false;
    const [hd, xs] = B.term_unapply(x);
    if (hd.$ !== "Ref") return false;
    const info = recInfoOf(hd.k);
    if (!info.recursive) return false;
    const ms = matchedOf(hd.k);
    for (let j = 0; j < xs.length; j++) {
      const a = xs[j];
      if (a.$ !== "Var" || a.i < d0 || a.i >= d0 + pend) continue;
      const idx = a.i - d0;
      if (ms.has(j)) drivers.add(idx);
      else if (info.unchanged.has(j)) frames.add(idx);
    }
    return false;
  });
  for (const d of drivers) frames.delete(d);
  return { drivers, frames };
};
const hasLoopUpdater = (t0: Term): boolean => {
  let left = 64;
  return some(t0, (x) => {
    if (--left < 0) return false;
    if (x.$ !== "App") return false;
    const [hd, xs] = B.term_unapply(x);
    if (hd.$ !== "Ref") return false;
    const info = recInfoOf(hd.k);
    if (!info.recursive || info.updaters.size === 0) return false;
    for (const [j, us] of info.updaters) {
      const a = xs[j];
      if (a?.$ !== "App") continue;
      const uh = B.term_unapply(a)[0];
      if (uh.$ === "Ref" && us.has(uh.k)) return true;
    }
    return false;
  });
};
const splitCands = (
  n: Goal,
  lg: Goal | null,
): { cands: number[]; sigmas: Set<number> } => {
  const out: number[] = [],
    sigmas: number[] = [],
    records: number[] = [],
    enums: number[] = [],
    words = new Set<number>();
  let t: Term = n.ty;
  for (let j = 0; j < n.pend; j++) {
    const s = asAll(t);
    if (!s) break;
    const A = s.q.$ !== "None" ? wnf(s.A) : null;
    const a = A?.$ === "ADT" ? BK.raw[A.k] : null;
    const isWord =
      a?.$ === "ADT" && a.c.some((c: Term) => /(^|[.:])W(Con|Nil)$/.test(c.k));
    if (isWord && /(^|[/.])(U32|F32|WCon|WNil)(\/|$)/.test(n.path))
      words.add(j);
    if (isSigma(A) && sigmaSplits(n.path) < MAX_SIGMA_UNPACK) sigmas.push(j);
    else if (
      a?.$ === "ADT" &&
      a.c.length === 1 &&
      a.c[0].n > 0 &&
      !/^(U32|F32|Chr|Word)$/.test(A.k) &&
      !/\b(?:WCon|WNil)$/.test(a.c[0].k)
    )
      records.push(j);
    if (
      a?.$ === "ADT" &&
      a.c.length >= 2 &&
      a.c.length <= 4 &&
      a.c.every((c: Term) => c.n === 0)
    )
      enums.push(j);
    t = s.B(B.Var(n.pnames[j] ?? "_", n.d + j));
  }
  const add = (j: number) => {
    if (j >= 0 && j < n.pend && !out.includes(j) && !words.has(j)) out.push(j);
  };
  if (lg) {
    const blk: Term[] = [];
    const N = nf(lg.ty, LD(lg), false, 8000);
    if (N) {
      // recursive loop drivers come ahead of unchanged frame parameters
      const { drivers } = frameDrivers(N, n.d, n.pend);
      for (const j of drivers) add(j);
      blockers(N, blk);
    }
    for (let i = lg.d - 1; i >= 0; i--) {
      const a = ann(lg, i);
      const h = a && nf(a.T, LD(lg), false, 2000);
      if (h) blockers(h, blk);
    }
    let s = asAll(lg.ty);
    for (let k = 0; s && k < 8; k++, s = asAll(s.B(B.Var("_", FRESH + k)))) {
      const h = nf(s.A, LD(lg), false, 2000);
      if (h) blockers(h, blk);
    }
    blk.filter((x) => x.$ === "Var").forEach((x) => add(x.i - n.d));
  }
  enums.forEach(add);
  // a datatype binder no blocker names is still a candidate (structural recursion on it), last
  for (let j = 0; j < n.pend; j++)
    if (!records.includes(j) && !sigmas.includes(j)) add(j);
  const depth = n.path.split("/").length - 1;
  const branching = out.slice(0, depth >= 4 ? 1 : depth >= 2 ? 2 : 4);
  const oneSigma = sigmas.slice(0, 1).filter((j) => !branching.includes(j));
  return {
    cands: [
      ...oneSigma,
      ...branching,
      ...records
        .slice(-2)
        .reverse()
        .filter((j) => !branching.includes(j) && !oneSigma.includes(j)),
    ],
    sigmas: new Set(sigmas),
  };
};

// ---- facts: hypotheses, and what follows from one in one step ----
type Fact = {
  pf: string;
  T: Term;
  N: Term;
  q: Term;
  i: number;
  empty?: boolean;
  A?: Term;
  fwd?: boolean;
};
const symText = (g: Goal, E: Term, e: string) =>
  "Equal.sym(" +
  sh(g, E.T) +
  ", " +
  sh(g, E.a) +
  ", " +
  sh(g, E.b) +
  ", " +
  e +
  ")";
const elim = (
  g: Goal,
  T: Term,
  arm: (k: string, fs: string[]) => string,
): string | null => {
  const w = wnf(B.term_higher(T, g.env));
  const adt = w?.$ === "ADT" ? BK.raw[w.k] : null;
  if (adt?.$ !== "ADT" || adt.c.length === 0 || adt.c.length > 12) return null;
  const used = new Set(g.names);
  const chain = adt.c.reduceRight((acc: string, c: Term) => {
    const fs = Array.from({ length: c.n }, (_, i) => fresh(g, "f" + i, used));
    return (
      "\\{" +
      B.name_show(g.own.file, c.k) +
      ": " +
      fs.map((f) => f + " => ").join("") +
      arm(c.k, fs) +
      "; " +
      acc +
      "}"
    );
  }, "\\{}");
  return "{" + chain + " : " + sh(g, T) + " -> Type}(_)";
};
const asCtr = (t: Term): Term => (t.$ === "Lit" ? litStep(t) : t);
const derive = (g: Goal, h: Fact, out: Fact[]) => {
  const E = h.N;
  if (E?.$ !== "Eql" || H(E.a) === H(E.b) || !BK.raw["Equal.sym"]) return;
  const [a, b, T] = [E.a, E.b, E.T];
  const sym = symText(g, E, h.pf);
  out.push({ pf: sym, T: B.Eql(b, a, T), N: B.Eql(b, a, T), q: h.q, i: -1 });
  const ca = asCtr(a),
    cb = asCtr(b);
  if (ca?.$ !== "Ctr" || cb?.$ !== "Ctr") return;
  if (ca.k !== cb.k) {
    const P = elim(g, T, (k) => (k === cb.k ? "Empty" : "Unit"));
    if (P)
      out.push({
        pf: "{(%" + h.pf + " : " + P + "; Unit{}) : Empty}",
        T: E,
        N: E,
        q: h.q,
        i: -1,
        empty: true,
      });
    return;
  }
  ca.x.forEach((x: Term, j: number) => {
    const y = cb.x[j];
    if (out.length > 48 || H(x) === H(y)) return;
    const F = attempt(FUEL_NF, () =>
      lower(
        B.term_infer(
          g.book,
          g.lhs,
          B.term_higher(x, g.env),
          B.None(),
          g.ctx,
          g.d,
        ).ty,
        LD(g),
      ),
    );
    if (!F) return;
    const P = elim(g, T, (k, fs) =>
      k === ca.k
        ? "{" + fs[j] + " == " + sh(g, y) + " : " + sh(g, F) + "}"
        : "Unit",
    );
    if (P)
      out.push({
        pf:
          "{(%" +
          sym +
          " : " +
          P +
          "; {==}) : {" +
          sh(g, x) +
          " == " +
          sh(g, y) +
          " : " +
          sh(g, F) +
          "}}",
        T: B.Eql(x, y, F),
        N: B.Eql(x, y, F),
        q: h.q,
        i: -1,
      });
  });
};
const projectPair = (g: Goal, f: Fact, out: Fact[]) => {
  if (
    out.length > 48 ||
    !isSigma(f.N) ||
    f.N.x.length < 4 ||
    !BK.raw["Pair.fst"] ||
    !BK.raw["Pair.snd"] ||
    (f.i >= 0 && f.q.$ !== "Many")
  )
    return;
  const A = f.N.x[2],
    Bf = f.N.x[3];
  if (Bf?.$ !== "Lam" || varsOf(Bf.f, new Set()).has(Bf.i)) return;
  const Bbody = Bf.f;
  const As = sh(g, A),
    Bs = sh(g, Bbody);
  for (const [fn, T] of [
    ["Pair.fst", A],
    ["Pair.snd", Bbody],
  ] as [string, Term][]) {
    const hT = B.term_higher(T, g.env);
    if (!isProp(hT) || out.some((x) => H(x.T) === H(T))) continue;
    const fact: Fact = {
      pf: fn + "(" + As + ", " + Bs + ", " + f.pf + ")",
      T,
      N: nf(hT, LD(g)) ?? T,
      q: f.q,
      i: -1,
    };
    out.push(fact);
    try {
      derive(g, fact, out);
    } catch (e) {
      if (e === TIMEOUT) throw e;
    }
  }
};
const factsKey = (g: Goal): number =>
  mixH(
    g.ckey,
    g.d,
    strH(g.own.k),
    canRecurse(g) ? 1 : 0,
    g.unpacked ? [...g.unpacked].reduce((a, x) => mixH(a, x), 1) : 0,
  );
const factsOf = (g: Goal): Fact[] => {
  const k = factsKey(g);
  let fs = S.facts.get(k);
  if (fs) return fs;
  fs = [];
  for (let i = g.d - 1; i >= 0; i--) {
    const a = ann(g, i);
    if (!a || g.names[i] === "_" || g.names.indexOf(g.names[i], i + 1) >= 0)
      continue; // shadowed: not nameable
    if (g.unpacked?.has(i) && a.q.$ === "Lone") continue;
    const T = attempt(FUEL_NF, () => lower(a.T, LD(g)));
    if (!T) continue;
    const f: Fact = { pf: g.names[i], T, N: nf(a.T, LD(g)) ?? T, q: a.q, i };
    fs.push(f);
    try {
      derive(g, f, fs);
      projectPair(g, f, fs);
    } catch (e) {
      if (e === TIMEOUT) throw e;
    }
  }
  // a template's constants that are facts (not functions): reusable, they spend no usage
  for (const c of g.own.consts ?? []) {
    const A = g.book.tlds[c.key]?.T;
    if (!A || asAll(A) || !isProp(A)) continue;
    const T = attempt(FUEL_NF, () => lower(A, LD(g)));
    if (T) fs.push({ pf: c.name, T, N: nf(A, LD(g)) ?? T, q: B.Many(), i: -1 });
  }
  S.facts.set(k, fs);
  for (const f of fs.filter((x) => x.i >= 0)) {
    try {
      forward(g, f, fs);
    } catch (e) {
      if (e === TIMEOUT) throw e;
    }
  }
  try {
    forwardLocal(g, fs);
  } catch (e) {
    if (e === TIMEOUT) throw e;
  }
  return fs;
};
const forward = (g: Goal, f: Fact, out: Fact[]) => {
  let made = out.filter((x) => x.fwd).length;
  const seen = new Set<string>();
  for (const t of f.N && H(f.N) !== H(f.T) ? [f.T, f.N] : [f.T]) {
    for (const { L, j } of bucket(BK.fwd, headKey(t)).slice(0, 24)) {
      if (made >= 16 || !usableLemma(g, L) || seen.has(L.k + "#" + j)) continue;
      seen.add(L.k + "#" + j);
      const c = lemmaCallee(g, L);
      const o = openMeta(c.T, c.n);
      const P = o && attempt(FUEL_NF, () => lower(o.doms[j].A, LD(g)));
      const sol: (Term | null)[] = new Array(c.n).fill(null);
      if (!P || !match(P, t, sol, g.d)) continue;
      const r = complete(g, c, sol, false);
      const o2 = r && r.holes === 0 ? openMeta(c.T, c.n, solH(g, r.sol)) : null;
      const E = o2 && attempt(FUEL_NF, () => lower(o2.concl, LD(g)));
      if (
        !E ||
        hasMeta(E) ||
        !isProp(o2!.concl) ||
        out.some((x) => H(x.T) === H(E))
      )
        continue;
      const fact: Fact = {
        pf: callText(c, r!.args),
        T: E,
        N: nf(o2!.concl, LD(g)) ?? E,
        q: f.q,
        i: -1,
        fwd: true,
      };
      out.push(fact);
      made++;
      try {
        derive(g, fact, out);
        projectPair(g, fact, out);
      } catch (e) {
        if (e === TIMEOUT) throw e;
      }
    }
  }
};
// seed an IH call from g.lhs's own pattern columns: replace a matched constructor column with its
// descending variable field (e.g. Succ{np} -> np, Con{h, t} -> t) and keep unchanged Var columns
const ihRecSeeds = (g: Goal, c: Callee): (Term | null)[][] => {
  if (g.own.x > 0 || g.lhs?.u) return [];
  const cols = B.term_unapply(B.term_strip(g.lhs.t))[1];
  const base: (Term | null)[] = new Array(c.n).fill(null);
  const recCols: { j: number; fs: Term[] }[] = [];
  for (let j = 0; j < cols.length && j < c.np; j++) {
    const col = B.term_strip(cols[j]);
    if (col.$ === "Var" && col.i < g.d) {
      base[j] = B.Var(g.names[col.i], col.i);
      continue;
    }
    if (col.$ !== "Ctr") continue;
    const fs: Term[] = [];
    for (const fx of col.x) {
      const f = B.term_strip(fx);
      if (
        f.$ === "Var" &&
        f.i < g.d &&
        attempt(FUEL_NF, () =>
          B.term_descend(g.lhs.qs?.[j] ?? B.Lone(), f, col),
        ) === "LT"
      )
        fs.push(B.Var(g.names[f.i], f.i));
    }
    if (fs.length) recCols.push({ j, fs });
  }
  const seeds: (Term | null)[][] = [];
  for (const rc of recCols.slice(0, 1)) {
    for (const f of rc.fs.slice(0, 2)) {
      const s = base.slice();
      s[rc.j] = f;
      seeds.push(s);
    }
  }
  return seeds;
};
const tryFwdRule = (
  g: Goal,
  c: Callee,
  s0: (Term | null)[],
  nfFirst: boolean,
  out: Fact[],
): boolean => {
  const r0 = complete(g, c, s0, false, nfFirst);
  const r = r0 && descends(g, c, r0.sol, r0.args) ? r0 : null;
  if (!r || r.holes) return false;
  const o2 = openMeta(c.T, c.n, solH(g, r.sol));
  const E = o2 && attempt(FUEL_NF, () => lower(o2.concl, LD(g)));
  if (!E || hasMeta(E) || out.some((x) => H(x.T) === H(E))) return false;
  const pf = callText(c, r.args);
  // checked at the goal's own quantity: an erased check would skip the descent rule
  if (!tryText({ ...g, ty: o2!.concl }, pf)) return false;
  const fact: Fact = {
    pf,
    T: E,
    N: nf(o2!.concl, LD(g)) ?? E,
    q: g.qt,
    i: -1,
    fwd: true,
  };
  out.push(fact);
  try {
    derive(g, fact, out);
    projectPair(g, fact, out);
  } catch (e) {
    if (e === TIMEOUT) throw e;
  }
  return true;
};
const ihReturnsAdt = (c: Callee): boolean => {
  const p = patternOf(c, 0);
  const w = p && wnf(p.concl);
  return w?.$ === "ADT";
};
// the local rules forward: the induction hypothesis (under a split) and each function hypothesis, every
// parameter fixed by premises that facts fit, in either reading; the checker keeps what holds (a call
// that does not descend, read as stated, can descend read in normal form)
const forwardLocal = (g: Goal, out: Fact[]) => {
  let made = 0;
  if (canRecurse(g)) {
    const ih = ihCallee(g);
    if (ihReturnsAdt(ih)) {
      for (const s0 of ihRecSeeds(g, ih)) {
        if (made >= 8) return;
        if (tryFwdRule(g, ih, s0, false, out)) made++;
      }
    }
  }
  const rules = [
    ...(canRecurse(g) ? [ihCallee(g)] : []),
    ...hypCallees(g),
  ].filter(guarded);
  for (const c of rules) {
    for (const nfFirst of [false, true]) {
      if (made >= 8) return;
      if (tryFwdRule(g, c, new Array(c.n).fill(null), nfFirst, out)) made++;
    }
  }
};
const usable = (f: Fact, qt: Term) => qt.$ === "None" || f.q.$ !== "None";

// ---- proofs ----
const HOLE = "\u0000";
type Arm = ArmInfo & { k: Pf };
type Pf =
  | { t: "tm"; s: string; subs: Pf[] } // text; its i-th HOLE is subs[i]
  | { t: "rw"; e: Pf; P: string; k: Pf } // %e : P; k
  | { t: "lam"; x: string; k: Pf } // x => k at a function goal
  | { t: "intro"; xs: Bound[]; k: Pf } // the pending binders bound, then k
  | { t: "mt"; pre: Bound[]; x: string; arms: Arm[] } // match on a pending binder
  | {
      t: "def";
      name: string;
      head: string;
      body: Pf;
      call: string;
      subs?: Pf[];
    } // a helper def, used by its call
  | { t: "body"; text: string; ats: number[]; subs: Pf[] } // a body with holes at offsets (a sketch, a def's own holes)
  | { t: "hole"; n: GNode };
const tm = (s: string, subs: Pf[] = []): Pf => ({ t: "tm", s, subs });
const lams = (xs: Bound[]) =>
  xs.map((b) => (b.plus ? "+" : "") + b.x + " => ").join("");
// the λ-form: an expression that checks at the goal it proves (pending binders as lambdas)
const inline = (p: Pf): string => {
  switch (p.t) {
    case "tm": {
      let i = 0;
      return p.s.replace(/\u0000/g, () => inline(p.subs[i++]));
    }
    case "rw":
      return "(%" + inline(p.e) + " : " + p.P + "; " + inline(p.k) + ")";
    case "lam":
      return p.x + " => " + inline(p.k);
    case "intro":
      return lams(p.xs) + inline(p.k);
    case "mt":
      return (
        lams(p.pre) +
        "\\{" +
        p.arms.map((a) => a.label + ": " + inline(a.k)).join("; ") +
        "}"
      );
    case "def": {
      if (!p.subs?.length) return p.call;
      let i = 0;
      return p.call.replace(/\u0000/g, () => inline(p.subs![i++]));
    }
    case "hole":
      return "?TODO";
    case "body":
      throw new Error("a body is not an expression");
  }
};
const flat = (p: Pf): string =>
  p.t === "rw" ? "%" + inline(p.e) + " : " + p.P + "; " + flat(p.k) : inline(p);
// the statement form: what a def body says (match statements on pending binders, rewrites on lines). A
// reusable binder's rebinding (+x = x) is a local statement, and Bend matches no binder after one: the
// rebindings wait for the first line that is not a match
const render = (p: Pf, ind: string, out: string[], plus: string[] = []) => {
  const flush = () => {
    for (const x of plus) out.push(ind + "+" + x + " = " + x);
    plus = [];
  };
  if (p.t === "intro") {
    render(p.k, ind, out, [
      ...plus,
      ...p.xs.filter((b) => b.plus).map((b) => b.x),
    ]);
    return;
  }
  if (p.t === "mt") {
    const keep = [
      ...plus,
      ...p.pre.filter((b) => b.plus).map((b) => b.x),
    ].filter((x) => x !== p.x);
    out.push(ind + "match " + p.x + ":");
    for (const a of p.arms) {
      const pat = a.nat
        ? a.ctr === "Zero"
          ? "0n"
          : "1n+" + a.fields[0]
        : a.label + "{" + a.fields.join(", ") + "}";
      out.push(ind + "  case " + pat + ":");
      render(a.k, ind + "    ", out, keep);
    }
    return;
  }
  flush();
  if (p.t === "rw") {
    out.push(ind + "%" + inline(p.e) + " :", ind + "  " + p.P);
    render(p.k, ind, out);
  } else if (p.t === "body") out.push(fillBody(p));
  else out.push(ind + inline(p));
};
// a body's holes filled from the last back (offsets stay valid); a hole alone on its line takes the
// statement form at its indentation, any other hole the λ-form in parentheses
const fillBody = (p: Extract<Pf, { t: "body" }>): string => {
  let body = p.text;
  const order = p.ats.map((at, i) => ({ at, i })).sort((a, b) => b.at - a.at);
  for (const { at, i } of order) {
    const sub = p.subs[i];
    if (sub.t === "hole") continue;
    const lineStart = body.lastIndexOf("\n", at - 1) + 1;
    const lineEnd =
      body.indexOf("\n", at) < 0 ? body.length : body.indexOf("\n", at);
    const before = body.slice(lineStart, at),
      after = body.slice(at + 5, lineEnd);
    if (/^\s*$/.test(before) && /^\s*(#.*)?$/.test(after)) {
      const out: string[] = [];
      render(sub, before, out);
      body = body.slice(0, lineStart) + out.join("\n") + body.slice(at + 5);
    } else
      body = body.slice(0, at) + "(" + inline(sub) + ")" + body.slice(at + 5);
  }
  return body;
};
const kidsOf = (p: Pf): Pf[] =>
  p.t === "tm" || p.t === "body"
    ? p.subs
    : p.t === "rw"
      ? [p.e, p.k]
      : p.t === "lam" || p.t === "intro"
        ? [p.k]
        : p.t === "mt"
          ? p.arms.map((a) => a.k)
          : p.t === "def"
            ? [p.body, ...(p.subs ?? [])]
            : [];
const helpersOf = (
  p: Pf,
  out: Extract<Pf, { t: "def" }>[] = [],
): Extract<Pf, { t: "def" }>[] => {
  for (const k of kidsOf(p)) helpersOf(k, out);
  if (p.t === "def" && !out.includes(p)) out.push(p);
  return out;
};
const holesOf = (p: Pf, out: GNode[] = []): GNode[] => {
  if (p.t === "hole") out.push(p.n);
  for (const k of kidsOf(p)) holesOf(k, out);
  return out;
};
const bodyText = (p: Pf): string => {
  if (p.t === "body") return fillBody(p);
  const out: string[] = [];
  render(p, "  ", out);
  return out.join("\n");
};

// ---- the search: proof numbers over an AND/OR tree ----
// A goal (OR) is proven by any one alternative; an alternative (AND: one tactic step) by all its
// subgoals. pn estimates the work left to prove, dn to refute. Each step walks to the most-proving goal
// and expands it. An alternative's text is checked (and its subgoals made, by the checker) only when the
// search first reaches it; when its subgoals are proven it is checked whole once more at its goal.
const INF = 1e9,
  MAX_NODES = 60000,
  MAX_LV = 6,
  MAX_RW = 4,
  MAX_LEVEL = 2,
  MAX_HELPERS = 64,
  WITNESS_NATS = 16; // nesting is capped per path (MAX_LEVEL); the count only bounds the book
type GNode = {
  g: Goal;
  key: number;
  up: Alt | null;
  alts: Alt[] | null;
  pn: number;
  dn: number;
  pf: Pf | null;
  lv: number;
  rws: number;
  raw?: Term;
  N?: Term;
  A?: Term;
  why?: string;
  heavy?: boolean;
  cost?: number;
};
type Alt = {
  up: GNode;
  tag: string;
  note: string;
  w: number;
  kids: GNode[];
  pn: number;
  dn: number;
  pf: Pf | null;
  dead: boolean;
  probe: string | null;
  build: (ps: Pf[]) => Pf;
  open?: () => GNode[] | null;
  holes: number;
  why?: string;
  whole?: (pf: Pf) => boolean;
  fuel?: number;
  lazy?: () => string | null;
  quick?: boolean;
};
type Search = {
  root: GNode;
  proved: Map<number, Pf>;
  facts: Map<number, Fact[]>;
  nodes: number;
  helpers: number;
  strengthens: number;
  strengthenNext: number;
  strengthened: Set<string>;
  tags: Map<string, number>;
  internal: number;
  cache: Map<number, string>;
  learned: (key: number, text: string) => void;
  starved: Set<Alt>;
  runMs: number;
  refuelMs: number;
};
let S: Search;
const newSearch = (
  root: GNode,
  cache = new Map<number, string>(),
  learned: (key: number, text: string) => void = () => {},
): Search =>
  (S = {
    root,
    proved: new Map(),
    facts: new Map(),
    nodes: 0,
    helpers: 0,
    strengthens: 0,
    strengthenNext: 20,
    strengthened: new Set(),
    tags: new Map(),
    internal: 0,
    cache,
    learned,
    starved: new Set(),
    runMs: 0,
    refuelMs: 0,
  });
const tag = (t: string) => S.tags.set(t, (S.tags.get(t) ?? 0) + 1);
const mkNode = (
  g: Goal,
  up: Alt | null,
  lv: number,
  rws: number,
): GNode | null => {
  const N = g.pend === 0 ? nf(g.ty, LD(g)) : undefined;
  const key = goalKey(g, N);
  for (let a = up; a; a = a.up.up) if (a.up.key === key) return null; // restates an ancestor: a cycle
  // a node keeps its key, not its normal forms (a goal over a machine state is thousands of nodes):
  // they are recomputed (the cache usually has them) while the node is expanded, then let go
  return { g, key, up, alts: null, pn: 1, dn: 1, pf: null, lv, rws };
};
const mkAlt = (
  up: GNode,
  tagName: string,
  text: string | null,
  w: number,
  build: (ps: Pf[]) => Pf,
  note?: string,
): Alt => {
  const holes = text ? text.split(HOLE).length - 1 : 0;
  return {
    up,
    tag: tagName,
    note: note ?? text?.replace(/\u0000/g, "?") ?? tagName,
    w,
    kids: [],
    pn: w + 1 + holes * 0.5,
    dn: 1,
    pf: null,
    dead: false,
    probe: text === null ? null : text.replace(/\u0000/g, "?TODO"),
    build,
    holes,
  };
};
const calcAlt = (a: Alt) => {
  if (a.pf) {
    a.pn = 0;
    a.dn = INF;
    return;
  }
  if (a.dead) {
    a.pn = INF;
    a.dn = 0;
    return;
  }
  if (unreached(a)) {
    a.pn = a.w + 1 + a.holes * 0.5;
    a.dn = 1;
    return;
  }
  let sum = 0,
    max = 0,
    dn = INF;
  for (const k of a.kids) {
    sum += k.pn;
    max = Math.max(max, k.pn);
    if (!k.pf) dn = Math.min(dn, k.dn);
  }
  // the hardest subgoal plus a fifth of the others: a split's arms are alike, not separate proofs
  a.pn = Math.min(a.w + max + 0.2 * (sum - max), INF);
  a.dn = dn;
};
const calcNode = (n: GNode) => {
  if (n.pf) {
    n.pn = 0;
    n.dn = INF;
    return;
  }
  if (!n.alts) {
    n.pn = 1;
    n.dn = 1;
    return;
  }
  let pn = INF,
    dn = 0;
  for (const a of n.alts)
    if (!a.dead) {
      pn = Math.min(pn, a.pn);
      dn = Math.min(INF, dn + a.dn);
    }
  n.pn = pn;
  n.dn = pn >= INF ? 0 : dn;
};
const setProof = (n: GNode, pf: Pf) => {
  n.pf = pf;
  if (n.g.pend === 0 && pf.t !== "def" && helpersOf(pf).length === 0) {
    S.proved.set(n.key, pf);
    if (n.g.own.level === 0) {
      try {
        S.learned(n.key, flat(pf));
      } catch {
        /* a body is no lemma */
      }
    }
  }
};
// a step that earned more fuel than a slice (FUEL_PARTIAL) runs past the slice, up to the slice's hold
// (the most a slice may keep the worker while other jobs wait), never past the job's budget. A step that
// the hold stops before the budget does would be stopped so in every slice: it dies (HELD), and the
// budget goes to the other steps
const HELD = Symbol("held");
const held = <T>(a: Alt, fuel: number, f: () => T): T | typeof HELD => {
  if (fuel <= FUEL_PARTIAL) return f();
  const slice = deadline;
  if (!holdUntil) holdUntil = Math.min(performance.now() + holdMs, jobDeadline);
  deadline = Math.max(deadline, holdUntil);
  try {
    return f();
  } catch (e) {
    if (
      e !== TIMEOUT ||
      overMem ||
      holdUntil <= slice ||
      holdUntil >= jobDeadline ||
      performance.now() < holdUntil
    )
      throw e;
    a.dead = true;
    a.why =
      "it needs more than the " + secs(holdMs) + " a slice may hold the worker";
    return HELD;
  } finally {
    deadline = slice;
  }
};
// every kid proven: the step whole, checked once more at its goal (subproofs may share a binder)
// the whole check needs what its parts needed: a proven goal keeps the fuel its proof took, and no
// check gets more than the final check of the whole body
const close = (a: Alt) => {
  const pf = a.build(a.kids.map((k) => k.pf!));
  const need = (a.fuel ?? 0) + a.kids.reduce((t, k) => t + (k.cost ?? 0), 0);
  const fuel = Math.min(FUEL_FINAL, Math.max(FUEL_CHECK * 4, need * 1.5));
  let ok = true;
  if (a.whole) ok = a.whole(pf);
  // binding and case steps add nothing a re-check could refute (each part was checked at its own goal,
  // binder quantities included); the final def check sees the whole body anyway
  else if (
    a.kids.length &&
    pf.t !== "def" &&
    a.tag !== "intro" &&
    a.tag !== "split"
  ) {
    const r = held(a, fuel, () => tryCapture(a.up.g, flat(pf), fuel));
    if (r === HELD) return;
    ok = r !== undefined;
  }
  if (!ok) {
    a.dead = true;
    a.why = lastErr ? firstLine(lastErr) : "the step does not check whole";
    return;
  }
  a.pf = pf;
  tag(a.tag);
  if (!a.up.pf) {
    a.up.cost = need;
    setProof(a.up, pf);
  }
};
const unreached = (a: Alt) =>
  a.probe !== null || a.open !== undefined || a.lazy !== undefined;
const update = (n0: GNode) => {
  for (let n: GNode | null = n0; n;) {
    calcNode(n);
    const a: Alt | null = n.up;
    if (!a) return;
    if (!a.pf && !a.dead) {
      if (n.pn >= INF) a.dead = true;
      else if (!unreached(a) && a.kids.every((k) => k.pf)) close(a);
    }
    calcAlt(a);
    n = a.up;
  }
};
const kidsFrom = (
  a: Alt,
  holes: Raw[],
  unpacked?: ReadonlySet<number>,
): GNode[] | null => {
  const g = a.up.g,
    out: GNode[] = [];
  const rw = a.tag.startsWith("rw") ? 1 : 0;
  const free = a.tag === "intro" || a.tag === "and" || a.tag === "destruct";
  for (const [i, h] of holes.entries()) {
    const cg = goalOf(h, g.own, [], g.split, g.path + "#" + a.tag + i);
    if (unpacked ?? g.unpacked) cg.unpacked = unpacked ?? g.unpacked;
    const k = mkNode(cg, a, a.up.lv + (free ? 0 : 1), a.up.rws + rw);
    if (!k) return null;
    out.push(k);
  }
  return out;
};
// BEND_SYNTH_STATS=1: per kind of step, how many reaches pass and fail, and their time (on stderr)
const STATS = !!process.env.BEND_SYNTH_STATS;
const stats = new Map<string, { ok: number; dead: number; ms: number }>();
const reach = (a: Alt) => {
  if (!STATS) return reach0(a);
  const t = performance.now();
  try {
    reach0(a);
  } finally {
    const k = a.tag.replace(/\d+$/, ""),
      r = stats.get(k) ?? { ok: 0, dead: 0, ms: 0 };
    if (a.dead) r.dead++;
    else r.ok++;
    r.ms += performance.now() - t;
    stats.set(k, r);
  }
};
const reach0 = (a: Alt) => {
  // a lazy step prints its text only now, when the search first reaches it
  if (a.lazy) {
    let t: string | null = null;
    try {
      t = a.lazy();
    } catch (e) {
      if (e === TIMEOUT) throw e;
    }
    a.lazy = undefined;
    if (t === null) {
      a.dead = true;
      a.why = "the step does not print";
      return;
    }
    a.probe = t.replace(/\u0000/g, "?TODO");
    a.holes = t.split(HOLE).length - 1;
  }
  if (a.open) {
    const ks = a.open();
    a.open = undefined;
    if (!ks) a.dead = true;
    else a.kids = ks;
  } else if (a.probe !== null) {
    // out of fuel is no refutation: the step stays, costlier, and is tried again with four times the
    // fuel, up to what the final check of the whole body gets (a step past that cannot pass it)
    const fuel = a.fuel ?? FUEL_CHECK,
      probe = a.probe;
    const r = held(a, fuel, () => tryCapture(a.up.g, probe, fuel));
    if (r === HELD) {
      a.probe = null;
      return;
    }
    if (process.env.BEND_SYNTH_TRACE && a.fuel)
      console.error(
        "[refuel] " +
          a.tag +
          " " +
          clip(a.note, 60) +
          " fuel " +
          fuel +
          " -> " +
          (r
            ? "checks"
            : lastErr === OOF
              ? "out of fuel"
              : lastErr === TIMEOUT
                ? "time"
                : firstLine(lastErr)) +
          " at " +
          Math.round(performance.now()) +
          " ms",
      );
    if (!r && lastErr === OOF && fuel < FUEL_FINAL) {
      a.fuel = Math.min(fuel * 4, FUEL_FINAL);
      a.w += 1;
      a.why = "out of fuel at " + fuel;
      tag("refuel");
      S.starved.add(a);
      return;
    }
    a.probe = null;
    if (!r) {
      a.dead = true;
      a.why =
        lastErr === OOF
          ? "out of fuel at the cap (" +
            FUEL_FINAL +
            ", what the final check of the whole body gets)"
          : lastErr
            ? firstLine(lastErr)
            : "does not check";
      return;
    }
    const ks = kidsFrom(a, r.holes);
    if (!ks) {
      a.dead = true;
      a.why = "a subgoal restates an ancestor";
      return;
    }
    a.kids = ks;
  }
  if (!a.dead && a.kids.length === 0) close(a);
};
const bestAlt = (n: GNode): Alt | null => {
  let b: Alt | null = null;
  for (const a of n.alts ?? [])
    if (!a.dead && !a.pf && (!b || a.pn < b.pn || (a.pn === b.pn && a.w < b.w)))
      b = a;
  return b;
};
const bestKid = (a: Alt): GNode | null => {
  let b: GNode | null = null;
  for (const k of a.kids)
    if (!k.pf && (!b || k.dn < b.dn || (k.dn === b.dn && k.pn < b.pn))) b = k;
  return b;
};
const step = () => {
  let n = S.root;
  for (;;) {
    if (!n.alts) {
      try {
        expand(n);
      } catch (e) {
        if (e === TIMEOUT) throw e;
        S.internal++;
        n.alts = [];
        n.why = String((e as Error)?.message ?? e).slice(0, 200);
      }
      update(n);
      return;
    }
    const a = bestAlt(n);
    if (!a) {
      update(n);
      return;
    }
    if (unreached(a)) {
      try {
        reach(a);
      } catch (e) {
        if (e === TIMEOUT) throw e;
        S.internal++;
        a.dead = true;
        a.why = String((e as Error)?.message ?? e).slice(0, 200);
      }
      calcAlt(a);
      update(n);
      return;
    }
    const k = bestKid(a);
    if (!k) {
      update(n);
      return;
    }
    n = k;
  }
};
// ---- 1-step counterexample strengthening (CEGIS-lite): when an inductive split closes a base arm
// and stalls on a single small unmet premise P, try strengthening once (depth 1, gated by refuted) ----
const MAX_STRENGTHENS = 2,
  STRENGTHEN_NODES = 100;
type UnmetPrem = { splitX: string; hole: Goal; P: Term };
const armLeafOf = (k: GNode): GNode =>
  k.g.pend > 0
    ? (k.alts?.find((a) => a.tag === "intro" && a.kids.length === 1)?.kids[0] ??
      k)
    : k;
const findSinglePremise = (root: GNode): UnmetPrem | null => {
  for (const a of root.alts ?? []) {
    if (a.tag !== "split" || a.kids.length < 2 || !a.kids.some((k) => k.pf))
      continue;
    const splitX = a.note.replace(/^match\s+/, "");
    for (const arm of a.kids) {
      if (arm.pf) continue;
      const leaf = armLeafOf(arm);
      let probed = 0;
      for (const st of leaf.alts ?? []) {
        if (!/^(apply:(ih|lemma)|rw:(ih|lemma))$/.test(st.tag) || st.dead)
          continue;
        if (
          !st.kids.length &&
          st.holes >= 1 &&
          st.holes <= 2 &&
          st.probe !== null &&
          st.tag.startsWith("apply:") &&
          probed++ < 2
        ) {
          try {
            reach(st);
            for (const k of st.kids)
              if (!k.alts) {
                expand(k);
                calcNode(k);
              }
            calcAlt(st);
          } catch (e) {
            if (e === TIMEOUT) throw e;
            continue;
          }
        }
        const open = st.kids.filter((k) => !k.pf);
        if (open.length !== 1) continue;
        const hole = open[0].g;
        const P = attempt(FUEL_NF, () => lower(hole.ty, LD(hole)));
        if (
          !P ||
          size(P, STRENGTHEN_NODES) > STRENGTHEN_NODES ||
          !isProp(hole.ty)
        )
          continue;
        if (factsOf(hole).some((f) => H(f.T) === H(P) || H(f.N) === H(P)))
          continue;
        return { splitX, hole, P };
      }
    }
  }
  return null;
};
const remapVars = (t: Term, map: Map<number, Term>): Term => {
  switch (t.$) {
    case "Var":
      return map.get(t.i) ?? t;
    case "App":
      return B.App(remapVars(t.f, map), remapVars(t.x, map));
    case "Ctr":
      return B.Ctr(
        t.k,
        t.x.map((x: Term) => remapVars(x, map)),
      );
    case "ADT":
      return B.ADT(
        t.k,
        t.x.map((x: Term) => remapVars(x, map)),
        undefined,
        t.r,
      );
    case "Eql":
      return B.Eql(
        remapVars(t.a, map),
        remapVars(t.b, map),
        remapVars(t.T, map),
      );
    case "All":
      return B.All(t.q, t.k, t.i, remapVars(t.A, map), remapVars(t.B, map));
    case "Lam":
      return B.Lam(t.k, t.i, remapVars(t.f, map), undefined, t.q);
    default:
      return t;
  }
};
const abstractPremise = (
  rootLeaf: Goal,
  u: UnmetPrem,
): { text: string; rootClosed: boolean } | null => {
  const xi = rootLeaf.names.indexOf(u.splitX);
  if (xi < 0) return null;
  const xT = attempt(FUEL_NF, () => lower(ann(rootLeaf, xi).T, LD(rootLeaf)));
  const xH = xT ? H(xT) : 0;
  const map = new Map<number, Term>();
  let recCount = 0;
  for (const vi of varsOf(u.P, new Set())) {
    const nm = u.hole.names[vi];
    const ri = nm ? rootLeaf.names.indexOf(nm) : -1;
    if (ri >= 0) {
      map.set(vi, B.Var(nm, ri));
      continue;
    }
    const fT =
      ann(u.hole, vi) &&
      attempt(FUEL_NF, () => lower(ann(u.hole, vi).T, LD(u.hole)));
    if (xH && fT && H(fT) === xH && recCount++ === 0) {
      map.set(vi, B.Var(u.splitX, xi));
      continue;
    }
    return null;
  }
  const remapped = remapVars(u.P, map);
  return { text: sh(rootLeaf, remapped), rootClosed: recCount === 0 };
};
const rootParamLines = (g: Goal): string[] | null => {
  const out: string[] = [];
  for (let i = 0; i < g.d; i++) {
    const T = attempt(FUEL_NF, () => lower(ann(g, i).T, LD(g)));
    if (!T) return null;
    out.push(quantText(g, i) + g.names[i] + ": " + sh(g, T));
  }
  return out;
};
const installStrengthenInv = (
  root: GNode,
  all: { g: Goal; xs: Bound[] },
  splitX: string,
  tpl: { params: string[]; args: string[] },
  params: string[],
  gStr: string,
  invStr: string,
): boolean => {
  if (!BK.raw["Pair"] || !BK.raw["Pair.fst"]) return false;
  const name = helperName(all.g.own);
  const head =
    "def " +
    name +
    "(\n  " +
    [...tpl.params, ...params].join(",\n  ") +
    ") ->\n  Pair(" +
    gStr +
    ", " +
    invStr +
    "):";
  const hk = addTemp(head, all.g.own);
  if (!hk) return false;
  const call =
    "Pair.fst(" +
    gStr +
    ", " +
    invStr +
    ", " +
    name +
    "(" +
    [...tpl.args, ...all.g.names].join(", ") +
    "))";
  if (stmtErr(hk) || !tryText(all.g, call) || refuted(hk) !== null) {
    dropTemp(hk);
    return false;
  }
  S.helpers++;
  S.strengthens++;
  const a = mkAlt(
    root,
    "strengthen:inv",
    null,
    0.3,
    (ps) => ({
      t: "intro",
      xs: all.xs,
      k: { t: "def", name, head, body: ps[0], call },
    }),
    "strengthen with " + clip(invStr, 80),
  );
  const rg = rootGoal(owner(hk, all.g.own.level + 1, all.g.own.root));
  if (rg) rg.prefer = splitX;
  const kid = rg && mkNode(rg, a, 0, 0);
  if (!kid) {
    dropTemp(hk);
    return false;
  }
  a.kids = [kid];
  root.alts!.push(a);
  calcAlt(a);
  update(root);
  tag("strengthen:inv");
  return true;
};
const installStrengthenHyp = (
  root: GNode,
  all: { g: Goal; xs: Bound[] },
  splitX: string,
  tpl: { params: string[]; args: string[] },
  params: string[],
  gStr: string,
  premStr: string,
): boolean => {
  const used = new Set([
    ...all.g.names,
    ...(all.g.own.consts ?? []).map((c) => c.name),
  ]);
  const hp = fresh(all.g, "hp", used);
  const name = helperName(all.g.own);
  const head =
    "def " +
    name +
    "(\n  " +
    [...tpl.params, ...params, hp + ": " + premStr].join(",\n  ") +
    ") ->\n  " +
    gStr +
    ":";
  const hk = addTemp(head, all.g.own);
  if (!hk) return false;
  const callH =
    name + "(" + [...tpl.args, ...all.g.names, HOLE].join(", ") + ")";
  const cap = stmtErr(hk)
    ? undefined
    : tryCapture(all.g, callH.replace(/\u0000/g, "?TODO"));
  if (
    !cap ||
    cap.holes.length !== 1 ||
    attempt(FUEL_CHECK, () => decide(cap.holes[0].ty, 0)) === false
  ) {
    dropTemp(hk);
    return false;
  }
  S.helpers++;
  S.strengthens++;
  const a = mkAlt(
    root,
    "strengthen:hyp",
    null,
    1.5,
    (ps) => ({
      t: "intro",
      xs: all.xs,
      k: { t: "def", name, head, body: ps[1], call: callH, subs: [ps[0]] },
    }),
    "assume+prove " + clip(premStr, 80),
  );
  const kPrem = mkNode(
    goalOf(cap.holes[0], all.g.own, [], all.g.split, "strPrem"),
    a,
    1,
    0,
  );
  const rg = rootGoal(owner(hk, all.g.own.level + 1, all.g.own.root));
  if (rg) rg.prefer = splitX;
  const kHelp = rg && mkNode(rg, a, 0, 0);
  if (!kPrem || !kHelp) {
    dropTemp(hk);
    return false;
  }
  a.kids = [kPrem, kHelp];
  root.alts!.push(a);
  calcAlt(a);
  update(root);
  tag("strengthen:hyp");
  return true;
};
const tryStrengthen = (): boolean => {
  const root = S.root;
  if (
    S.strengthens >= MAX_STRENGTHENS ||
    S.helpers >= MAX_HELPERS ||
    root.g.own.level > 0 ||
    root.g.pend === 0 ||
    !root.alts
  )
    return false;
  const u = findSinglePremise(root);
  const all = u ? introAll(root.g) : null;
  if (!u || !all || all.g.d > 10) return false;
  const abs = abstractPremise(all.g, u);
  if (!abs) return false;
  const sk = u.splitX + "|" + abs.text;
  if (S.strengthened.has(sk)) return false;
  S.strengthened.add(sk);
  const tpl = templatePrefix(all.g),
    params = tpl && rootParamLines(all.g);
  const goalRaw = attempt(FUEL_NF, () => lower(all.g.ty, LD(all.g)));
  if (!tpl || !params || !goalRaw) return false;
  const gStr = sh(all.g, goalRaw);
  if (gStr === abs.text) return false;
  return abs.rootClosed
    ? installStrengthenHyp(root, all, u.splitX, tpl, params, gStr, abs.text)
    : installStrengthenInv(root, all, u.splitX, tpl, params, gStr, abs.text);
};
// the search until it proves the root, refutes it, or runs out; yields to the event loop every 100 ms
const run = async (until: number, keep: string, progress: () => void) => {
  deadline = until;
  let yielded = performance.now(),
    reported = yielded;
  try {
    while (!S.root.pf && S.nodes < MAX_NODES && !late()) {
      if (S.root.pn >= INF) {
        if (!tryStrengthen()) break;
      } else if (S.nodes >= S.strengthenNext && S.strengthens === 0) {
        S.strengthenNext = S.strengthenNext === 20 ? 80 : INF;
        tryStrengthen();
      }
      // dovetailing: steps that only need more fuel get half the time, the shallowest and cheapest first, however
      // cheap the exploration looks (it cannot drown them, and they cannot take the search over)
      const t1 = performance.now();
      if (S.starved.size && S.refuelMs < 0.5 * S.runMs) refuelStep();
      else step();
      S.runMs += performance.now() - t1;
      const now = performance.now();
      if (now - reported > 700) {
        reported = now;
        deadline = Infinity;
        try {
          progress();
        } finally {
          deadline = until;
        }
      }
      if (now - yielded > 100) {
        if (memoryGuard(keep)) break;
        deadline = Infinity;
        await Bun.sleep(0);
        deadline = until;
        yielded = performance.now();
      }
    }
  } catch (e) {
    if (e !== TIMEOUT) throw e;
  } finally {
    deadline = Infinity;
    if (STATS)
      console.error(
        "[stats] " +
          [...stats]
            .sort((x, y) => y[1].ms - x[1].ms)
            .map(
              ([k, r]) =>
                k +
                " ok " +
                r.ok +
                " dead " +
                r.dead +
                " " +
                Math.round(r.ms) +
                "ms",
            )
            .join(" | "),
      );
    if (process.env.BEND_SYNTH_TRACE)
      console.error(
        "[trace] " + S.nodes + " goals\n" + treeText(S.root, "", 0),
      );
  }
};
// BEND_SYNTH_TRACE=1 (or a line cap): the explored tree (goals, their steps, why a step died), on stderr
const treeText = (
  n: GNode,
  ind: string,
  depth: number,
  out: string[] = [],
): string => {
  const cap =
    Number(process.env.BEND_SYNTH_TRACE) > 1
      ? Number(process.env.BEND_SYNTH_TRACE)
      : 400;
  if (out.length > cap) return out.join("\n");
  out.push(
    ind +
      (n.pf ? "✓ " : n.pn >= INF ? "✗ " : "? ") +
      (n.g.path || "/") +
      " :: " +
      clip(
        attempt(FUEL_NF, () => sh(n.g, lower(n.g.ty, LD(n.g)))) ?? "?",
        140,
      ) +
      (n.why ? "  !" + n.why : ""),
  );
  if (depth > 12) return out.join("\n");
  for (const a of n.alts ?? []) {
    if (out.length > cap) break;
    out.push(
      ind +
        "  " +
        (a.pf ? "✓" : a.dead ? "✗" : "·") +
        " " +
        a.tag +
        " " +
        clip(a.note, 120) +
        (a.why ? "  !" + clip(a.why, 160) : ""),
    );
    if (!a.dead || a.kids.length)
      for (const k of a.kids) treeText(k, ind + "    ", depth + 1, out);
  }
  return out.join("\n");
};
const moot = (a: Alt): boolean => {
  for (let n: GNode | null = a.up; n; n = n.up?.up ?? null)
    if (n.pf) return true;
  return false;
};
const refuelStep = () => {
  let best: Alt | null = null;
  // a step nearer the root closes more: its fuel weighs four times less per level
  const cost = (a: Alt) => {
    let d = 0;
    for (let n: GNode | null = a.up; n?.up; n = n.up.up) d++;
    return (a.fuel ?? 0) * 4 ** d;
  };
  for (const a of S.starved) {
    if (a.dead || a.pf || !unreached(a) || moot(a)) {
      S.starved.delete(a);
      continue;
    }
    if (!best || cost(a) < cost(best)) best = a;
  }
  if (!best) return step();
  const t = performance.now();
  try {
    reach(best);
  } catch (e) {
    if (e === TIMEOUT) throw e;
    S.internal++;
    best.dead = true;
  } finally {
    S.refuelMs += performance.now() - t;
  }
  if (!unreached(best)) S.starved.delete(best);
  calcAlt(best);
  update(best.up);
};
const expand = (n: GNode) => {
  S.nodes++;
  if (n.g.pend > 0) {
    n.alts = nodeAlts(n);
    return;
  }
  const c = S.proved.get(n.key);
  if (c && tryText(n.g, flat(c))) {
    n.alts = [];
    setProof(n, c);
    tag("cache");
    return;
  }
  // a stored proof that runs out of fuel is a step like any other, deepened in the fuel share, and its goal
  // is heavy (as when {==} runs out): below it a stored proof is a part of the same reduction, so it waits
  // there from the start
  const t = S.cache.get(n.key);
  if (t === undefined) {
    n.alts = leafAlts(n);
    return;
  }
  const waits = heavyAbove(n);
  if (!waits && tryText(n.g, t)) {
    n.alts = [];
    setProof(n, tm(t));
    tag("cache");
    return;
  }
  const deferred = waits || lastErr === OOF;
  if (deferred && !waits) markHeavy(n);
  n.alts = leafAlts(n);
  if (deferred && !n.pf) n.alts.push(starvedStep(n, t));
};
const starvedStep = (n: GNode, t: string): Alt => {
  const a = mkAlt(n, "cache", t, 0, () => tm(t));
  a.fuel = FUEL_CHECK * 4;
  S.starved.add(a);
  return a;
};
const partial = (n: GNode): { pf: Pf; holes: number; closed: number } => {
  if (n.pf) return { pf: n.pf, holes: 0, closed: 1 };
  const as = (n.alts ?? []).filter(
    (a) => !a.dead && !unreached(a) && a.kids.length > 0,
  );
  // the alternative with the most of its work done: fewest open, then most closed
  let best: { pf: Pf; holes: number; closed: number } | null = null;
  for (const a of as.sort((x, y) => x.pn - y.pn).slice(0, 4)) {
    const ps = a.kids.map(partial);
    const r = {
      pf: a.build(ps.map((p) => p.pf)),
      holes: ps.reduce((s, p) => s + p.holes, 0),
      closed: ps.reduce((s, p) => s + p.closed, 0) + 1,
    };
    if (!best || r.closed - r.holes > best.closed - best.holes) best = r;
  }
  return best ?? { pf: { t: "hole", n }, holes: 1, closed: 0 };
};

// ---- alternatives at a goal with pending binders: bind them, or split one ----
const nodeAlts = (n: GNode): Alt[] => {
  const alts: Alt[] = [];
  const all = introAll(n.g);
  if (all) {
    const a = mkAlt(
      n,
      "intro",
      null,
      n.g.prefer ? 1 : 0,
      (ps) => ({ t: "intro", xs: all.xs, k: ps[0] }),
      "bind " + n.g.pnames.join(", "),
    );
    a.open = () => {
      const k = mkNode(all.g, a, n.lv, n.rws);
      return k ? [k] : null;
    };
    alts.push(a);
  }
  const { cands, sigmas } = splitCands(n.g, all?.g ?? null);
  for (const j of cands) {
    const x = n.g.pnames[j];
    let info: Split | null = null;
    const w0 = n.g.prefer === x ? 0 : sigmas.has(j) ? 0.2 : 1;
    const a = mkAlt(
      n,
      "split",
      null,
      w0,
      (ps) => ({
        t: "mt",
        pre: info!.pre,
        x,
        arms: info!.arms.map((r, i) => ({ ...r, k: ps[i] })),
      }),
      "match " + x,
    );
    a.open = () => {
      info = split(n.g, j);
      if (!info) return null;
      if (info.arms.length === 1) a.w = Math.min(a.w, 0.5);
      const ks: GNode[] = [];
      for (const r of info.arms) {
        const k = mkNode(r.g, a, n.lv, n.rws);
        if (!k) return null;
        ks.push(k);
      }
      return ks;
    };
    alts.push(a);
  }
  return alts;
};

// ---- alternatives at a leaf goal ----
const targetsOf = (n: GNode): Term[] => {
  n.raw ??= attempt(FUEL_NF, () => lower(n.g.ty, LD(n.g)));
  n.N ??= nf(n.g.ty, LD(n.g));
  n.A ??= nf(n.g.ty, LD(n.g), true);
  const out: Term[] = [];
  for (const t of [n.raw, n.A, n.N])
    if (t && !out.some((x) => H(x) === H(t))) out.push(t);
  return out;
};
// a goal one check closes: {==}, the unit, a fact, a fact of Empty
let starvedRefl = false;
// a goal below a heavy one specializes it: its reduction is as heavy (Bend shares no reduction between checks)
const heavyAbove = (n: GNode): boolean => {
  for (let x: GNode | null = n.up?.up ?? null; x; x = x.up?.up ?? null)
    if (x.heavy) return true;
  return false;
};
// heavy too: the goals this one only binds (an intro is the same goal with its binders open)
const markHeavy = (n: GNode) => {
  n.heavy = true;
  for (let x: GNode = n; x.up?.tag === "intro"; x = x.up.up)
    x.up.up.heavy = true;
};
// ---- bounded congruence closure and Equal.sym-aware chaining ----
type EqEdge = {
  from: number;
  to: number;
  fromTerm: Term;
  toTerm: Term;
  T: Term;
  pf: string;
  rev?: boolean;
};
type EqGraph = {
  adj: Map<number, EqEdge[]>;
  terms: Map<number, Term>;
  edges: number;
  clashChecked?: boolean;
  clashEmp?: string | null;
};
const EQ_MAX_NODES = 64,
  EQ_MAX_EDGES = 128,
  EQ_MAX_HOPS = 6;
let eqGraphs = new WeakMap<Fact[], EqGraph | null>();
const edgePf = (g: Goal, e: EqEdge): string =>
  e.rev
    ? "Equal.sym(" +
      sh(g, e.T) +
      ", " +
      sh(g, e.toTerm) +
      ", " +
      sh(g, e.fromTerm) +
      ", " +
      e.pf +
      ")"
    : e.pf;
const buildEqGraph = (g: Goal, needEql: boolean): EqGraph | null => {
  const fs = factsOf(g);
  if (g.qt.$ !== "None") {
    const cached = eqGraphs.get(fs);
    if (cached !== undefined)
      return cached && (needEql || cached.edges >= 2) ? cached : null;
  }
  let eqs = 0;
  for (const f of fs)
    if (!f.empty && usable(f, g.qt) && (f.T?.$ === "Eql" || f.N?.$ === "Eql"))
      eqs++;
  if (eqs === 0) {
    if (g.qt.$ !== "None") eqGraphs.set(fs, null);
    return null;
  }
  if (!needEql && eqs < 2) return null;
  const adj = new Map<number, EqEdge[]>(),
    terms = new Map<number, Term>(),
    seen = new Set<number>();
  let edges = 0;
  const push = (a: Term, b: Term, T: Term, pf: string, rev: boolean) => {
    if (edges >= EQ_MAX_EDGES || terms.size >= EQ_MAX_NODES) return;
    const ah = H(a),
      bh = H(b),
      ek = mixH(ah, bh);
    if (ah === bh || seen.has(ek)) return;
    seen.add(ek);
    terms.set(ah, a);
    terms.set(bh, b);
    let xs = adj.get(ah);
    if (!xs) adj.set(ah, (xs = []));
    xs.push({ from: ah, to: bh, fromTerm: a, toTerm: b, T, pf, rev });
    edges++;
  };
  const hasSym = !!BK.raw["Equal.sym"];
  for (const f of fs) {
    if (edges >= EQ_MAX_EDGES || f.empty || !usable(f, g.qt)) continue;
    for (const E of f.N && H(f.N) !== H(f.T) ? [f.T, f.N] : [f.T]) {
      if (E?.$ !== "Eql" || H(E.a) === H(E.b)) continue;
      push(E.a, E.b, E.T, f.pf, false);
      if (hasSym) push(E.b, E.a, E.T, f.pf, true);
    }
  }
  const gr = edges > 0 ? { adj, terms, edges } : null;
  if (g.qt.$ !== "None") eqGraphs.set(fs, gr);
  return gr && (needEql || gr.edges >= 2) ? gr : null;
};
const chainEdges = (
  g: Goal,
  chain: EqEdge[],
): { pf: string; T?: Term } | null => {
  if (chain.length === 1) return { pf: edgePf(g, chain[0]), T: chain[0].T };
  if (!BK.raw["Equal.trans"]) return null;
  let acc = edgePf(g, chain[chain.length - 1]);
  const end = chain[chain.length - 1].toTerm;
  for (let i = chain.length - 2; i >= 0; i--) {
    acc =
      "Equal.trans(" +
      sh(g, chain[i].T) +
      ", " +
      sh(g, chain[i].fromTerm) +
      ", " +
      sh(g, chain[i].toTerm) +
      ", " +
      sh(g, end) +
      ", " +
      edgePf(g, chain[i]) +
      ", " +
      acc +
      ")";
  }
  return { pf: acc, T: chain[0].T };
};
const eqPath = (
  g: Goal,
  gr: EqGraph,
  fromH: number,
  toH: number,
): { pf: string; T?: Term } | null => {
  if (fromH === toH) return { pf: "{==}" };
  if (!gr.adj.has(fromH) || !gr.adj.has(toH)) return null;
  const prev = new Map<number, EqEdge | null>([[fromH, null]]);
  const q: { h: number; d: number }[] = [{ h: fromH, d: 0 }];
  for (let qi = 0; qi < q.length && prev.size <= EQ_MAX_NODES; qi++) {
    const { h, d } = q[qi];
    if (d >= EQ_MAX_HOPS) continue;
    for (const e of gr.adj.get(h) ?? []) {
      if (prev.has(e.to)) continue;
      prev.set(e.to, e);
      if (e.to === toH) {
        const chain: EqEdge[] = [];
        for (let cur = toH; cur !== fromH;) {
          const ed = prev.get(cur)!;
          chain.push(ed);
          cur = ed.from;
        }
        return chainEdges(g, chain.reverse());
      }
      q.push({ h: e.to, d: d + 1 });
    }
  }
  return null;
};
type HeadArgs =
  | { kind: "Ctr"; k: string; xs: Term[] }
  | { kind: "App"; hd: Term; xs: Term[] };
const splitHead = (t: Term): HeadArgs | null => {
  if (t.$ === "Ctr" && t.x.length > 0) return { kind: "Ctr", k: t.k, xs: t.x };
  if (t.$ === "App") {
    const [hd, xs] = B.term_unapply(t);
    return xs.length > 0 ? { kind: "App", hd, xs } : null;
  }
  return null;
};
const sameHead = (a: HeadArgs, b: HeadArgs): boolean =>
  a.kind === b.kind &&
  a.xs.length === b.xs.length &&
  (a.kind === "Ctr"
    ? a.k === (b as { k: string }).k
    : H(a.hd) === H((b as { hd: Term }).hd));
const rebuildHead = (h: HeadArgs, xs: Term[]): Term =>
  h.kind === "Ctr"
    ? B.Ctr(h.k, xs)
    : xs.reduce((f: Term, x: Term) => B.App(f, x), h.hd);
const renderCong = (
  g: Goal,
  a: Term,
  ha: HeadArgs,
  hb: HeadArgs,
  T: Term,
  steps: { idx: number; pf: string }[],
): string => {
  const cur = hb.xs.slice(),
    rws: string[] = [];
  for (const { idx, pf } of steps) {
    const slot = cur.slice();
    slot[idx] = B.Var("_", g.d);
    rws.push(
      "%" +
        pf +
        " : " +
        show(
          B.Eql(a, rebuildHead(ha, slot), T),
          [...g.names, "_"],
          g.own.file,
        ) +
        "; ",
    );
    cur[idx] = ha.xs[idx];
  }
  return "(" + rws.join("") + "{==})";
};
const eqCongArgs = (
  g: Goal,
  gr: EqGraph,
  a: Term,
  ha: HeadArgs,
  hb: HeadArgs,
  T: Term,
  depth: number,
): string | null => {
  const diffs: number[] = [];
  for (let i = 0; i < ha.xs.length; i++)
    if (H(ha.xs[i]) !== H(hb.xs[i])) diffs.push(i);
  if (diffs.length === 0 || diffs.length > 3) return null;
  const steps: { idx: number; pf: string }[] = [];
  for (const idx of diffs) {
    const x = ha.xs[idx],
      y = hb.xs[idx];
    let sub = eqPath(g, gr, H(x), H(y))?.pf ?? null;
    if (!sub && depth > 1) {
      const hx = splitHead(x),
        hy = splitHead(y);
      if (hx && hy && sameHead(hx, hy)) {
        const argT = attempt(FUEL_NF, () =>
          lower(
            B.term_infer(
              g.book,
              g.lhs,
              B.term_higher(x, g.env),
              B.None(),
              g.ctx,
              g.d,
            ).ty,
            LD(g),
          ),
        );
        if (argT) sub = eqCong(g, gr, x, y, argT, depth - 1);
      }
    }
    if (!sub) return null;
    steps.push({ idx, pf: sub });
  }
  return renderCong(g, a, ha, hb, T, steps);
};
const canCong1 = (gr: EqGraph, a: HeadArgs, b: HeadArgs): boolean => {
  let diffs = 0;
  for (let i = 0; i < a.xs.length; i++) {
    const xh = H(a.xs[i]),
      yh = H(b.xs[i]);
    if (xh === yh) continue;
    if (++diffs > 3 || !gr.adj.has(xh) || !gr.adj.has(yh)) return false;
  }
  return diffs > 0;
};
const eqBridge = (
  g: Goal,
  gr: EqGraph,
  a: Term,
  b: Term,
  T: Term,
  ha: HeadArgs | null,
  hb: HeadArgs | null,
): string | null => {
  if (!BK.raw["Equal.trans"]) return null;
  let checked = 0;
  for (const [uh, u] of gr.terms) {
    if (checked >= 16) break;
    const hu = splitHead(u);
    if (!hu) continue;
    if (ha && uh !== H(a) && sameHead(ha, hu) && canCong1(gr, ha, hu)) {
      checked++;
      const tail = eqPath(g, gr, uh, H(b));
      const head = tail ? eqCongArgs(g, gr, a, ha, hu, T, 1) : null;
      if (tail && head)
        return (
          "Equal.trans(" +
          sh(g, T) +
          ", " +
          sh(g, a) +
          ", " +
          sh(g, u) +
          ", " +
          sh(g, b) +
          ", " +
          head +
          ", " +
          tail.pf +
          ")"
        );
    }
    if (hb && uh !== H(b) && sameHead(hu, hb) && canCong1(gr, hu, hb)) {
      checked++;
      const lead = eqPath(g, gr, H(a), uh);
      const tail = lead ? eqCongArgs(g, gr, u, hu, hb, T, 1) : null;
      if (lead && tail)
        return (
          "Equal.trans(" +
          sh(g, T) +
          ", " +
          sh(g, a) +
          ", " +
          sh(g, u) +
          ", " +
          sh(g, b) +
          ", " +
          lead.pf +
          ", " +
          tail +
          ")"
        );
    }
  }
  return null;
};
const eqCong = (
  g: Goal,
  gr: EqGraph,
  a: Term,
  b: Term,
  T: Term,
  depth: number,
): string | null => {
  const direct = eqPath(g, gr, H(a), H(b));
  if (direct) return direct.pf;
  if (depth <= 0) return null;
  const ha = splitHead(a),
    hb = splitHead(b);
  if (ha && hb && sameHead(ha, hb)) {
    const cong = eqCongArgs(g, gr, a, ha, hb, T, depth);
    if (cong) return cong;
  }
  return depth >= 2 ? eqBridge(g, gr, a, b, T, ha, hb) : null;
};
const hasDistinctCtrs = (gr: EqGraph): boolean => {
  let first = "";
  for (const t of gr.terms.values()) {
    const c = asCtr(t);
    if (c?.$ !== "Ctr") continue;
    if (!first) first = c.k;
    else if (c.k !== first) return true;
  }
  return false;
};
const eqClash = (
  g: Goal,
  gr: EqGraph,
  goalT: Term,
  isEmptyGoal: boolean,
): string | null => {
  if (!gr.clashChecked) {
    gr.clashChecked = true;
    gr.clashEmp = findGraphClash(g, gr);
  }
  if (!gr.clashEmp) return null;
  return isEmptyGoal
    ? gr.clashEmp
    : "Empty.absurd(" + sh(g, goalT) + ", " + gr.clashEmp + ")";
};
const findGraphClash = (g: Goal, gr: EqGraph): string | null => {
  if (gr.adj.size < 3 || !hasDistinctCtrs(gr)) return null;
  const visited = new Set<number>();
  for (const start of gr.adj.keys()) {
    if (visited.has(start)) continue;
    const comp: number[] = [start];
    visited.add(start);
    let first: { h: number; ctr: Term } | null = null;
    for (let qi = 0; qi < comp.length; qi++) {
      const u = comp[qi];
      const cu = asCtr(gr.terms.get(u)!);
      if (cu?.$ === "Ctr") {
        if (!first) first = { h: u, ctr: cu };
        else if (cu.k !== first.ctr.k) {
          const p = eqPath(g, gr, first.h, u);
          const P = p?.T
            ? elim(g, p.T, (k) => (k === cu.k ? "Empty" : "Unit"))
            : null;
          if (p && P) return "{(%" + p.pf + " : " + P + "; Unit{}) : Empty}";
        }
      }
      for (const e of gr.adj.get(u) ?? [])
        if (!visited.has(e.to)) {
          visited.add(e.to);
          comp.push(e.to);
        }
    }
  }
  return null;
};
const tryEqProof = (g: Goal, pf: string): string | null => {
  if (tryText(g, pf)) return pf;
  if (lastErr !== LIN) return null;
  const dup: string[] = [];
  for (let i = 0; i < g.d; i++) {
    const v = g.names[i],
      a = ann(g, i);
    if (!a || a.q.$ !== "Lone" || v === "_" || g.names.indexOf(v, i + 1) >= 0)
      continue;
    const ms = pf.match(new RegExp("(?<![\\w.])" + v + "(?![\\w])", "g"));
    if (ms && ms.length >= 2 && isData(g, a.T)) dup.push(v);
  }
  if (!dup.length) return null;
  const wrapped =
    "(" + dup.map((v) => "+" + v + " = " + v + "; ").join("") + pf + ")";
  return tryText(g, wrapped) ? wrapped : null;
};
const eqClose = (n: GNode, w: Term, ts: Term[]): Pf | null => {
  const g = n.g;
  const gr = buildEqGraph(g, w.$ === "Eql");
  if (!gr) return null;
  const adt = w.$ === "ADT" ? BK.raw[w.k] : null;
  const clash = ts[0]
    ? eqClash(g, gr, n.raw ?? ts[0], adt?.$ === "ADT" && adt.c.length === 0)
    : null;
  if (clash) {
    const ok = tryEqProof(g, clash);
    if (ok) return tm(ok);
  }
  if (w.$ !== "Eql") return null;
  for (const t of ts) {
    if (t.$ !== "Eql") continue;
    const pf = eqCong(g, gr, t.a, t.b, t.T, 2);
    if (!pf) continue;
    const ok = tryEqProof(g, pf);
    if (ok) return tm(ok);
  }
  return null;
};
const closer = (n: GNode, w: Term, skipRefl = false): Pf | null => {
  const g = n.g;
  if (w.$ === "Eql" && !skipRefl && tryText(g, "{==}")) return tm("{==}");
  starvedRefl = w.$ === "Eql" && (skipRefl || lastErr === OOF);
  const adt = w.$ === "ADT" ? BK.raw[w.k] : null;
  if (adt?.$ === "ADT" && adt.c.length === 1 && adt.c[0].n === 0) {
    const s = B.name_show(g.own.file, adt.c[0].k) + "{}";
    if (tryText(g, s)) return tm(s);
  }
  const ts = targetsOf(n);
  const hs = new Set(ts.map(H));
  for (const f of factsOf(g)) {
    if (!usable(f, g.qt)) continue;
    const fits = f.empty
      ? false
      : f.i >= 0
        ? attempt(FUEL_CHECK, () =>
            B.term_compare("LE", g.book, ann(g, f.i).T, g.ty, g.d),
          ) === true
        : hs.has(H(f.T)) || hs.has(H(f.N));
    if (fits && tryText(g, f.pf)) return tm(f.pf);
    const isEmpty =
      f.empty || (f.N?.$ === "ADT" && BK.raw[f.N.k]?.c?.length === 0);
    if (!isEmpty) continue;
    const s =
      adt?.$ === "ADT" && adt.c.length === 0
        ? f.pf
        : "Empty.absurd(" + sh(g, n.raw ?? ts[0]) + ", " + f.pf + ")";
    if (tryText(g, s)) return tm(s);
  }
  return skipRefl ? null : eqClose(n, w, ts);
};
// cheap deterministic destructuring of one Sigma hypothesis in context via annotated Tuple λ-match
const varUsedInLaterHyps = (g: Goal, idx: number): boolean => {
  for (let j = idx + 1; j < g.d; j++) {
    const a = ann(g, j);
    const T = a && attempt(FUEL_NF, () => lower(a.T, j));
    if (T && varsOf(T, new Set()).has(idx)) return true;
  }
  return false;
};
const DESTRUCT_NODES = 400;
const destructAlts = (n: GNode): Alt[] => {
  const g = n.g;
  if ((g.unpacked?.size ?? 0) >= MAX_SIGMA_UNPACK) return [];
  const raw = n.raw ?? attempt(FUEL_NF, () => lower(g.ty, LD(g)));
  if (!raw || size(raw, DESTRUCT_NODES) > DESTRUCT_NODES) return [];
  for (const f of factsOf(g)) {
    if (f.i < 0 || !isSigma(f.N) || g.unpacked?.has(f.i) || !usable(f, g.qt))
      continue;
    if (
      size(f.T, DESTRUCT_NODES) > DESTRUCT_NODES ||
      varUsedInLaterHyps(g, f.i)
    )
      continue;
    const i = f.i;
    let text = "";
    const alt = mkAlt(
      n,
      "destruct",
      null,
      0.1,
      (ps) => tm(text, ps),
      "unpack " + g.names[i],
    );
    alt.holes = 1;
    alt.open = () => {
      const used = new Set(g.names);
      const fa = fresh(g, g.names[i] + "1", used),
        fb = fresh(g, g.names[i] + "2", used);
      const inGoal = varsOf(raw, new Set()).has(i);
      const z = inGoal ? fresh(g, "z", used) : "";
      const goalStr = inGoal
        ? show(
            substAll(raw, H(B.Var(g.names[i], i)), B.Var(z, g.d)),
            [...g.names, z],
            g.own.file,
          )
        : sh(g, raw);
      const fnTy = inGoal
        ? "@" + z + ": " + sh(g, f.T) + " -> " + goalStr
        : sh(g, f.T) + " -> " + goalStr;
      text =
        "{\\{Tuple: " +
        fa +
        " => " +
        fb +
        " => " +
        HOLE +
        "} : " +
        fnTy +
        "}(" +
        g.names[i] +
        ")";
      const r = tryCapture(g, text.replace(/\u0000/g, "?TODO"));
      if (!r || r.holes.length !== 1) {
        alt.why = lastErr ? firstLine(lastErr) : "unpack failed";
        return null;
      }
      const next = new Set(g.unpacked ?? []);
      next.add(i);
      return kidsFrom(alt, r.holes, next);
    };
    return [alt];
  }
  return [];
};
const leafAlts = (n: GNode): Alt[] => {
  const g = n.g;
  // a goal whose own unfolding runs out of fuel (a law over a large world) is heavy: {==} is its step
  const w = wnf(g.ty);
  if (!w && lastErr !== OOF) return [];
  starvedRefl = !w;
  const inherited = heavyAbove(n);
  const c = w ? closer(n, w, inherited) : null;
  if (c) {
    setProof(n, c);
    tag("close");
    return [];
  }
  // {==} that ran out of fuel: a step of its own, deepened in the fuel share; under a heavy ancestor it
  // waits behind the ancestor's own step (which closes more)
  const refl = starvedRefl
    ? mkAlt(n, "refl", "{==}", inherited ? 3 : 0.5, () => tm("{==}"))
    : null;
  if (refl) {
    refl.fuel = FUEL_CHECK * 4;
    if (!inherited) {
      markHeavy(n);
      S.starved.add(refl);
    }
  }
  if (!w) return [refl!];
  if (w.$ === "All") {
    const x = fresh(g, w.k === "_" || w.k === "" ? "x" : w.k, new Set(g.names));
    return [
      mkAlt(n, "intro", x + " => " + HOLE, 0, (ps) => ({
        t: "lam",
        x,
        k: ps[0],
      })),
    ];
  }
  if (n.lv >= MAX_LV) return refl ? [refl] : [];
  const tactics = [
    () => destructAlts(n),
    () => applyAlts(n),
    () => ctorAlts(n, w),
    () => rewriteAlts(n),
    () => liftAlts(n),
  ];
  const alts = tactics
    .flatMap((f) => {
      try {
        return f();
      } catch (e) {
        if (e === TIMEOUT) throw e;
        S.internal++;
        if (process.env.BEND_SYNTH_TRACE)
          console.error(
            "[tactic error] " +
              (
                (e as Error)?.stack ?? (e instanceof Stop ? e.why : String(e))
              ).slice(0, 400),
          );
        return [];
      }
    })
    .filter((a) => a !== null) as Alt[];
  if (refl) alts.push(refl);
  alts.sort((a, b) => a.w - b.w);
  // a step with no subgoal is checked now: the first that checks proves the goal
  // a heavy goal (even {==} ran out of fuel) re-reduces for every check: none is tried eagerly there
  for (const a of refl || inherited
    ? []
    : [
        ...alts.filter((x) => x.holes === 0 && !x.open && !x.lazy).slice(0, 24),
        ...alts.filter((x) => x.quick).slice(0, 8),
      ]) {
    reach(a);
    if (n.pf) return [];
  }
  for (const a of alts) calcAlt(a);
  n.raw = n.N = n.A = undefined;
  return alts;
};
type Callee = {
  text: string;
  T: Term;
  n: number;
  np: number;
  kind: "hyp" | "ih" | "lemma";
  guarded?: boolean;
  x?: number;
};
const guarded = (c: Callee): boolean =>
  (c.guarded ??=
    attempt(FUEL_NF, () =>
      openMeta(c.T, c.n)?.doms.some((dm) => isProp(dm.A)),
    ) === true);
const callText = (c: Callee, args: string[]) =>
  c.text +
  (c.np > 0 || args.length === 0
    ? "(" +
      args
        .slice(0, c.np)
        .map((a, i) => (i < (c.x ?? 0) ? "~" + a : a))
        .join(", ") +
      ")"
    : "") +
  args
    .slice(c.np)
    .map((a) => "(" + a + ")")
    .join("");
const lemmaCallee = (g: Goal, L: Lemma): Callee => ({
  text: B.name_show(g.own.file, L.k),
  T: BK.raw[L.k].T,
  n: L.n,
  np: L.np,
  kind: "lemma",
  guarded: L.guarded,
  x: BK.raw[L.k].x ?? 0,
});
// a self-call can descend only where a match refined the lhs: a constructor among its columns (Bend's
// own descent rule decides the rest). Whoever matched (a split here, a sketch, the user's code) counts
const canRecurse = (g: Goal): boolean =>
  g.lhs?.u !== true &&
  attempt(FUEL_NF, () =>
    B.term_unapply(B.term_strip(g.lhs.t))[1].some((c: Term) => {
      const x = B.term_strip(c);
      return x.$ === "Ctr" || x.$ === "Lit";
    }),
  ) === true;
// Bend's own descent rule, before any check: a self-call's parameters against the lhs columns, read
// left to right, each unchanged until one shrinks; a parameter not fixed here leaves it to Bend
const descends = (
  g: Goal,
  c: Callee,
  sol: (Term | null)[],
  args: string[] = [],
): boolean => {
  if (c.kind !== "ih" || g.own.x > 0 || g.lhs?.u) return true;
  const cols = B.term_unapply(B.term_strip(g.lhs.t))[1];
  for (let j = 0; j < cols.length && j < c.np; j++) {
    const x = sol[j];
    // a fact's proof or a subgoal as the argument: unchanged only if it is the column's own variable
    if (!x) {
      const col = B.term_strip(cols[j]);
      if (col.$ === "Var" && args[j] === col.k) continue;
      return false;
    }
    const ord = attempt(FUEL_NF, () =>
      B.term_descend(
        g.lhs.qs?.[j] ?? B.Lone(),
        B.term_higher(x, g.env),
        cols[j],
      ),
    );
    if (ord === undefined || ord === "LT") return true;
    if (ord !== "EQ") return false;
  }
  return false;
};
const ihCallee = (g: Goal): Callee => ({
  text: B.name_show(g.own.file, g.own.k),
  T: g.own.T,
  n: arity(g.own.T, g.own.n),
  np: g.own.n,
  kind: "ih",
});
const lemmaCands = (g: Goal, targets: Term[]): Callee[] => {
  const seen = new Set<string>(),
    out: Callee[] = [];
  for (const t of targets) {
    for (const hk of t.$ === "Eql" ? [headKey(t), "E|*"] : [headKey(t)]) {
      for (const L of BK.apply.get(hk) ?? []) {
        if (!usableLemma(g, L) || seen.has(L.k) || out.length >= 64) continue;
        seen.add(L.k);
        out.push(lemmaCallee(g, L));
      }
    }
  }
  return out;
};
const hypCallees = (g: Goal): Callee[] => {
  const out: Callee[] = [];
  for (let i = g.d - 1; i >= 0; i--) {
    const a = ann(g, i);
    if (
      !a ||
      g.names[i] === "_" ||
      g.names.indexOf(g.names[i], i + 1) >= 0 ||
      (g.qt.$ !== "None" && a.q.$ === "None")
    )
      continue;
    if (g.unpacked?.has(i) && a.q.$ === "Lone") continue;
    let k = 0;
    for (let t = asAll(a.T); t && k < 12; t = asAll(t.B(B.Var("_", FRESH + k))))
      k++;
    if (k > 0) out.push({ text: g.names[i], T: a.T, n: k, np: 0, kind: "hyp" });
  }
  for (const c of g.own.consts ?? []) {
    const T = g.book.tlds[c.key]?.T;
    let k = 0;
    if (T)
      for (let t = asAll(T); t && k < 12; t = asAll(t.B(B.Var("_", FRESH + k))))
        k++;
    if (k > 0) out.push({ text: c.name, T, n: k, np: 0, kind: "hyp" });
  }
  return out;
};
// a rule's conclusion pattern belongs to the rule and the depth, not to the goal: opened, lowered (and
// normalized, when asked) once, then matched against every goal at that depth
let patMemo = new WeakMap<
  object,
  Map<number, { pc0: Term; concl: Term; pn?: Term | null }>
>();
const patternOf = (c: Callee, d: number) => {
  let m = patMemo.get(c.T);
  if (!m) patMemo.set(c.T, (m = new Map()));
  const key = d * 64 + c.n;
  let p = m.get(key);
  if (!p) {
    const o = openMeta(c.T, c.n);
    const pc0 = o && attempt(FUEL_NF, () => lower(o.concl, d));
    if (!o || !pc0) return null; // out of fuel is not cached
    m.set(key, (p = { pc0, concl: o.concl }));
  }
  return p;
};
const conclSols = (
  g: Goal,
  c: Callee,
  targets: Term[],
  pick?: (e: Term) => Term | null,
): { sols: (Term | null)[][]; spec: number } => {
  const pat = patternOf(c, LD(g));
  const sols: (Term | null)[][] = [];
  if (!pat) return { sols, spec: 0 };
  const pc0 = pat.pc0;
  const seen = new Set<string>();
  const push = (p: Term | null, t: Term) => {
    if (!p) return;
    const s: (Term | null)[] = new Array(c.n).fill(null);
    if (!match(p, t, s, g.d)) return;
    const k = s.map((x) => (x ? String(H(x)) : "_")).join(";");
    if (!seen.has(k)) {
      seen.add(k);
      sols.push(s);
    }
  };
  const pc = pick ? pick(pc0) : pc0;
  const meta = (t: Term) => t.$ === "Var" && t.i >= META;
  // {?a == ?b} fits every equation: backward it says nothing (forward, its premises select it)
  if (pc?.$ === "Eql" && meta(pc.a) && meta(pc.b)) return { sols, spec: 0 };
  for (const t of targets) push(pc, t);
  if (sols.length === 0 && targets.length) {
    if (pat.pn === undefined) pat.pn = nf(pat.concl, LD(g)) ?? null;
    const pn = pat.pn;
    const ps = pn && (pick ? pick(pn) : pn);
    if (ps && H(ps) !== H(pc ?? pn)) for (const t of targets) push(ps, t);
  }
  return { sols, spec: pc ? size(pc) : 0 };
};
type Applied = { args: string[]; holes: number; sol: (Term | null)[] };
type Fill = {
  g: Goal;
  c: Callee;
  sol: (Term | null)[];
  via: (string | null)[];
  prem: boolean[];
  o: { doms: Dom[]; concl: Term };
  nfFirst?: boolean;
};
const solH = (g: Goal, s: (Term | null)[]) =>
  s.map((x) => (x ? B.term_higher(x, g.env) : null));
const complete = (
  g: Goal,
  c: Callee,
  s0: (Term | null)[],
  refl: boolean,
  nfFirst = false,
): Applied | null => {
  const sol = s0.slice();
  const o = openMeta(c.T, c.n, solH(g, sol));
  if (!o) return null;
  const f: Fill = {
    g,
    c,
    sol,
    via: new Array(c.n).fill(null),
    prem: o.doms.map((dm, j) => !sol[j] && isPrem(dm.A, g.d)),
    o,
    nfFirst,
  };
  if (
    !fitPremises(f) ||
    (refl && !reflPremises(f)) ||
    !closedConsts(f) ||
    f.sol.some((s, j) => !s && !f.prem[j])
  )
    return null;
  return argsOf(f);
};
// a template's ~ arguments left open after unification: a closed constant of that type (a laws record,
// Spans.Span.laws()); a ~ argument is never a hole
const closedConsts = (f: Fill): boolean => {
  const { g, c } = f;
  for (let j = 0; j < (c.x ?? 0); j++) {
    if (f.sol[j] || f.via[j]) continue;
    const A = attempt(FUEL_NF, () => lower(f.o.doms[j].A, LD(g)));
    if (!A) return false;
    let found = false;
    for (const L of bucket(BK.apply, headKey(A)).slice(0, 48)) {
      if (L.np !== 0 || L.n !== 0 || !usableLemma(g, L)) continue;
      const T = attempt(FUEL_NF, () => lower(BK.raw[L.k].T, 0));
      const s2 = f.sol.slice();
      if (!T || !match(A, T, s2, g.d)) continue;
      s2.forEach((x, i) => {
        f.sol[i] = x;
      });
      f.sol[j] = B.Ref(L.k);
      f.prem[j] = false;
      found = true;
      break;
    }
    if (!found || !reopen(f)) return false;
  }
  return true;
};
const reopen = (f: Fill): boolean => {
  const o = openMeta(f.c.T, f.c.n, solH(f.g, f.sol));
  if (o) f.o = o;
  return o !== null;
};
const fitPremises = (f: Fill): boolean => {
  const { g } = f;
  const facts = factsOf(g);
  for (let round = 0; round < 3; round++) {
    let progress = false;
    for (let j = 0; j < f.c.n; j++) {
      if (!f.prem[j] || f.via[j]) continue;
      const dom = f.o.doms[j];
      const A = attempt(FUEL_NF, () => lower(dom.A, LD(g)));
      if (!A) continue;
      const qt = B.quant_dem(dom.q, g.qt);
      const fit = (p: Term) =>
        facts.some((fa) => {
          if (fa.empty || !usable(fa, qt)) return false;
          // the fact read as stated, then in normal form (nfFirst: the other way round)
          const [r1, r2] = f.nfFirst ? [fa.N, fa.T] : [fa.T, fa.N];
          let s2 = f.sol.slice();
          if (
            !match(p, r1, s2, g.d) &&
            !match(p, r2, (s2 = f.sol.slice()), g.d)
          )
            return false;
          s2.forEach((x, i) => {
            f.sol[i] = x;
          });
          f.via[j] = fa.pf;
          return true;
        });
      // a premise read as stated, or in normal form: the first that fits a fact wins (nfFirst: the other order)
      if (f.nfFirst) {
        const An = nf(dom.A, LD(g));
        if ((An && fit(An)) || fit(A)) progress = true;
      } else {
        const An = fit(A) ? null : nf(dom.A, LD(g));
        if (f.via[j] || (An && H(An) !== H(A) && fit(An))) progress = true;
      }
    }
    if (!progress) return true;
    if (!reopen(f)) return false;
  }
  return true;
};
const reflPremises = (f: Fill): boolean => {
  const open = (t: Term) =>
    t.$ === "Var" && t.i >= META && !f.sol[t.i - META] && !f.prem[t.i - META];
  for (let j = 0; j < f.c.n; j++) {
    if (!f.prem[j] || f.via[j]) continue;
    const A = attempt(FUEL_NF, () => lower(f.o.doms[j].A, LD(f.g)));
    if (A?.$ !== "Eql") continue;
    const [x, v] =
      open(A.b) && !hasMeta(A.a)
        ? [A.b, A.a]
        : open(A.a) && !hasMeta(A.b)
          ? [A.a, A.b]
          : [null, null];
    if (!x || !closedBelow(v, f.g.d)) continue;
    f.sol[x.i - META] = v;
    if (!reopen(f)) return false;
  }
  return true;
};
// the call's arguments: a value, a fact's proof, or a HOLE for a premise (the checker gives its goal)
const argsOf = (f: Fill): Applied | null => {
  const { g, c } = f;
  const args: string[] = [];
  let holes = 0;
  for (let j = 0; j < c.n; j++) {
    const s = f.sol[j],
      v = f.via[j];
    if (s || v) {
      args.push(s ? sh(g, s) : v!);
      continue;
    }
    if (attempt(FUEL_NF, () => hasMeta(lower(f.o.doms[j].A, LD(g)))) !== false)
      return null;
    args.push(HOLE);
    holes++;
  }
  return { args, holes, sol: f.sol };
};
const applyAlts = (n: GNode): (Alt | null)[] => {
  const g = n.g;
  const targets = targetsOf(n);
  if (!targets.length) return [];
  const callees = [
    ...hypCallees(g),
    ...(canRecurse(g) ? [ihCallee(g)] : []),
    ...lemmaCands(g, targets),
  ];
  const swapped = BK.raw["Equal.sym"]
    ? targets.filter((t) => t.$ === "Eql").map((t) => B.Eql(t.b, t.a, t.T))
    : [];
  const found: { c: Callee; r: Applied; spec: number; sym: Term | null }[] = [];
  for (const c of [
    ...callees,
    ...lemmaCands(g, swapped).filter(
      (x) => !callees.some((y) => y.text === x.text),
    ),
  ]) {
    if (late()) throw TIMEOUT;
    for (const [ts, sym] of [
      [targets, null],
      [swapped, swapped[0] ?? null],
    ] as [Term[], Term | null][]) {
      if (!ts.length) continue;
      const { sols, spec } = conclSols(g, c, ts);
      for (const s of sols.slice(0, 2)) {
        const r = complete(g, c, s, false);
        if (r && descends(g, c, r.sol, r.args)) found.push({ c, r, spec, sym });
      }
    }
    if (found.length >= 32) break;
  }
  const preserveIh = canRecurse(g) && targets.some(hasLoopUpdater);
  found.sort(
    (a, b) =>
      (a.c.kind === "lemma" ? 1 : 0) - (b.c.kind === "lemma" ? 1 : 0) ||
      b.spec - a.spec ||
      (a.sym ? 1 : 0) - (b.sym ? 1 : 0),
  );
  return found.map(({ c, r, sym }, i) => {
    const call = callText(c, r.args);
    const text = sym ? symText(g, sym, call) : call;
    const baseW = preserveIh && c.kind === "ih" ? 0.5 : 1;
    return mkAlt(
      n,
      "apply:" + c.kind,
      text,
      baseW + i * 0.01 + r.holes * 0.1,
      (ps) => tm(text, ps),
    );
  });
};
// a constructor of a datatype of facts (a pair, an Or): one subgoal per field, each a fact. A first
// field that is a witness (Exists(Nat, i => P(i)), Lists.Some) is given by value, one alternative per
// small value, smallest first, each a step dearer than the one before; a value whose obligations
// evaluate to false is refuted at once. A later witness no search can give: that alternative dies.
// The one constructor of a conjunction (A & B, or a witness and its proof) only unfolds a type the
// checker has computed, so it takes no depth (an Or's choice does)
const ctorAlts = (n: GNode, w: Term): (Alt | null)[] => {
  const g = n.g;
  const adt =
    w.$ === "ADT"
      ? attempt(FUEL_NF, () => B.book_adt(g.book, w, g.ctx, g.own.k))
      : null;
  if (
    !adt ||
    adt.c.length === 0 ||
    adt.c.length > 4 ||
    (adt.c.length === 1 && adt.c[0].n === 0) ||
    !isProp(g.ty)
  )
    return [];
  return adt.c.flatMap((ctr: Term) => {
    const name = B.name_show(g.own.file, ctr.k);
    const alt = (first: string, w0: number, witness: boolean) => {
      const s =
        name +
        "{" +
        (ctr.n === 0 ? [] : [first, ...Array(ctr.n - 1).fill(HOLE)]).join(
          ", ",
        ) +
        "}";
      const a = mkAlt(n, adt.c.length === 1 ? "and" : "ctor", s, w0, (ps) =>
        tm(s, ps),
      );
      if (adt.c.length === 1 && !witness) a.quick = true;
      const open0 = a.probe!;
      a.probe = null;
      a.open = () => {
        const r = tryCapture(g, open0);
        if (!r || r.holes.some((h) => !isProp(h.ty))) return null;
        if (
          witness &&
          r.holes.some(
            (h) => withFuel(FUEL_CHECK, () => decide(h.ty, 0)) === false,
          )
        )
          return null;
        return kidsFrom(a, r.holes);
      };
      return a;
    };
    const A =
      ctr.n > 0
        ? attempt(
            FUEL_NF,
            () =>
              B.tele_head(
                g.book,
                B.tele_fill(g.book, ctr.T, w.x, g.ctx, g.own.k),
                g.ctx,
                g.own.k,
              ).A,
          )
        : undefined;
    if (!A || isProp(A))
      return [alt(HOLE, adt.c.length === 1 ? 0.2 : 1 + ctr.n * 0.1, false)];
    return valuesOf(A, 1, 0, WITNESS_NATS).map((v, j) =>
      alt(sh(g, v), 1 + ctr.n * 0.1 + j * 0.5, true),
    );
  });
};
type RwCand = {
  base: Term;
  from: Term;
  to: Term;
  e: () => string;
  ekey: string;
  holes: number;
  tag: string;
  score: number;
  blocker?: boolean;
};
const RW_NODES = 2000;
const rewriteAlts = (n: GNode): (Alt | null)[] => {
  const g = n.g;
  if (n.rws >= MAX_RW) return [];
  // each base with how its normal form was taken (atoms; null: as written)
  const bases: { t: Term; atoms: boolean | null }[] = [];
  for (const [t, atoms] of [
    [nf(g.ty, LD(g)), false],
    [nf(g.ty, LD(g), true), true],
    [attempt(FUEL_NF, () => lower(g.ty, LD(g))), null],
  ] as [Term, boolean | null][])
    if (
      t &&
      size(t, RW_NODES) <= RW_NODES &&
      !bases.some((x) => H(x.t) === H(t))
    )
      bases.push({ t, atoms });
  const cands: RwCand[] = [];
  const hyps = hypRules(g);
  for (const [bi, base] of bases.entries())
    rwCands(g, base.t, bi > 0, hyps, cands);
  cands.sort((a, b) => a.score - b.score);
  // a lemma rewrite should unstick evaluation: where a lemma rewrites a position the goal is stuck on, lemma
  // rewrites go nowhere else (facts, local and few, keep every position)
  if (cands.some((c) => c.tag === "rw:lemma" && c.blocker)) {
    const keep = cands.filter((c) => c.tag !== "rw:lemma" || c.blocker);
    cands.length = 0;
    cands.push(...keep);
  }
  const out: (Alt | null)[] = substAlts(n);
  const seen = new Set<number>();
  const counts = cands.map((c) =>
    contains(c.to, H(c.from)) ? 0 : occurrences(c.base, H(c.from)),
  );
  const sites = [
    ...cands.filter((_, i) => counts[i] > 0).map((c) => ({ c, at: -1 })),
    ...cands.flatMap((c, i) =>
      counts[i] > 1 && counts[i] <= 4
        ? Array.from({ length: counts[i] }, (_, at) => ({ c, at }))
        : [],
    ),
  ];
  let open = 0;
  for (const { c, at } of sites) {
    if (open >= 16 && c.holes > 0) continue;
    const fh = H(c.from);
    // one candidate per (base, subterm, replacement, position, evidence): what fixes its result and its
    // justification (the checker may refuse one justification of a result and not another)
    const sk = mixH(H(c.base), fh, H(c.to), at + 1, strH(c.ekey));
    if (seen.has(sk)) continue;
    seen.add(sk);
    if (c.holes > 0 && open++ >= 16) continue;
    // nothing is printed or rebuilt until the search reaches the step (a goal over machine words is large)
    const m = c.holes;
    let P = "",
      e = "",
      done: string | null = null;
    const a = mkAlt(
      n,
      c.tag,
      null,
      1 + c.score * 0.1 + m * 0.1,
      (ps) => ({
        t: "rw",
        e: tm(e, ps.slice(0, m)),
        P,
        k: done !== null ? tm(done) : ps[m],
      }),
      "%" +
        c.ekey.replace(/^[01]/, "").replace(/\u0000/g, "?") +
        " (" +
        c.tag +
        ")",
    );
    a.holes = m + 1;
    a.quick = m === 0;
    a.lazy = () => {
      e = c.e();
      const atoms = bases.find((b) => H(b.t) === H(c.base))?.atoms ?? null;
      const view =
        atoms === null
          ? undefined
          : attempt(FUEL_NF, () => exposing(g.ty, LD(g), fh, atoms));
      const into =
        view && occurrences(view, fh) === occurrences(c.base, fh)
          ? view
          : c.base;
      P = show(
        replace(into, fh, B.Var("_", g.d), at),
        [...g.names, "_"],
        g.own.file,
      );
      done = closingText(g, replace(c.base, fh, c.to, at));
      a.note = "%" + e.replace(/\u0000/g, "?") + " : " + clip(P, 160);
      return "%" + e + " : " + P + "; " + (done ?? HOLE);
    };
    out.push(a);
  }
  return out;
};
// subst, J in full: a hypothesis h : {v == x} with x a variable of the context abstracts the goal over the
// endpoint x and over the proof h itself (%E@h : P; ..): what an indexed constructor's equation field
// needs, where the goal names both the index and the proof (Num{n, h} : Expr<t> with h : {TNum == t})
const substAll = (t: Term, h: number, by: Term): Term => {
  if (H(t) === h) return by;
  const go = (x: Term) => substAll(x, h, by);
  switch (t.$) {
    case "App":
      return B.App(go(t.f), go(t.x));
    case "Ctr":
      return B.Ctr(t.k, t.x.map(go));
    case "ADT":
      return B.ADT(t.k, t.x.map(go), undefined, t.r);
    case "Eql":
      return B.Eql(go(t.a), go(t.b), go(t.T));
    case "Lam":
      return B.Lam(t.k, t.i, go(t.f), undefined, t.q);
    case "All":
      return B.All(t.q, t.k, t.i, go(t.A), go(t.B));
    case "Typ":
      return B.Typ(go(t.g));
    default:
      return t;
  }
};
const substAlts = (n: GNode): Alt[] => {
  const g = n.g,
    out: Alt[] = [];
  const raw = attempt(FUEL_NF, () => lower(g.ty, LD(g)));
  if (!raw) return out;
  for (const f of factsOf(g)) {
    if (f.i < 0 || out.length >= 4) continue;
    const E = f.T;
    if (E?.$ !== "Eql") continue;
    const x = E.b;
    if (
      x.$ !== "Var" ||
      x.i >= g.d ||
      x.i === f.i ||
      contains(E.a, H(x)) ||
      !contains(raw, H(x))
    )
      continue;
    const names = [...g.names, "_"];
    const En = fresh(g, "E", new Set(g.names));
    names[f.i] = En;
    const P = attempt(FUEL_NF, () =>
      show(
        substAll(
          substAll(raw, H(x), B.Var("_", g.d)),
          H(B.Var(g.names[f.i], f.i)),
          B.Var(En, f.i),
        ),
        names,
        g.own.file,
      ),
    );
    if (!P) continue;
    out.push(
      mkAlt(
        n,
        "rw:subst",
        "%" + En + "@" + g.names[f.i] + " : " + P + "; " + HOLE,
        0.8,
        (ps) => ({ t: "rw", e: tm(En + "@" + g.names[f.i]), P, k: ps[0] }),
      ),
    );
  }
  return out;
};
const closingText = (g: Goal, G: Term): string | null => {
  if (G.$ === "Eql" && H(G.a) === H(G.b)) return "{==}";
  const h = H(G);
  return (
    factsOf(g).find(
      (f) => !f.empty && usable(f, g.qt) && (H(f.T) === h || H(f.N) === h),
    )?.pf ?? null
  );
};
type RwSite = {
  base: Term;
  subs: Map<number, Term>;
  hyps: Map<string, RwRule[]>;
  score: (from: Term, base: number) => number;
  blk: (from: Term) => boolean;
};
const rwCands = (
  g: Goal,
  N: Term,
  isRaw: boolean,
  hyps: Map<string, RwRule[]>,
  cands: RwCand[],
) => {
  const subs = new Map<number, Term>();
  subterms(N, subs);
  const blk: Term[] = [];
  blockers(N, blk);
  const blkKeys = new Set(blk.map(H));
  const site: RwSite = {
    base: N,
    subs,
    hyps,
    score: (from, base) =>
      base + (blkKeys.has(H(from)) ? 0 : 1) + (isRaw ? 0.2 : 0),
    blk: (from) => blkKeys.has(H(from)),
  };
  for (const f of factsOf(g)) {
    if (!usable(f, g.qt)) continue;
    for (const E of f.N && f.N !== f.T ? [f.T, f.N] : [f.T]) {
      if (
        E?.$ !== "Eql" ||
        H(E.a) === H(E.b) ||
        !site.subs.has(H(E.b)) ||
        !/^(Var|App|Ctr|Lit)$/.test(E.b.$)
      )
        continue;
      cands.push({
        base: site.base,
        from: E.b,
        to: E.a,
        e: () => f.pf,
        ekey: f.pf,
        holes: 0,
        tag: "rw:fact",
        score: site.score(E.b, 0),
      });
    }
  }
  calleeRws(g, site, cands);
};
type RwRule = { c: Callee; side: 0 | 1; tag: string };
const hypRules = (g: Goal): Map<string, RwRule[]> => {
  const out = new Map<string, RwRule[]>();
  for (const c of hypCallees(g)) {
    const E = attempt(FUEL_NF, () => {
      const o = openMeta(c.T, c.n);
      return o ? lower(o.concl, LD(g)) : null;
    });
    if (E?.$ !== "Eql") continue;
    for (const side of [0, 1] as const) {
      const t = side === 0 ? E.a : E.b,
        hk = headKey(t);
      if (hk.startsWith("R:") || (hk === "V" && t.$ === "App"))
        out.set(hk, [...(out.get(hk) ?? []), { c, side, tag: "rw:hyp" }]);
    }
  }
  return out;
};
const calleeRws = (g: Goal, site: RwSite, cands: RwCand[]) => {
  const ih = canRecurse(g) ? ihCallee(g) : null;
  const ihEq =
    ih &&
    attempt(FUEL_NF, () => {
      const o = openMeta(ih.T, ih.n);
      return o ? lower(o.concl, LD(g)) : null;
    });
  for (const s of site.subs.values()) {
    const hk = headKey(s);
    // local rules (hypotheses, the induction hypothesis) and lemmas, each by s's head and the wildcard
    const entries: RwRule[] = bucket(site.hyps, hk).slice();
    if (ih && ihEq?.$ === "Eql" && hk.startsWith("R:"))
      for (const side of [0, 1] as const)
        if (headKey(side === 0 ? ihEq.a : ihEq.b) === hk)
          entries.push({ c: ih, side, tag: "rw:ih" });
    for (const { L, side } of bucket(BK.rw, hk))
      if (usableLemma(g, L) && entries.length <= 24)
        entries.push({ c: lemmaCallee(g, L), side, tag: "rw:lemma" });
    for (const en of entries) {
      if (late()) throw TIMEOUT;
      const { sols } = conclSols(g, en.c, [s], (o) =>
        o.$ === "Eql" ? (en.side === 0 ? o.a : o.b) : null,
      );
      for (const s0 of sols.slice(0, 2)) {
        const r0 = complete(g, en.c, s0, true);
        const r = r0 && descends(g, en.c, r0.sol, r0.args) ? r0 : null;
        const o2 = r && openMeta(en.c.T, en.c.n, solH(g, r.sol));
        const E = o2 && attempt(FUEL_NF, () => lower(o2.concl, LD(g)));
        if (!r || E?.$ !== "Eql" || hasMeta(E)) continue;
        const to = en.side === 0 ? E.b : E.a;
        if (H(to) === H(s)) continue;
        const call = callText(en.c, r.args);
        if (en.side === 0 && !BK.raw["Equal.sym"]) continue;
        const frameBoost = en.tag === "rw:ih" && hasLoopUpdater(s);
        cands.push({
          base: site.base,
          from: s,
          to,
          e: () => (en.side === 0 ? symText(g, E, call) : call),
          ekey: en.side + call,
          holes: r.holes,
          tag: en.tag,
          score: frameBoost
            ? -1
            : site.score(
                s,
                en.c.n === 0 ? -0.5 : en.c.kind === "lemma" ? 0.5 : 0,
              ),
          blocker: frameBoost || site.blk(s),
        });
      }
    }
  }
};

// ---- lift: the goal as a helper def over its context, so its parameters can be split with descent.
// With a stuck call t generalized: a parameter x, an equation hx: {x == t}, t replaced by x in the goal
// and the facts that name it; splitting x then decides the call (case analysis on a computed value) ----
// ---- bounded accumulator generalization (ACL2-style): generalize 1-3 concrete constant accumulator
// arguments of a recursive call in the goal, optionally with a definitional left-identity bridge,
// gated by Bend typecheck and 2-ms small-instance refutation ----
type AccKind = "Nat" | "U32" | "List" | "Bool";
type AccSlot = { j: number; arg: Term; kind: AccKind };
const accConstKind = (t: Term): AccKind | null => {
  if (t.$ === "Lit" && t.k === "Nat" && t.v === 0) return "Nat";
  if (t.$ === "Lit" && t.k === "U32" && t.v === 0) return "U32";
  if (t.$ === "Ctr" && t.x.length === 0) {
    if (t.k === "Zero") return "Nat";
    if (t.k === "Nil") return "List";
    if (t.k === "False" || t.k === "True") return "Bool";
  }
  return null;
};
const findAccCalls = (
  t0: Term,
): { call: Term; k: string; xs: Term[]; slots: AccSlot[] }[] => {
  const out: { call: Term; k: string; xs: Term[]; slots: AccSlot[] }[] = [],
    seen = new Set<number>();
  let left = 64;
  some(t0, (t) => {
    if (--left < 0 || out.length >= 2) return true;
    if (t.$ !== "App" || seen.has(H(t))) return false;
    const [hd, xs] = B.term_unapply(t);
    if (hd.$ !== "Ref") return false;
    const info = recInfoOf(hd.k);
    if (!info.recursive || info.changing.size === 0) return false;
    const ms = matchedOf(hd.k);
    const slots: AccSlot[] = [];
    for (let j = 0; j < xs.length; j++) {
      if (!info.changing.has(j) || ms.has(j)) continue;
      const kind = accConstKind(xs[j]);
      if (kind) slots.push({ j, arg: xs[j], kind });
    }
    if (slots.length >= 1 && slots.length <= 3) {
      seen.add(H(t));
      out.push({ call: t, k: hd.k, xs, slots });
    }
    return false;
  });
  return out;
};
const bridgeOther = (
  g: Goal,
  slot: AccSlot,
  accVar: Term,
  accT: Term,
  other: Term,
  goalT: Term,
): Term | null => {
  const tk = headKey(goalT);
  if (slot.kind === "Nat" && tk === "A:Nat" && BK.raw["Nat.add"]) {
    return B.App(B.App(B.Ref("Nat.add"), accVar), other);
  }
  if (
    slot.kind === "List" &&
    accT.$ === "ADT" &&
    accT.k === "List" &&
    accT.x.length >= 2
  ) {
    if (tk === "A:List" && BK.raw["List.append"]) {
      return B.App(
        B.App(B.App(B.App(B.Ref("List.append"), accT.x[0]), accT.x[1]), accVar),
        other,
      );
    }
    if (tk === "A:Nat" && BK.raw["List.length"] && BK.raw["Nat.add"]) {
      const lenAcc = B.App(
        B.App(B.App(B.Ref("List.length"), accT.x[0]), accT.x[1]),
        accVar,
      );
      return B.App(B.App(B.Ref("Nat.add"), lenAcc), other);
    }
  }
  if (slot.kind === "Bool" && tk === "A:Bool") {
    const fn = slot.arg.k === "False" ? "Bool.or" : "Bool.and";
    if (BK.raw[fn]) return B.App(B.App(B.Ref(fn), accVar), other);
  }
  return null;
};
const accParamTypes = (
  g: Goal,
  k: string,
  xs: Term[],
  slots: AccSlot[],
): Term[] | null => {
  const def = BK.raw[k];
  if (def?.$ !== "Def") return null;
  const sol = xs.map((x) => B.term_higher(x, g.env));
  const o = attempt(FUEL_NF, () =>
    openMeta(def.T, Math.min(def.n, xs.length), sol),
  );
  if (!o) return null;
  const out: Term[] = [];
  for (const s of slots) {
    const dom = o.doms[s.j];
    const T = dom && attempt(FUEL_NF, () => lower(dom.A, LD(g)));
    if (!T || hasMeta(T)) return null;
    out.push(T);
  }
  return out;
};
const buildAccPlans = (
  g: Goal,
  goalRaw: Term,
  hit: { call: Term; k: string; xs: Term[]; slots: AccSlot[] },
  accNames: string[],
  accTypes: Term[],
): LiftPlan[] => {
  const names = [...g.names, ...accNames];
  const origParams: string[] = [];
  for (let i = 0; i < g.d; i++) {
    const T = attempt(FUEL_NF, () => lower(ann(g, i).T, LD(g)));
    if (!T) return [];
    origParams.push(
      quantText(g, i) + g.names[i] + ": " + show(T, names, g.own.file),
    );
  }
  const newXs = hit.xs.slice();
  const accParams: string[] = [],
    accArgs: string[] = [];
  hit.slots.forEach((s, r) => {
    const v = B.Var(accNames[r], g.d + r);
    newXs[s.j] = v;
    const q = isData(g, B.term_higher(accTypes[r], g.env)) ? "+" : "";
    accParams.push(
      q + accNames[r] + ": " + show(accTypes[r], names, g.own.file),
    );
    accArgs.push(sh(g, s.arg));
  });
  const genCall = newXs.reduce((f: Term, x: Term) => B.App(f, x), B.Ref(hit.k));
  const params = [...origParams, ...accParams],
    args = [...g.names, ...accArgs];
  const plans: LiftPlan[] = [
    {
      params,
      args,
      goal: show(replace(goalRaw, H(hit.call), genCall), names, g.own.file),
      pre: "",
    },
  ];
  if (hit.slots.length === 1 && goalRaw.$ === "Eql") {
    const ch = H(hit.call),
      inL = contains(goalRaw.a, ch),
      inR = contains(goalRaw.b, ch);
    if (inL !== inR) {
      const accVar = B.Var(accNames[0], g.d);
      const bridged = bridgeOther(
        g,
        hit.slots[0],
        accVar,
        accTypes[0],
        inL ? goalRaw.b : goalRaw.a,
        goalRaw.T,
      );
      if (bridged) {
        const na = inL ? replace(goalRaw.a, ch, genCall) : bridged;
        const nb = inR ? replace(goalRaw.b, ch, genCall) : bridged;
        plans.push({
          params,
          args,
          goal: show(B.Eql(na, nb, goalRaw.T), names, g.own.file),
          pre: "",
        });
      }
    }
  }
  return plans;
};
const accLiftAlts = (n: GNode): Alt[] => {
  const g = n.g,
    goalRaw = n.raw;
  if (
    g.own.level > 0 ||
    n.lv > 0 ||
    g.d > 10 ||
    !goalRaw ||
    size(goalRaw, REMEMBER_MAX_NODES) > REMEMBER_MAX_NODES
  )
    return [];
  const hits = findAccCalls(goalRaw);
  if (!hits.length) return [];
  const out: Alt[] = [];
  for (const hit of hits) {
    const alt = mkAlt(
      n,
      "lift:acc",
      null,
      2.2,
      (ps) => ps[0],
      "generalize accumulator(s) of " + shortOf(hit.k),
    );
    alt.open = () => {
      if (S.helpers >= MAX_HELPERS) {
        alt.why = "the helper cap";
        return null;
      }
      const tpl = templatePrefix(g);
      const accTypes = tpl && accParamTypes(g, hit.k, hit.xs, hit.slots);
      if (!tpl || !accTypes) return null;
      const used = new Set([
        ...g.names,
        ...(g.own.consts ?? []).map((c) => c.name),
      ]);
      const accNames = hit.slots.map((_, r) =>
        fresh(g, "acc" + (r ? String(r + 1) : ""), used),
      );
      const drv = strictOf(hit.k);
      const drvVar =
        drv !== null && hit.xs[drv]?.$ === "Var" && hit.xs[drv].i < g.d
          ? g.names[hit.xs[drv].i]
          : undefined;
      for (const plan of buildAccPlans(g, goalRaw, hit, accNames, accTypes)) {
        const res = tryHelperPlan(g, plan, tpl);
        if (typeof res === "string") {
          alt.why = res;
          continue;
        }
        if (refuted(res.hk) !== null) {
          dropTemp(res.hk);
          alt.why = "generalization refuted at small instance";
          continue;
        }
        S.helpers++;
        alt.build = (ps) => ({
          t: "def",
          name: res.name,
          head: res.head,
          body: ps[0],
          call: res.call,
        });
        const rg = rootGoal(owner(res.hk, g.own.level + 1, g.own.root));
        if (rg && drvVar) rg.prefer = drvVar;
        const kid = rg && mkNode(rg, alt, 0, 0);
        return kid ? [kid] : null;
      }
      return null;
    };
    out.push(alt);
  }
  return out;
};
const liftAlts = (n: GNode): (Alt | null)[] => {
  const g = n.g;
  if (g.own.level >= MAX_LEVEL || g.d === 0 || n.lv > 2) return [];
  const names = g.names;
  if (
    new Set(names).size !== names.length ||
    names.some((x) => x === "_" || x === "" || !/^[A-Za-z_]\w*$/.test(x))
  )
    return [];
  const underNode = n.up?.tag === "intro" && n.up.up.g.pend > 0;
  const underLambda = n.up?.tag === "intro" && n.up.up.g.pend === 0;
  const out: (Alt | null)[] = underLambda ? [liftAlt(n, null)] : [];
  try {
    const blk: Term[] = [];
    targetsOf(n);
    out.push(...accLiftAlts(n));
    if (n.A) blockers(n.A, blk);
    if (blk.length === 0 && n.N && (!n.A || H(n.N) !== H(n.A)))
      blockers(n.N, blk);
    for (const f of factsOf(g)) {
      if (f.i < 0) continue;
      f.A ??= nf(ann(g, f.i).T, LD(g), true, 20000) ?? f.N;
      if (f.A) blockers(f.A, blk);
    }
    if (
      !underNode &&
      !underLambda &&
      blk.some((t) => t.$ === "Var" && t.i < g.d)
    )
      out.push(liftAlt(n, null));
    let cases = 0;
    for (const f of factsOf(g)) {
      if (cases >= 2 || f.i >= 0 || !f.fwd) continue;
      const w = wnf(B.term_higher(f.T, g.env));
      const adt = w?.$ === "ADT" ? BK.raw[w.k] : null;
      if (adt?.$ === "ADT" && adt.c.length >= 2 && adt.c.length <= 4) {
        out.push(liftAlt(n, null, f));
        cases++;
      }
    }
    const seen = new Set<number>();
    const rank = new Map(
      blk.map((t) => [
        t,
        (t.$ === "App" && isAtom(B.term_higher(t, g.env), g.d) ? 0 : 1e6) +
          size(t, 1e5),
      ]),
    );
    let made = 0;
    for (const t of [...blk].sort((x, y) => rank.get(x)! - rank.get(y)!)) {
      if (made >= 3) break;
      if (t.$ !== "App" || seen.has(H(t)) || !closedBelow(t, g.d)) continue;
      seen.add(H(t));
      const T = attempt(
        FUEL_NF,
        () =>
          B.term_infer(
            g.book,
            g.lhs,
            B.term_higher(t, g.env),
            B.None(),
            g.ctx,
            g.d,
          ).ty,
      );
      const w = T && wnf(T);
      const adt = w?.$ === "ADT" ? BK.raw[w.k] : null;
      const splittable =
        adt?.$ === "ADT" &&
        ((adt.c.length >= 2 && adt.c.length <= 8) || isSigma(w));
      const Tl = splittable
        ? attempt(FUEL_NF, () => lower(T, LD(g)))
        : undefined;
      if (Tl) {
        out.push(liftAlt(n, { t, T: Tl }));
        made++;
      }
    }
  } catch (e) {
    if (e === TIMEOUT) throw e;
    S.internal++;
  }
  return out;
};
const helperName = (
  own: Owner,
  sfx = ".g",
  used: Set<string> = new Set(),
): string => {
  const taken = new Set(Object.keys(BK.raw).map(shortOf));
  for (let i = 1; ; i++) {
    const nm = own.root + sfx + i;
    if (
      !taken.has(nm) &&
      !used.has(nm) &&
      !fileText(BK.entry).includes("def " + nm + "(")
    )
      return nm;
  }
};
const addTemp = (head: string, own: Owner): string | null => {
  const n0 = BK.book.order.length;
  try {
    withHols(() =>
      B.parse_book(
        BK.book,
        BK.top,
        head + "\n  ?TODO\n",
        own.file?.ns ?? "",
        own.file?.al ?? {},
      ),
    );
  } catch {
    BK.book.order.length = n0;
    return null;
  }
  const hk = BK.book.order[n0];
  if (!hk || BK.raw[hk]?.$ !== "Def") {
    for (const k of BK.book.order.slice(n0)) delete BK.raw[k];
    BK.book.order.length = n0;
    return null;
  }
  BK.temps.push(hk);
  BK.order.set(hk, own.order - 0.5 + BK.temps.length * 1e-6);
  BK.files.set(hk, own.file);
  BK.src.set(hk, {
    file: BK.entry,
    header: head,
    body: "  ?TODO",
    bodyLine: 0,
  });
  return hk;
};
const forget = (k: string) => {
  BK.strict.delete(k);
  BK.matched.delete(k);
  BK.enums.delete(k);
  BK.recInfo.delete(k);
};
const dropTemp = (hk: string) => {
  delete BK.raw[hk];
  const j = BK.book.order.indexOf(hk);
  if (j >= 0) BK.book.order.splice(j, 1);
  BK.order.delete(hk);
  BK.files.delete(hk);
  BK.src.delete(hk);
  forget(hk);
  const t = BK.temps.indexOf(hk);
  if (t >= 0) BK.temps.splice(t, 1);
};
const dropTemps = () => {
  for (const hk of [...BK.temps]) dropTemp(hk);
};
const quantText = (g: Goal, i: number): string => B.quant_show(ann(g, i).q);
type LiftPlan = { params: string[]; args: string[]; goal: string; pre: string };
const templatePrefix = (
  g: Goal,
): { params: string[]; args: string[] } | null => {
  const consts = g.own.consts ?? [];
  const params: string[] = [],
    args: string[] = [];
  for (const c of consts) {
    const T = g.book.tlds[c.key]?.T;
    const Ts = T && attempt(FUEL_NF, () => show(lower(T, 0), [], g.own.file));
    if (!Ts) return null;
    params.push("~" + c.name + ": " + Ts);
    args.push("~" + c.name);
  }
  return { params, args };
};
const REMEMBER_MAX_CTX = 12,
  REMEMBER_MAX_NODES = 200;
const rememberPlan = (
  g: Goal,
  gen: { t: Term; T: Term },
  x: string,
  hx: string,
  pre: string,
): LiftPlan | null => {
  if (
    g.d > REMEMBER_MAX_CTX ||
    size(gen.t, REMEMBER_MAX_NODES) > REMEMBER_MAX_NODES
  )
    return null;
  const names = [...g.names, x];
  const params: string[] = [];
  for (let i = 0; i < g.d; i++) {
    const raw = attempt(FUEL_NF, () => lower(ann(g, i).T, LD(g)));
    if (!raw || size(raw, REMEMBER_MAX_NODES) > REMEMBER_MAX_NODES) return null;
    params.push(
      quantText(g, i) + names[i] + ": " + show(raw, names, g.own.file),
    );
  }
  const goalRaw = attempt(FUEL_NF, () => lower(g.ty, LD(g)));
  if (!goalRaw || size(goalRaw, REMEMBER_MAX_NODES) > REMEMBER_MAX_NODES)
    return null;
  const ts = sh(g, gen.t),
    Ts = sh(g, gen.T);
  const qx = isData(g, B.term_higher(gen.T, g.env)) ? "+" : "";
  return {
    params: [
      ...params,
      qx + x + ": " + Ts,
      "+" + hx + ": {" + x + " == " + ts + " : " + Ts + "}",
    ],
    args: [...g.names, ts, "{==}"],
    goal: show(goalRaw, names, g.own.file),
    pre,
  };
};
const tryHelperPlan = (
  g: Goal,
  plan: LiftPlan,
  tpl: { params: string[]; args: string[] },
): { hk: string; name: string; head: string; call: string } | string => {
  const params = [...tpl.params, ...plan.params],
    args = [...tpl.args, ...plan.args];
  const name = helperName(g.own);
  const head =
    "def " +
    name +
    "(\n  " +
    params.join(",\n  ") +
    ") ->\n  " +
    plan.goal +
    ":";
  const hk = addTemp(head, g.own);
  if (!hk)
    return (
      "the helper does not parse: " + clip(head.split("\n").join(" "), 300)
    );
  const se = stmtErr(hk);
  const call = plan.pre + name + "(" + args.join(", ") + ")";
  if (se || !tryText(g, call)) {
    const why = se
      ? "its statement does not check: " + firstLine(se)
      : "the call does not check: " + firstLine(lastErr);
    dropTemp(hk);
    return why;
  }
  return { hk, name, head, call };
};
const buildGenPlans = (
  g: Goal,
  gen: { t: Term; T: Term },
  x: string,
  hx: string,
  first: string[],
  later: string[],
  argsFirst: string[],
  argsLater: string[],
  movedIdx: Set<number>,
  goal: { s: string; moved: boolean } | null,
): (() => LiftPlan | null)[] => {
  const twice = [...varsOf(gen.t, new Set())]
    .filter((v) => ann(g, v)?.q.$ === "Lone")
    .map((v) => g.names[v]);
  const pre = twice.map((v) => "+" + v + " = " + v + "; ").join("");
  const depBad =
    !goal ||
    (!goal.moved && movedIdx.size === 0) ||
    Array.from({ length: g.d }, (_, i) => i).some(
      (i) =>
        !movedIdx.has(i) &&
        [...varsOf(lower(ann(g, i).T, i), new Set())].some((v) =>
          movedIdx.has(v),
        ),
    ) ||
    [...varsOf(gen.t, new Set()), ...varsOf(gen.T, new Set())].some((v) =>
      movedIdx.has(v),
    );
  const plans: (() => LiftPlan | null)[] = [];
  if (!depBad && goal) {
    const ts = sh(g, gen.t),
      Ts = sh(g, gen.T);
    const qx = isData(g, B.term_higher(gen.T, g.env)) ? "+" : "";
    plans.push(() => ({
      params: [
        ...first,
        qx + x + ": " + Ts,
        "+" + hx + ": {" + x + " == " + ts + " : " + Ts + "}",
        ...later,
      ],
      args: [...argsFirst, ts, "{==}", ...argsLater],
      goal: goal.s,
      pre,
    }));
  }
  plans.push(() => rememberPlan(g, gen, x, hx, pre));
  return plans;
};
const buildLiftPlans = (
  g: Goal,
  gen: { t: Term; T: Term } | null,
  fact: Fact | undefined,
  x: string,
  hx: string,
  hname: string,
): (() => LiftPlan | null)[] => {
  const names = [...g.names, x],
    th = gen ? H(gen.t) : 0,
    xv = B.Var(x, g.d);
  const gen1 = (h: Term): { s: string; moved: boolean } | null => {
    const d = LD(g),
      raw = attempt(FUEL_NF, () => lower(h, d));
    if (!raw) return null;
    if (!gen) return { s: show(raw, names, g.own.file), moved: false };
    const base = [raw, nf(h, d, true), nf(h, d)].find(
      (m) => m && contains(m, th),
    );
    return base
      ? { s: show(replace(base, th, xv), names, g.own.file), moved: true }
      : { s: show(raw, names, g.own.file), moved: false };
  };
  const first: string[] = [],
    later: string[] = [],
    argsFirst: string[] = [],
    argsLater: string[] = [],
    movedIdx = new Set<number>();
  let ok = true;
  for (let i = 0; i < g.d; i++) {
    const r = gen1(ann(g, i).T);
    if (!r) {
      ok = false;
      break;
    }
    const p = quantText(g, i) + names[i] + ": " + r.s;
    if (r.moved) {
      movedIdx.add(i);
      later.push(p);
      argsLater.push(names[i]);
    } else {
      first.push(p);
      argsFirst.push(names[i]);
    }
  }
  const goal = ok ? gen1(g.ty) : null;
  if (gen)
    return buildGenPlans(
      g,
      gen,
      x,
      hx,
      first,
      later,
      argsFirst,
      argsLater,
      movedIdx,
      goal,
    );
  if (!goal) return [];
  if (!fact)
    return [() => ({ params: first, args: argsFirst, goal: goal.s, pre: "" })];
  const twice = g.names.filter(
    (v, i) =>
      ann(g, i)?.q.$ === "Lone" &&
      new RegExp("(?<![\\w.])" + v + "(?![\\w])").test(fact.pf),
  );
  return [
    () => ({
      params: [...first, hname + ": " + sh(g, fact.T)],
      args: [...argsFirst, fact.pf],
      goal: goal.s,
      pre: twice.map((v) => "+" + v + " = " + v + "; ").join(""),
    }),
  ];
};
// fact: a derived fact of a sum type (an Or from the induction hypothesis) becomes a parameter, so the
// helper can split it: case analysis on a computed proof, as a generalized call is case analysis on a value
const liftAlt = (
  n: GNode,
  gen: { t: Term; T: Term } | null,
  fact?: Fact,
): Alt | null => {
  const g = n.g;
  const note = fact
    ? "a helper over the context and " + clip(fact.pf, 80) + ", to split it"
    : gen
      ? "a helper over the context, " + sh(g, gen.t) + " generalized"
      : "a helper over the context (its parameters can be split)";
  const a = mkAlt(
    n,
    fact ? "lift:case" : gen ? "lift:gen" : "lift",
    null,
    fact ? 2.5 : gen ? 3.5 : 3,
    (ps) => ps[0],
    note,
  );
  a.open = () => {
    if (S.helpers >= MAX_HELPERS) {
      a.why = "the helper cap (" + MAX_HELPERS + ")";
      return null;
    }
    const tpl = templatePrefix(g);
    if (!tpl) {
      a.why = "a ~ parameter's type does not print";
      return null;
    }
    const used = new Set([
      ...g.names,
      ...(g.own.consts ?? []).map((c) => c.name),
    ]);
    const x = gen ? fresh(g, "x", used) : "",
      hx = gen ? fresh(g, "h" + x, used) : "",
      hname = fact ? fresh(g, "h", used) : "";
    let lastWhy = "the lift could not build a helper";
    for (const mkPlan of buildLiftPlans(g, gen, fact, x, hx, hname)) {
      const plan = mkPlan();
      if (!plan) continue;
      const res = tryHelperPlan(g, plan, tpl);
      if (typeof res === "string") {
        lastWhy = res;
        continue;
      }
      S.helpers++;
      a.build = (ps) => ({
        t: "def",
        name: res.name,
        head: res.head,
        body: ps[0],
        call: res.call,
      });
      const rg = rootGoal(owner(res.hk, g.own.level + 1, g.own.root));
      if (rg) rg.prefer = fact ? hname : gen ? x : undefined;
      const kid = rg && mkNode(rg, a, 0, 0);
      return kid ? [kid] : null;
    }
    a.why = lastWhy;
    return null;
  };
  return a;
};

// ---- evidence: what a data def must satisfy (laws that name it, --spec examples), on small inputs ----
type Inst = { law: string; vals: (Term | null)[] } | { ex: number };
type Example = { call: string; expect: string; a: Term; b: Term };
const MAX_VALS = 6,
  MAX_INSTS = 48,
  MAX_LEAVES = 14,
  MAX_COMBOS = 4000;
const valuesOf = (A: Term, depth: number, nest = 0, nats = 4): Term[] => {
  const w = nest > 8 ? null : wnf(A);
  if (!w) return [];
  if (w.$ === "Typ") return [B.ADT("Bool", [], undefined, [])];
  if (w.$ !== "ADT") return [];
  if (/(^|[.:])Nat$/.test(w.k))
    return Array.from({ length: nats }, (_, v) => B.Lit("Nat", v));
  if (/(^|[.:])U32$/.test(w.k)) return [0, 1, 2].map((v) => B.Lit("U32", v));
  const adt = attempt(FUEL_NF, () =>
    B.book_adt(BK.book, w, B.ctx_nil(), undefined),
  );
  if (!adt || adt.c.length === 0) return [];
  const out: Term[] = [];
  for (const ctr of [...adt.c].sort((a: Term, b: Term) => a.n - b.n)) {
    if (out.length >= MAX_VALS) break;
    if (ctr.n > 0 && depth <= 0) continue;
    const tel = attempt(FUEL_NF, () =>
      B.tele_fill(BK.book, ctr.T, w.x, B.ctx_nil(), undefined),
    );
    if (!tel) continue;
    let rows: { xs: Term[]; cur: Term }[] = [{ xs: [], cur: tel }];
    for (let f = 0; f < ctr.n && rows.length; f++) {
      const next: { xs: Term[]; cur: Term }[] = [];
      for (const r of rows) {
        const c = attempt(FUEL_NF, () =>
          B.tele_head(BK.book, r.cur, B.ctx_nil(), undefined),
        );
        if (!c) continue;
        const fw = wnf(c.A);
        for (const v of valuesOf(
          c.A,
          fw?.$ === "ADT" && fw.k === w.k ? depth - 1 : depth,
          nest + 1,
        ).slice(0, f === 0 ? 3 : 2)) {
          if (next.length >= MAX_VALS) break;
          next.push({ xs: [...r.xs, v], cur: c.B(B.term_higher(v, null)) });
        }
      }
      rows = next;
    }
    for (const r of rows)
      if (out.length < MAX_VALS && r.xs.length === ctr.n)
        out.push(B.Ctr(ctr.k, r.xs));
  }
  return out;
};
const refsOf = (T: Term): Set<string> => {
  const out = new Set<string>();
  const t = attempt(FUEL_NF, () => lower(T, 0));
  if (t)
    some(t, (x) => {
      if (x.$ === "Ref") out.add(x.k);
      else if (x.$ === "App") {
        const f = B.term_unapply(x)[0];
        if (f.$ === "Ref") out.add(f.k);
      }
      return false;
    });
  return out;
};
const lawsOf = (k: string): string[] =>
  Object.keys(BK.raw).filter(
    (l) =>
      l !== k &&
      BK.raw[l]?.$ === "Def" &&
      !l.includes("~") &&
      !BK.raw[l].b &&
      refsOf(BK.raw[l].T).has(k) &&
      isLemmaType(l),
  );
const lawTerms = new Map<string, Term>();
const instancesOf = (l: string): Inst[] => {
  let rows: { vals: (Term | null)[]; t: Term }[] = [
    { vals: [], t: BK.raw[l].T },
  ];
  for (let i = 0; i < 12; i++) {
    const next: typeof rows = [];
    let done = false;
    for (const r of rows) {
      const s = asAll(r.t);
      if (!s) {
        done = true;
        next.push(r);
        continue;
      }
      if (isProp(s.A)) {
        next.push({ vals: [...r.vals, null], t: s.B(B.Var("h", FRESH + i)) });
        continue;
      }
      for (const v of valuesOf(s.A, 2))
        if (next.length < MAX_INSTS)
          next.push({ vals: [...r.vals, v], t: s.B(B.term_higher(v, null)) });
    }
    rows = next;
    if (done || rows.length === 0) break;
  }
  return rows.map((r) => ({ law: l, vals: r.vals }));
};
// do two closed terms evaluate to the same value? true, false, or null (stuck, a hole, out of fuel)
const sameValue = (a: Term, b: Term, depth = 0): boolean | null => {
  let x = wnf(a),
    y = wnf(b);
  if (!x || !y || x.$ === "Hol" || y.$ === "Hol") return null;
  if (
    depth === 0 &&
    attempt(FUEL_NF, () => B.term_compare("EQ", BK.book, a, b, 0)) === true &&
    !hasHole(a) &&
    !hasHole(b)
  )
    return true;
  if (depth > 24) return null;
  if (x.$ === "Lit" && y.$ === "Lit") return x.k === y.k ? x.v === y.v : null;
  if (x.$ === "Lit") x = B.lit_step(x);
  if (y.$ === "Lit") y = B.lit_step(y);
  if (x.$ !== "Ctr" || y.$ !== "Ctr") return null;
  if (x.k !== y.k || x.x.length !== y.x.length) return false;
  let all: boolean | null = true;
  for (let i = 0; i < x.x.length; i++) {
    const r = sameValue(x.x[i], y.x[i], depth + 1);
    if (r === false) return false;
    if (r === null) all = null;
  }
  return all;
};
const hasHole = (t: Term): boolean =>
  attempt(FUEL_NF, () =>
    some(lowerB(t, 0, { n: 4000 }, true), (x) => x.$ === "Hol"),
  ) !== false;
const every = (rs: (boolean | null)[]): boolean | null =>
  rs.some((r) => r === false)
    ? false
    : rs.length && rs.every((r) => r === true)
      ? true
      : null;
// sample: a data binder is decided at a few small values of its type. Without it, false is a
// refutation: a value made for a binder of an indexed type need not be one of that instance
const decide = (t: Term, depth: number, sample = true): boolean | null => {
  const c = depth > 6 ? null : wnf(t);
  if (!c) return null;
  if (c.$ === "Eql") return sameValue(c.a, c.b);
  if (c.$ === "All") {
    if (isProp(c.A)) {
      const p = decide(c.A, depth + 1, sample);
      return p === true
        ? decide(c.B(B.Var("h", FRESH + 400 + depth)), depth + 1, sample)
        : null;
    }
    return sample
      ? every(
          valuesOf(c.A, 2)
            .slice(0, 4)
            .map((x) => decide(c.B(B.term_higher(x, null)), depth + 1)),
        )
      : null;
  }
  const adt =
    c.$ === "ADT"
      ? attempt(FUEL_NF, () => B.book_adt(BK.book, c, B.ctx_nil(), undefined))
      : null;
  if (adt?.c.length !== 1 || adt.c[0].n === 0) return null;
  const parts: (boolean | null)[] = [];
  let cur = attempt(FUEL_NF, () =>
    B.tele_fill(BK.book, adt.c[0].T, c.x, B.ctx_nil(), undefined),
  );
  for (let f = 0; cur && f < adt.c[0].n; f++) {
    const h = attempt(FUEL_NF, () =>
      B.tele_head(BK.book, cur, B.ctx_nil(), undefined),
    );
    if (!h) return null;
    parts.push(decide(h.A, depth + 1, sample));
    cur = h.B(B.Var("p", FRESH + 500 + depth * 8 + f));
  }
  return every(parts);
};
// sound small-instance refutation: every sampled value and premise proof is checked by Bend in the empty
// context, so a constructor clash or Empty target is a sound refutation (no proof exists)
const REFUTE_MS = 150,
  REFUTE_CHECKS = 24;
type RefuteCtx = { lhs: Term; until: number; checks: number };
const checksClosed = (rc: RefuteCtx, vH: Term, A: Term): boolean =>
  attempt(20000, () => {
    B.term_check(BK.book, rc.lhs, vH, B.None(), A, B.ctx_nil(), 0);
    return true;
  }) === true;
const proveClosed = (rc: RefuteCtx, P: Term, depth: number): Term | null => {
  if (depth > 3 || performance.now() > rc.until) return null;
  const w = wnf(P);
  if (!w) return null;
  if (w.$ === "Eql") return sameValue(w.a, w.b) === true ? B.Rfl() : null;
  const adt =
    w.$ === "ADT"
      ? attempt(FUEL_NF, () => B.book_adt(BK.book, w, B.ctx_nil(), undefined))
      : null;
  if (!adt || adt.c.length !== 1 || adt.c[0].n > 3) return null;
  let cur = attempt(FUEL_NF, () =>
    B.tele_fill(BK.book, adt.c[0].T, w.x, B.ctx_nil(), undefined),
  );
  const fs: Term[] = [];
  for (let f = 0; cur && f < adt.c[0].n; f++) {
    const h = attempt(FUEL_NF, () =>
      B.tele_head(BK.book, cur, B.ctx_nil(), undefined),
    );
    const pf = h && proveClosed(rc, h.A, depth + 1);
    if (!h || !pf) return null;
    fs.push(pf);
    cur = h.B(pf);
  }
  return fs.length === adt.c[0].n ? B.Ctr(adt.c[0].k, fs) : null;
};
const refuteSingleCtr = (
  rc: RefuteCtx,
  c: Term,
  ctr: Term,
  depth: number,
  args: string[],
): string | null => {
  let cur = attempt(FUEL_NF, () =>
    B.tele_fill(BK.book, ctr.T, c.x, B.ctx_nil(), undefined),
  );
  for (let f = 0; cur && f < ctr.n; f++) {
    const h = attempt(FUEL_NF, () =>
      B.tele_head(BK.book, cur, B.ctx_nil(), undefined),
    );
    if (!h) return null;
    const hit = refuteWalk(rc, h.A, depth + 1, args);
    if (hit !== null) return hit;
    cur = h.B(B.Var("p", FRESH + 500 + depth * 8 + f));
  }
  return null;
};
const refuteSumCtr = (
  rc: RefuteCtx,
  c: Term,
  ctrs: Term[],
  depth: number,
  args: string[],
): string | null => {
  for (const ctr of ctrs) {
    if (ctr.n === 0) return null;
    const tel = attempt(FUEL_NF, () =>
      B.tele_fill(BK.book, ctr.T, c.x, B.ctx_nil(), undefined),
    );
    const h =
      tel &&
      attempt(FUEL_NF, () => B.tele_head(BK.book, tel, B.ctx_nil(), undefined));
    if (!h || refuteWalk(rc, h.A, depth + 1, args) === null) return null;
  }
  return args.join(", ");
};
const refuteAdt = (
  rc: RefuteCtx,
  c: Term,
  depth: number,
  args: string[],
): string | null => {
  const adt = attempt(FUEL_NF, () =>
    B.book_adt(BK.book, c, B.ctx_nil(), undefined),
  );
  if (!adt) return null;
  if (adt.c.length === 0) {
    rc.checks--;
    return args.join(", ");
  }
  if (adt.c.length === 1 && adt.c[0].n > 0)
    return refuteSingleCtr(rc, c, adt.c[0], depth, args);
  if (adt.c.length >= 2 && adt.c.length <= 4)
    return refuteSumCtr(rc, c, adt.c, depth, args);
  return null;
};
const refuteWalk = (
  rc: RefuteCtx,
  t: Term,
  depth: number,
  args: string[],
): string | null => {
  if (depth > 6 || rc.checks <= 0 || performance.now() > rc.until) return null;
  const c = wnf(t);
  if (!c) return null;
  if (c.$ === "Eql") {
    rc.checks--;
    return sameValue(c.a, c.b) === false ? args.join(", ") : null;
  }
  if (c.$ === "ADT") return refuteAdt(rc, c, depth, args);
  if (c.$ !== "All") return null;
  if (isProp(c.A)) {
    const pf = proveClosed(rc, c.A, 0);
    return pf && checksClosed(rc, pf, c.A)
      ? refuteWalk(rc, c.B(pf), depth + 1, [...args, "_"])
      : null;
  }
  for (const v of valuesOf(c.A, 2, 0, 3).slice(0, 4)) {
    if (rc.checks <= 0 || performance.now() > rc.until) break;
    const vH = B.term_higher(v, null);
    if (!checksClosed(rc, vH, c.A)) continue;
    const hit = refuteWalk(rc, c.B(vH), depth + 1, [...args, B.term_show(v)]);
    if (hit !== null) return hit;
  }
  return null;
};
// returns a counterexample string ("" if closed) when Bend computes a def's statement false, else null
const refuted = (k: string): string | null => {
  const def = BK.raw[k];
  if (!def || (def.x ?? 0) > 0) return null;
  const L = attempt(FUEL_NF, () => lower0(def.T, 0));
  if (L === undefined) return null;
  const rc: RefuteCtx = {
    lhs: { t: B.Ref(k), n: 0, def: k, qs: [], u: false },
    until: performance.now() + REFUTE_MS,
    checks: REFUTE_CHECKS,
  };
  return (
    attempt(FUEL_CHECK, () => refuteWalk(rc, B.term_higher(L, null), 0, [])) ??
    null
  );
};
let examples: Example[] = [];
const holds = (n: Inst): boolean | null =>
  withFuel(FUEL_NFS * 8, () => {
    try {
      if ("ex" in n) {
        const e = examples[n.ex];
        return sameValue(B.term_higher(e.a, null), B.term_higher(e.b, null));
      }
      const L = lawTerms.get(n.law);
      if (!L) return null;
      let t = B.term_higher(L, null);
      for (let i = 0; i < n.vals.length; i++) {
        const s = asAll(t);
        if (!s) return null;
        if (n.vals[i] === null) {
          const p = wnf(s.A);
          if (p?.$ !== "Eql" || sameValue(p.a, p.b) !== true) return null;
          t = s.B(B.Var("h", FRESH + i));
        } else t = s.B(B.term_higher(n.vals[i], null));
      }
      return decide(t, 0);
    } catch (e) {
      if (e === TIMEOUT) throw e;
      return null;
    }
  });
const instLabel = (n: Inst): string =>
  "ex" in n
    ? examples[n.ex].call + " == " + examples[n.ex].expect
    : shortOf(n.law) +
      "(" +
      n.vals.map((v) => (v ? B.term_show(v) : "_")).join(", ") +
      ")";
const parseExamples = (
  k: string,
  spec: { examples: { call: string; expect: string }[] } | undefined,
): Example[] | string => {
  const out: Example[] = [];
  const g0 = {
    own: owner(k),
    names: [] as string[],
    env: null,
  } as unknown as Goal;
  for (const e of spec?.examples ?? []) {
    try {
      const a = B.term_lower(parseAt(g0, e.call).tm),
        b = B.term_lower(parseAt(g0, e.expect).tm);
      out.push({ call: e.call, expect: e.expect, a, b });
    } catch (x) {
      return (
        "a --spec example does not parse: " +
        e.call +
        " == " +
        e.expect +
        "\n" +
        errText(x)
      );
    }
  }
  return out;
};
const installed = new Map<string, Term>();
const resetNf = (k: string) => {
  forget(k);
  BK.nfs.clear();
  nfObj = new WeakMap();
  patMemo = new WeakMap();
  nfHeld = 0;
  shareConsts();
};
const install = (k: string, v: Term) => {
  if (!installed.has(k)) installed.set(k, BK.raw[k]);
  BK.raw[k] = { ...installed.get(k), v };
  resetNf(k);
};
const uninstall = (k: string) => {
  const d = installed.get(k);
  if (!d) return;
  BK.raw[k] = d;
  installed.delete(k);
  resetNf(k);
};

// ---- synthesis: shapes (no match, a match on a parameter, and a match on its recursive field) times
// leaves per arm (small terms Bend types at the arm: variables, constructors, calls, the recursive call,
// whose descent Bend judges at the arm's own lhs). Each leaf is first tried alone, the other arms ?TODO:
// evidence that fails there fails for every completion, so the leaf goes. The rest combine, simplest
// first, until one passes every decided instance ----
type Shape = { label: string; arms: Goal[]; pf: (leaves: string[]) => Pf };
const shapesOf = (k: string, root: Goal): Shape[] => {
  const out: Shape[] = [];
  const all = introAll(root);
  if (all)
    out.push({
      label: "no match",
      arms: [all.g],
      pf: (ls) => ({ t: "intro", xs: all.xs, k: tm(ls[0]) }),
    });
  for (let j = 0; j < root.pend; j++) {
    const sp = split(root, j);
    if (!sp || sp.arms.length > 6) continue;
    const leaves = sp.arms.map((a) => introAll(a.g));
    if (leaves.some((l) => !l)) continue;
    out.push({
      label: "match " + sp.x,
      arms: leaves.map((l) => l!.g),
      pf: (ls) => ({
        t: "mt",
        pre: sp.pre,
        x: sp.x,
        arms: sp.arms.map((a, i) => ({
          ...a,
          k: { t: "intro", xs: leaves[i]!.xs, k: tm(ls[i]) },
        })),
      }),
    });
    // in each arm with a field of the scrutinee's own type (its recursion), that field matched too
    const scrT = (() => {
      let t = root.ty;
      for (let i = 0; i < j; i++) {
        const s = asAll(t);
        if (!s) return 0;
        t = s.B(B.Var("_", FRESH + i));
      }
      const s = asAll(t);
      return s ? (attempt(FUEL_NF, () => H(lower(s.A, 0))) ?? 0) : 0;
    })();
    const subs = sp.arms.map((a, ai) => {
      let t = a.g.ty;
      for (let f = 0; f < sp.arms[ai].fields.length; f++) {
        const s = asAll(t);
        if (!s) break;
        if (attempt(FUEL_NF, () => H(lower(s.A, 0))) === scrT) {
          const inner = split(a.g, f);
          if (inner && inner.arms.length <= 4) {
            const ls = inner.arms.map((b) => introAll(b.g));
            if (ls.every(Boolean))
              return { inner, ls: ls as { g: Goal; xs: Bound[] }[] };
          }
        }
        t = s.B(B.Var("_", FRESH + f));
      }
      return null;
    });
    if (!subs.some(Boolean)) continue;
    const arms2: Goal[] = [];
    sp.arms.forEach((a, i) => {
      const s = subs[i];
      if (s) arms2.push(...s.ls.map((l) => l.g));
      else arms2.push(leaves[i]!.g);
    });
    out.push({
      label: "match " + sp.x + ", then its recursive field",
      arms: arms2,
      pf: (ls) => {
        let at = 0;
        return {
          t: "mt",
          pre: sp.pre,
          x: sp.x,
          arms: sp.arms.map((a, i): Arm => {
            const s = subs[i];
            if (!s)
              return {
                ...a,
                k: { t: "intro", xs: leaves[i]!.xs, k: tm(ls[at++]) },
              };
            return {
              ...a,
              k: {
                t: "mt",
                pre: s.inner.pre,
                x: s.inner.x,
                arms: s.inner.arms.map((b, bi) => ({
                  ...b,
                  k: { t: "intro", xs: s.ls[bi].xs, k: tm(ls[at++]) },
                })),
              },
            };
          }),
        };
      },
    });
  }
  return out;
};
const callsByResult = (head: string, k: string): string[] => {
  const ord = BK.order.get(k) ?? Infinity;
  const out: string[] = [];
  for (const f of BK.book.order) {
    if (out.length >= 12) break;
    const t = BK.raw[f];
    if (
      f === k ||
      t?.$ !== "Def" ||
      t.n < 1 ||
      t.n > 3 ||
      (BK.order.get(f) ?? Infinity) >= ord ||
      f.includes("~") ||
      (t.v === null && !t.b) ||
      t.i
    )
      continue;
    const o = attempt(20000, () => openMeta(t.T, t.n));
    const c = o && attempt(20000, () => lower(o.concl, t.n));
    if (c && headKey(c) === head && !isLemmaType(f)) out.push(f);
  }
  return out.reverse();
};
// small terms that check at g, one per normal form, ranked: variables and constructors, the recursive
// call and constructors around it, the entry's calls, Base's; shorter first
const leavesAt = (g: Goal, k: string): string[] => {
  // the target is opaque here: leaves are told apart by their normal forms, never through a candidate body
  uninstall(k);
  const found: { s: string; rank: number }[] = [],
    seen = new Set<string>(),
    values = new Set<number>();
  const add = (s: string, rank: number) => {
    if (seen.has(s) || found.length >= MAX_LEAVES * 4 || late()) return;
    seen.add(s);
    if (!tryText(g, s)) {
      if (process.env.BEND_SYNTH_TRACE && rank === 1)
        console.error("[leaf] " + s + " rejected: " + firstLine(lastErr));
      return;
    }
    const v = attempt(FUEL_NF, () => {
      const t = parseAt(g, s).tm;
      return H(nf(t, LD(g)) ?? lower(t, LD(g)));
    });
    if (v !== undefined && values.has(v)) return;
    if (v !== undefined) values.add(v);
    found.push({ s, rank });
  };
  const vars = g.names.filter(
    (x, i) =>
      x !== "_" && ann(g, i)?.q.$ !== "None" && g.names.indexOf(x, i + 1) < 0,
  );
  const w = wnf(g.ty);
  const adt =
    w?.$ === "ADT"
      ? attempt(FUEL_NF, () => B.book_adt(g.book, w, g.ctx, g.own.k))
      : null;
  const ctrs: { name: string; n: number }[] = (adt?.c ?? []).map((c: Term) => ({
    name: B.name_show(g.own.file, c.k),
    n: c.n,
  }));
  const ctrText = (name: string, args: string[]) =>
    /(^|\.)Succ$/.test(name) && args.length === 1
      ? "1n+" + args[0]
      : name + "{" + args.join(", ") + "}";
  const atoms = [
    ...(w?.$ === "ADT" && /(^|[.:])Nat$/.test(w.k) ? ["0n"] : []),
    ...vars,
    ...ctrs.filter((c) => c.n === 0).map((c) => c.name + "{}"),
  ];
  const combos = (m: number): string[][] =>
    m === 0 ? [[]] : combos(m - 1).flatMap((c) => atoms.map((a) => [...c, a]));
  atoms.forEach((a) => add(a, 0));
  for (const c of ctrs.filter((c) => c.n > 0 && c.n <= 2))
    for (const args of combos(c.n).slice(0, 32)) add(ctrText(c.name, args), 0);
  const head = attempt(FUEL_NF, () => headKey(lower(g.ty, LD(g))));
  for (const f of [k, ...callsByResult(head ?? "", k)]) {
    const n = BK.raw[f]?.n ?? 0;
    if (n < 1 || n > 3) continue;
    const name = B.name_show(g.own.file, f),
      rank = f === k ? 1 : BK.raw[f].b ? 3 : 2;
    for (const args of combos(n).slice(0, 27)) {
      const call = name + "(" + args.join(", ") + ")";
      add(call, rank);
      if (found.some((x) => x.s === call))
        for (const c of ctrs.filter((c) => c.n === 1))
          add(ctrText(c.name, [call]), rank);
      // one more step: a call whose argument is a call (f(g(x))), only for the ranked-first callees
      if (rank <= 2)
        for (const c2 of found
          .filter((x) => x.rank === 1 && x.s !== call)
          .slice(0, 2))
          add(name + "(" + [c2.s, ...args.slice(1)].join(", ") + ")", rank + 1);
    }
  }
  return found
    .sort((a, b) => a.rank - b.rank || a.s.length - b.s.length)
    .slice(0, MAX_LEAVES)
    .map((x) => x.s);
};
function* combosOf(sizes: number[], max: number): Generator<number[]> {
  let made = 0;
  const total = sizes.reduce((s, n) => s + n - 1, 0);
  for (let sum = 0; sum <= total; sum++) {
    const go = function* (
      i: number,
      left: number,
      acc: number[],
    ): Generator<number[]> {
      if (i === sizes.length) {
        if (left === 0) yield acc;
        return;
      }
      for (let r = 0; r <= Math.min(left, sizes[i] - 1); r++)
        yield* go(i + 1, left - r, [...acc, r]);
    };
    for (const c of go(0, sum, [])) {
      if (made++ >= max) return;
      yield c;
    }
  }
}
// a body for k under evidence: false if one decided instance fails, true if none fails and one holds
const judge = (
  k: string,
  body: string,
  insts: Inst[],
  holesOk: boolean,
): { v: Term; res: (boolean | null)[] } | null => {
  const r = attempt(FUEL_CHECK * 4, () => checkDef(k, body));
  if (!r || (!holesOk && r.holes.length)) return null;
  install(k, r.v);
  const res: (boolean | null)[] = [];
  for (const n of insts) {
    const x = holds(n);
    res.push(x);
    if (x === false) break;
  }
  if (process.env.BEND_SYNTH_TRACE)
    console.error(
      "[judge] " +
        body
          .trim()
          .split(/\n/)
          .map((l) => l.trim())
          .join(" ; ") +
        "  =>  " +
        res.map((x) => (x === null ? "?" : x ? "+" : "-")).join(""),
    );
  return { v: r.v, res };
};
type SynthState = {
  tried: number;
  pruned: number;
  shape: string;
  arms: { goal: Goal; leaves: string[] }[];
  found?: Report;
};
// resumable: yields "time" when the slice ends mid-step (the step runs again), "tick" between steps
function* synthesize(
  k: string,
  own: Owner,
  ds: Src,
  insts: Inst[],
  laws: string[],
  st: SynthState,
  sketches: () => Shape[],
): Generator<"time" | "tick", Report> {
  const step = function* <T>(f: () => T): Generator<"time", T> {
    for (;;) {
      try {
        return f();
      } catch (e) {
        if (e !== TIMEOUT) throw e;
        yield "time";
      }
    }
  };
  const root = yield* step(() => rootGoal(own));
  if (!root)
    return {
      status: "error",
      text:
        "# " +
        own.short +
        ": Bend gives no goal for its body (a template? write the ?TODO inside its body)",
    };
  const shapes = yield* step(() => shapesOf(k, root));
  const queue = [...shapes];
  const lawsText =
    laws.map(shortOf).join(", ") +
    (examples.length
      ? (laws.length ? " and " : "") + examples.length + " example(s)"
      : "");
  while (queue.length || sketches().length) {
    const sh = sketches().length ? sketches().shift()! : queue.shift()!;
    st.shape = sh.label;
    const leaves: string[][] = [];
    for (const g of sh.arms) leaves.push(yield* step(() => leavesAt(g, k)));
    st.arms = sh.arms.map((goal, i) => ({ goal, leaves: leaves[i] }));
    if (leaves.some((l) => l.length === 0)) continue;
    // each leaf alone, the other arms ?TODO: what fails there fails for every completion
    if (sh.arms.length > 1)
      for (let i = 0; i < sh.arms.length; i++) {
        const keep: string[] = [];
        for (const leaf of leaves[i]) {
          const body = bodyText(
            sh.pf(leaves.map((_, j) => (j === i ? leaf : "?TODO"))),
          );
          const j = yield* step(() => judge(k, body, insts, true));
          if (!j || !j.res.includes(false)) keep.push(leaf);
          else st.pruned++;
          yield "tick";
        }
        leaves[i] = keep;
        st.arms[i].leaves = keep;
        if (keep.length === 0) break;
      }
    if (leaves.some((l) => l.length === 0)) continue;
    for (const pick of combosOf(
      leaves.map((l) => l.length),
      MAX_COMBOS,
    )) {
      st.tried++;
      const body = bodyText(sh.pf(pick.map((r, i) => leaves[i][r])));
      const j = yield* step(() => judge(k, body, insts, false));
      yield "tick";
      if (
        !j ||
        j.res.some((r) => r === false) ||
        !j.res.some((r) => r === true)
      )
        continue;
      const n = j.res.filter((r) => r === true).length;
      const open = yield* step(() =>
        undecided(k, j.v, sh, leaves, pick, insts),
      );
      uninstall(k);
      const notes = open.map(
        (o) =>
          "# the evidence does not decide arm " +
          o.arm +
          ": " +
          o.alt +
          " also passes it",
      );
      const head =
        "# " +
        own.short +
        ": SYNTHESIZED (" +
        st.tried +
        " bodies tried, " +
        st.pruned +
        " leaves refuted early): Bend accepts it, and it passes " +
        n +
        " decided instances of " +
        lawsText +
        ". Evidence, not a proof" +
        (laws.length ? ": prove the laws next" : "");
      if (open.length === sh.arms.length && sh.arms.length > 0) {
        return {
          status: "partial",
          stop: "ambiguous",
          text:
            "# " +
            own.short +
            ": the evidence (" +
            lawsText +
            ") does not pin a body down: this passes it, and so do bodies that answer differently (" +
            open.map((o) => o.alt).join("; ") +
            "). Add an example or a law.\n" +
            body,
          body,
        };
      }
      const tidy = yield* step(() =>
        trimPlus((x) => checkErr(k, x) === null, body),
      );
      return {
        status: "synthesized",
        text:
          head + "\n" + tidy + (notes.length ? "\n" + notes.join("\n") : ""),
        body: tidy,
        edit: editOf(ds, [], tidy),
      };
    }
  }
  uninstall(k);
  const armText = st.arms
    .map(
      (a, i) =>
        "# arm " +
        (i + 1) +
        " (" +
        (a.goal.path || "/") +
        "): " +
        a.leaves.length +
        " leaves survive the evidence" +
        (a.leaves.length ? ": " + a.leaves.slice(0, 5).join(" | ") : "") +
        "\n" +
        goalLines(a.goal),
    )
    .join("\n");
  return {
    status: "open",
    stop: "exhausted:steps",
    text:
      "# " +
      own.short +
      ": no body of the shapes tried passes " +
      lawsText +
      " (" +
      st.tried +
      " tried, " +
      st.pruned +
      " leaves refuted early). The last shape (" +
      st.shape +
      "):\n" +
      armText,
  };
}
const undecided = (
  k: string,
  v: Term,
  sh: Shape,
  leaves: string[][],
  pick: number[],
  insts: Inst[],
): { arm: string; alt: string }[] => {
  const inputs = inputsOf(k);
  const answers = (): (number | undefined)[] =>
    inputs.map((xs) => {
      const call = xs.reduce(
        (f: Term, x: Term) => B.App(f, B.term_higher(x, null)),
        B.Ref(k),
      );
      const r = nf(call, 0, false, 200000);
      return r ? H(r) : undefined;
    });
  install(k, v);
  const mine = answers();
  const out: { arm: string; alt: string }[] = [];
  for (let i = 0; i < sh.arms.length && !late(); i++) {
    for (let r = 0; r < Math.min(leaves[i].length, 8); r++) {
      if (r === pick[i]) continue;
      const alt = pick.map((p, j) => leaves[j][j === i ? r : p]);
      const j = judge(k, bodyText(sh.pf(alt)), insts, false);
      if (
        !j ||
        j.res.some((x) => x === false) ||
        !j.res.some((x) => x === true)
      )
        continue;
      if (
        answers().some(
          (a, q) => a !== undefined && mine[q] !== undefined && a !== mine[q],
        )
      ) {
        out.push({ arm: sh.arms[i].path || "/", alt: leaves[i][r] });
        break;
      }
    }
  }
  install(k, v);
  return out;
};
const inputsOf = (k: string): Term[][] => {
  let rows: { xs: Term[]; t: Term }[] = [{ xs: [], t: BK.raw[k].T }];
  for (let j = 0; j < BK.raw[k].n; j++) {
    const next: typeof rows = [];
    for (const r of rows) {
      const s = asAll(r.t);
      if (!s) continue;
      for (const x of valuesOf(s.A, 2))
        if (next.length < 16)
          next.push({ xs: [...r.xs, x], t: s.B(B.term_higher(x, null)) });
    }
    rows = next;
  }
  return rows.map((r) => r.xs);
};

// ---- answers ----
// why a search stopped. refuted: Bend computes the statement false at a small instance (no proof
// exists); exhausted: what ran out (time and memory: more may help; nodes and steps: the search's
// caps, every step it can make failed or was cut); ambiguous: the evidence does not pin a program down;
// goals: a goals job lists them. proven, synthesized, nothing and error are their statuses
export type Outcome =
  | "proven"
  | "synthesized"
  | "nothing"
  | "refuted"
  | "exhausted:time"
  | "exhausted:memory"
  | "exhausted:nodes"
  | "exhausted:steps"
  | "ambiguous"
  | "goals"
  | "error";
// edit: what --write does, from replaced by to in file (from "": to appended, a new def); stop: set
// where the status does not say it
export type Report = {
  status:
    | "proven"
    | "synthesized"
    | "partial"
    | "open"
    | "error"
    | "nothing"
    | "running";
  text: string;
  stop?: Outcome;
  body?: string;
  edit?: { file: string; from: string; to: string };
  holes?: number;
  nodes?: number;
  ms?: number;
};
// what ran out, when a search stops before its end (TIMEOUT also stops a search at its memory share)
const ranOut = (): Outcome => (overMem ? "exhausted:memory" : "exhausted:time");
const HONEST =
  "# bend-synth is a helper, not the judge: PROVEN means Bend's checker accepted the text inside it; `bend <file> --check-only` decides.";
const goalLines = (g0: Goal): string => {
  const g = leafOf(g0);
  const ctx: string[] = [];
  for (let i = 0; i < g.d; i++) {
    const a = ann(g, i);
    if (!a) continue;
    ctx.push(
      "#   " +
        B.quant_show(a.q) +
        g.names[i] +
        " : " +
        clip(
          attempt(FUEL_NF, () =>
            show(lower(a.T, i), g.names.slice(0, i), g.own.file),
          ) ?? "?",
          400,
        ),
    );
  }
  return (
    "# goal: " +
    clip(attempt(FUEL_NF, () => sh(g, lower(g.ty, LD(g)))) ?? "?", 2000) +
    (ctx.length ? "\n# context:\n" + ctx.join("\n") : "")
  );
};
const triedLines = (n: GNode, max = 4): string => {
  const live = (n.alts ?? [])
    .filter((a) => !a.dead && a.tag !== "intro")
    .sort((a, b) => a.pn - b.pn)
    .slice(0, max);
  const dead = (n.alts ?? [])
    .filter((a) => a.dead && a.why && a.tag !== "intro")
    .slice(0, 2);
  const needs = (a: Alt) =>
    a.kids
      .filter((k) => !k.pf)
      .slice(0, 2)
      .map(
        (k) =>
          "\n#       needs: " +
          clip(
            attempt(FUEL_NF, () => sh(k.g, lower(k.g.ty, LD(k.g)))) ?? "?",
            200,
          ),
      )
      .join("");
  let s = "";
  if (live.length)
    s +=
      "\n# tried (closest first):\n" +
      live
        .map(
          (a) =>
            "#   " +
            clip(a.note, 240) +
            (a.kids.length
              ? " (" + a.kids.filter((k) => !k.pf).length + " open)" + needs(a)
              : ""),
        )
        .join("\n");
  if (dead.length)
    s +=
      "\n# rejected by Bend:\n" +
      dead
        .map((a) => "#   " + clip(a.note, 160) + "\n#     " + clip(a.why!, 240))
        .join("\n");
  return (
    s ||
    "\n# tried: no step applies (no lemma, fact or rewrite fits; it may need a lemma, a split or a helper)" +
      nearMisses(n)
  );
};
const nearMisses = (n: GNode): string => {
  const t = n.raw ?? attempt(FUEL_NF, () => lower(n.g.ty, LD(n.g)));
  const hk = t && headKey(t);
  if (!hk || !/^(E\|)?(R|C|A):/.test(hk)) return "";
  const ls = (BK.apply.get(hk) ?? [])
    .filter((L) => usableLemma(n.g, L))
    .slice(0, 3);
  return ls.length
    ? "\n# lemmas with the goal's head (compare their arguments):\n" +
        ls
          .map(
            (L) =>
              "#   " +
              B.name_show(n.g.own.file, L.k) +
              " : " +
              clip(
                attempt(FUEL_NF, () => {
                  const o = openMeta(BK.raw[L.k].T, L.n);
                  return o ? show(lower(o.concl, 0), [], n.g.own.file) : "?";
                }) ?? "?",
                240,
              ),
          )
          .join("\n")
    : "";
};
const tagsOf = () =>
  [...S.tags.entries()]
    .sort((a, b) => b[1] - a[1])
    .map(([t]) => t)
    .join(" ");
const secs = (ms: number) => (ms / 1000).toFixed(1) + " s";
type Printed = { head: string; body: string };
const printed = (hs: Extract<Pf, { t: "def" }>[]): Printed[] =>
  hs.map((h) => ({ head: h.head, body: bodyText(h.body) }));
const defsText = (hs: Printed[]) =>
  hs.map((h) => h.head + "\n" + h.body + "\n").join("\n");
const helperBlock = (hs: Printed[], k: string, proven: boolean): string =>
  hs.length
    ? "# helper defs (" +
      (proven ? "proven" : "some open") +
      "): paste them above `def " +
      shortOf(k) +
      "(`\n" +
      defsText(hs) +
      "# the body of " +
      shortOf(k) +
      ":\n"
    : "";
const editOf = (ds: Src, hs: Printed[], body: string) => ({
  file: ds.file,
  from: ds.stub ? "" : ds.header + "\n" + ds.body,
  to: (hs.length ? defsText(hs) + "\n" : "") + ds.header + "\n" + body,
});
const PLUS_LINE = /^[ \t]*\+([A-Za-z_]\w*) = \1[ \t]*\n/gm;
const trimPlus = (checks: (body: string) => boolean, body: string): string => {
  const cuts = [...body.matchAll(PLUS_LINE)]
    .map((m) => ({ at: m.index!, n: m[0].length }))
    .sort((a, b) => b.at - a.at);
  if (!cuts.length) return body;
  // all at once first (one check); one by one only while a check is cheap (a heavy body costs its whole
  // reduction per check)
  const t0 = performance.now();
  const none = cuts.reduce(
    (b, c) => b.slice(0, c.at) + b.slice(c.at + c.n),
    body,
  );
  if (checks(none)) return none;
  if (performance.now() - t0 > 300) return body;
  let cur = body;
  for (const c of cuts.slice(0, 64)) {
    if (late()) break;
    const next = cur.slice(0, c.at) + cur.slice(c.at + c.n);
    if (checks(next)) cur = next;
  }
  return cur;
};
// a proof's helpers and body through Bend's def check once more: what prints is what checks
const finalErr = (k: string, pf: Pf, body: string, cap = FUEL_FINAL): Term => {
  for (const h of helpersOf(pf)) {
    const hk = BK.temps.find((t) => shortOf(t) === h.name);
    const e = hk
      ? checkErr(hk, bodyText(h.body), h.head, cap)
      : "the helper " + h.name + " is gone";
    if (e) return e;
  }
  try {
    const r = withFuel(cap, () => checkDef(k, body));
    return r.holes.length
      ? "the body still has " + r.holes.length + " ?TODO"
      : null;
  } catch (e) {
    return e ?? "error";
  }
};
// finalErr once per book, def and body (a large world makes it the costliest check): a verdict holds at
// any fuel but running out, which a larger cap checks again; the time it took tells a heavy body
let lastCheck: { key: string; cap: number; e: Term; ms: number } | null = null;
const checkedErr = (
  k: string,
  pf: Pf,
  body: string,
  cap = FUEL_FINAL,
): { e: Term; ms: number } => {
  const key = BK.stamp + " " + k + " " + written + " " + body;
  if (
    lastCheck?.key !== key ||
    (lastCheck.e instanceof Stop && lastCheck.cap < cap)
  ) {
    const t0 = performance.now();
    const e = finalErr(k, pf, body, cap);
    lastCheck = { key, cap, e, ms: performance.now() - t0 };
  }
  return lastCheck;
};
const provenText = (k: string, ds: Src, pf: Pf, ms: number): Report =>
  asWritten(() => {
    const name = shortOf(k),
      hs = helpersOf(pf);
    const body0 = bodyText(pf);
    const { e, ms: took } = checkedErr(k, pf, body0);
    const heavy = took > 1000; // a heavy body is not tidied (one check is its whole reduction)
    if (e instanceof Stop)
      return {
        status: "partial",
        stop: e === TIMEOUT ? ranOut() : "exhausted:steps",
        text:
          "# " +
          name +
          ": a proof was found, but the re-check did not finish (" +
          errText(e) +
          "): unverified\n" +
          helperBlock(printed(hs), k, true) +
          body0,
        body: body0,
      };
    if (e)
      return {
        status: "partial",
        stop: "error",
        text:
          "# " +
          name +
          ": a proof was found, but its statement form fails Bend's def check (a bend-synth bug; its λ-form checked):\n" +
          body0 +
          "\n" +
          errText(e),
        body: body0,
      };
    const helpers = hs.map((h) => {
      const hk = BK.temps.find((t) => shortOf(t) === h.name);
      const b = bodyText(h.body);
      return {
        head: h.head,
        body: hk ? trimPlus((x) => checkErr(hk, x, h.head) === null, b) : b,
      };
    });
    const body = heavy
      ? body0
      : trimPlus((x) => checkErr(k, x) === null, body0);
    return {
      status: "proven",
      text:
        "# " +
        name +
        ": PROVEN in " +
        Math.round(ms) +
        " ms [" +
        tagsOf() +
        "]\n" +
        helperBlock(helpers, k, true) +
        body,
      body,
      edit: editOf(ds, helpers, body),
      holes: 0,
    };
  });
// each open hole as a lemma over its whole context (true iff the hole is); the hole becomes its call
const stubOf = (
  g: Goal,
  used: Set<string>,
): { head: string; call: string } | null => {
  const names = g.names;
  if (
    new Set(names).size !== names.length ||
    names.some((x) => !/^[A-Za-z_]\w*$/.test(x))
  )
    return null;
  const pad = [...names, "_"];
  const types = names.map((_, i) =>
    attempt(FUEL_NF, () => lower(ann(g, i).T, LD(g))),
  );
  const goalT = attempt(FUEL_NF, () => lower(g.ty, LD(g)));
  if (
    types.some((x) => x === undefined) ||
    goalT === undefined ||
    hasMeta(goalT)
  )
    return null;
  const params = names.map(
    (x, i) => quantText(g, i) + x + ": " + show(types[i], pad, g.own.file),
  );
  const name = helperName(g.own, ".h", used);
  used.add(name);
  return {
    head:
      "def " +
      name +
      "(\n  " +
      params.join(",\n  ") +
      ") ->\n  " +
      sh(g, goalT) +
      ":",
    call: name + "(" + names.join(", ") + ")",
  };
};
const stubsText = (pf: Pf): string => {
  const used = new Set<string>(),
    out: string[] = [];
  for (const n of holesOf(pf).slice(0, 6)) {
    const st = attempt(FUEL_NF * 4, () => stubOf(leafOf(n.g), used));
    if (st)
      out.push(st.head + "\n  ?TODO\n# (then the hole is: " + st.call + ")");
  }
  return out.length
    ? "\n# each open hole as a lemma to prove by name (its goal over its context):\n" +
        out.join("\n")
    : "";
};
// a partial with no hole that Bend's def check accepts is a proof, whether or not the search has closed its
// root: such a partial is checked as a whole when a slice ends. One with holes is checked when the job ends
// ("all"): it decides nothing, and a body over a large computation costs its whole reduction per check,
// as much as a slice
const UNCHECKED = new Stop("not checked yet");
type PartialCheck = "none" | "closed" | "all";
const openText = (
  k: string,
  ds: Src,
  root: GNode,
  head: string,
  helpers: boolean,
  check: PartialCheck,
  ms: number,
): Report => {
  const p = partial(root);
  if (p.closed === 0) {
    const leaf = root.alts?.find((a) => a.tag === "intro")?.kids[0] ?? root;
    return {
      status: "open",
      text:
        head +
        "; no step closed\n" +
        goalLines(leaf.g) +
        triedLines(leaf, 8) +
        templatesOf(k),
      holes: 1,
    };
  }
  const body = bodyText(p.pf);
  const whole = () => checkedErr(k, p.pf, body, FUEL_PARTIAL).e;
  // one with no hole may be a proof: checked on the book as written, as provenText checks it (once)
  const e = !(check === "all" || (check === "closed" && p.holes === 0))
    ? UNCHECKED
    : p.holes === 0
      ? asWritten(whole)
      : whole();
  if (e === null && p.holes === 0) return provenText(k, ds, p.pf, ms);
  const note =
    e === UNCHECKED
      ? "; checked as a whole when the " + (p.holes ? "job" : "slice") + " ends"
      : e instanceof Stop
        ? "; not checked (" + errText(e) + ")"
        : e && !/still has/.test(String(e))
          ? "; it does NOT check: " + firstLine(e)
          : "";
  return {
    status: "partial",
    body,
    holes: p.holes,
    text:
      head +
      ": a partial (" +
      p.holes +
      " holes, " +
      p.closed +
      " steps closed). A structure, not a proof" +
      note +
      "\n" +
      helperBlock(printed(helpersOf(p.pf)), k, false) +
      body +
      "\n" +
      holesOf(p.pf)
        .slice(0, 8)
        .map(
          (h, i) =>
            "# hole " +
            (i + 1) +
            " at " +
            (h.g.path || "/") +
            " (in " +
            h.g.own.short +
            ")\n" +
            goalLines(h.g) +
            triedLines(h),
        )
        .join("\n") +
      (helpers ? stubsText(p.pf) : "") +
      templatesOf(k),
    edit: e ? undefined : editOf(ds, printed(helpersOf(p.pf)), body),
  };
};
const templatesOf = (k: string): string => {
  const mine = refsOf(BK.raw[k].T);
  if (mine.size === 0) return "";
  const scored = ownDefs()
    .filter(
      (d) =>
        d !== k &&
        BK.raw[d].v !== null &&
        !BK.hidden.has(d) &&
        !BK.temps.includes(d),
    )
    .map((d) => {
      const rs = refsOf(BK.raw[d].T);
      const both = [...rs].filter((r) => mine.has(r)).length;
      return { d, score: both / (rs.size + mine.size - both || 1) };
    })
    .filter((x) => x.score >= 0.25)
    .sort((a, b) => b.score - a.score)
    .slice(0, 3);
  if (scored.length === 0) return "";
  return (
    "\n# similar proven defs (templates):\n" +
    scored
      .map(({ d }) => {
        const lines = (defSrc(d)?.body ?? "")
          .split("\n")
          .filter((l) => l.trim() !== "");
        return (
          "#   " +
          shortOf(d) +
          ":\n" +
          lines
            .slice(0, 6)
            .map((l) => "#   " + clip(l, 200))
            .join("\n") +
          (lines.length > 6 ? "\n#     ... (" + lines.length + " lines)" : "")
        );
      })
      .join("\n")
  );
};

// ---- sessions: a job's live search, kept across slices (a resume continues the same tree) ----
// a bench, across its slices: its settings (defMs: each def's budget), the def it is at, its tally so far
export type Bench = {
  regex: string;
  verbose: boolean;
  proofsOnly: boolean;
  defMs: number;
  next: number;
  tally: { proof: [number, number]; program: [number, number] };
  totalMs: number;
};
// holdMs: how long past its slice the slice may keep the worker (see held)
export type Task = {
  id: string;
  kind: "prove" | "goals" | "bench";
  file: string;
  target: string;
  spec?: { examples: { call: string; expect: string }[] };
  helpers?: boolean;
  sliceMs: number;
  cache?: [string, string][];
  submissions?: string[];
  budgetMs?: number;
  holdMs?: number;
  bench?: Bench;
};
export type FromWorker =
  | { t: "progress"; id: string; report: Report }
  | {
      t: "slice";
      id: string;
      report: Report;
      done: boolean;
      spentMs: number;
      deps?: Record<string, string>;
      bench?: Bench;
    }
  | { t: "lemma"; id: string; file: string; key: string; text: string }
  | { t: "ready"; pid: number }
  | { t: "fatal"; message: string };
type Session = {
  id: string;
  entry: string;
  stamp: string;
  k: string;
  own: Owner;
  ds: Src;
  kind: "proof" | "synth";
  hide: boolean;
  search?: Search;
  gen?: Generator<"time" | "tick", Report>;
  synth?: SynthState;
  sketches: Shape[];
  subs: number;
  started: number;
  spent: number;
  last?: Report;
  final?: Report;
  t0: number;
};
const sessions = new Map<string, Session>();
// the session's own book is cleaned, and BK stays the book of the job that runs (an evicted session is
// often another file's)
const dropSession = (id: string) => {
  const s = sessions.get(id);
  if (!s) return;
  sessions.delete(id);
  const L = books.get(s.entry);
  if (!L) return;
  const cur = BK;
  BK = L;
  try {
    dropTemps();
    BK.hidden.delete(s.k);
  } finally {
    BK = cur;
  }
};
let send: (m: FromWorker) => void = () => {};
const withHidden = <T>(s: Session, f: () => T): T => {
  // the target's own body never helps prove it: hidden while its search runs
  const def = BK.raw[s.k];
  if (!s.hide || def.v === null) return f();
  BK.raw[s.k] = { ...def, v: null };
  BK.hidden.set(s.k, def);
  resetNf(s.k);
  // a candidate installed meanwhile is dropped with the hiding: the def gets its own body back
  try {
    return f();
  } finally {
    installed.delete(s.k);
    BK.raw[s.k] = def;
    BK.hidden.delete(s.k);
    resetNf(s.k);
  }
};
const holesRoot = (
  s: Session,
  body: string,
  label: string,
  root: GNode,
): Alt | string => {
  const r = attempt(FUEL_FINAL, () => checkDef(s.k, body));
  if (!r)
    return (
      "the body does not check (a ?TODO checks at any goal; the error is elsewhere):\n" +
      errText(lastErr)
    );
  const ats = r.holes.map((h) => h.at);
  const a = mkAlt(
    root,
    label,
    null,
    0,
    (ps) => ({ t: "body", text: body, ats, subs: ps }),
    label,
  );
  a.probe = null;
  a.whole = (pf) => {
    const b = fillBody(pf as Extract<Pf, { t: "body" }>);
    const c = attempt(FUEL_FINAL, () => checkDef(s.k, b));
    return !!c && c.holes.length === 0;
  };
  for (const [i, h] of r.holes.slice(0, 16).entries()) {
    const k = mkNode(goalOf(h.raw, s.own, [], false, label + (i + 1)), a, 0, 0);
    if (k) a.kids.push(k);
  }
  return a;
};
const newSession = (t: Task, L: Book): Session | Report => {
  const r = resolveDef(t.target);
  if (typeof r !== "string")
    return {
      status: "error",
      text:
        "# " +
        t.target +
        ": " +
        (r.length
          ? "ambiguous: " + r.join(", ")
          : "no def of that name in " + path.basename(L.entry)),
    };
  const k = r,
    ds = defSrc(k);
  if (!ds)
    return {
      status: "error",
      text: "# " + t.target + ": no source text for it",
    };
  const se = nsOf(k) === "" ? stmtErr(k) : null;
  if (se)
    return {
      status: "error",
      text:
        "# " +
        shortOf(k) +
        ": its statement does not check; fix it first:\n" +
        errText(se),
    };
  const whole = ds.body.trim() === "?TODO",
    holes = todoAt(ds.body).length > 0;
  const bench = t.kind === "bench";
  if (!whole && !holes && !bench)
    return {
      status: "nothing",
      text:
        "# " +
        shortOf(k) +
        ": no ?TODO in its body (nothing to search; `bend " +
        path.basename(L.entry) +
        " --check-only` checks it)",
    };
  // every def of the file is above a stub
  const own = ds.stub ? { ...owner(k), order: BK.book.order.length } : owner(k);
  if (returnsSort(k))
    return {
      status: "nothing",
      text:
        "# " +
        shortOf(k) +
        ": its result is a sort (a type definition): there is no program to search for it",
    };
  const kind = isLemmaType(k) ? "proof" : "synth";
  const s: Session = {
    id: t.id,
    entry: L.entry,
    stamp: L.stamp,
    k,
    own,
    ds: bench ? { ...ds, body: "  ?TODO" } : ds,
    kind,
    hide: bench,
    sketches: [],
    subs: 0,
    started: Date.now(),
    spent: 0,
    t0: performance.now(),
  };
  return s;
};
const startSearch = (s: Session, t: Task): Report | null => {
  const cache = new Map<number, string>(
    (t.cache ?? []).map(([k, v]) => [Number(k), v]),
  );
  const learned = (key: number, text: string) => {
    if (!/\.(g|h)\d+\(/.test(text))
      send({ t: "lemma", id: s.id, file: s.entry, key: String(key), text });
  };
  if (s.kind === "proof") {
    // a statement Bend computes false has no proof: the job ends at once, with why
    const cex = t.kind === "prove" ? refuted(s.k) : null;
    if (cex !== null) {
      const rg = rootGoal(s.own);
      const at = cex ? " at (" + cex + ")" : "";
      return {
        status: "open",
        stop: "refuted",
        text:
          "# " +
          s.own.short +
          ": REFUTED" +
          at +
          ": Bend computes its statement false, so no proof exists; the statement needs fixing\n" +
          (rg ? goalLines(rg) : ""),
      };
    }
    if (s.ds.body.trim() === "?TODO") {
      const rg = rootGoal(s.own);
      if (!rg)
        return {
          status: "error",
          text:
            "# " +
            s.own.short +
            ": Bend gives no goal for its body (a template? write the ?TODO inside its body)",
        };
      const root = mkNode(rg, null, 0, 0)!;
      s.search = newSearch(root, cache, learned);
    } else {
      const rg = rootGoal(s.own);
      const root: GNode = {
        g:
          rg ??
          ({
            own: s.own,
            names: [],
            pend: 0,
            pnames: [],
            path: "",
          } as unknown as Goal),
        key: -1,
        up: null,
        alts: [],
        pn: 1,
        dn: 1,
        pf: null,
        lv: 0,
        rws: 0,
      };
      s.search = newSearch(root, cache, learned);
      const a = holesRoot(s, s.ds.body, "hole", root);
      if (typeof a === "string")
        return { status: "error", text: "# " + s.own.short + ": " + a };
      root.alts!.push(a);
      calcAlt(a);
      calcNode(root);
    }
    return null;
  }
  // synthesis: the laws that name it, the examples, each instance once
  const laws = lawsOf(s.k);
  lawTerms.clear();
  for (const l of laws) {
    const L = attempt(FUEL_NF, () => lower0(BK.raw[l].T, 0));
    if (L) lawTerms.set(l, L);
  }
  const ex = parseExamples(s.k, t.spec);
  if (typeof ex === "string") return { status: "error", text: "# " + ex };
  examples = ex;
  const insts: Inst[] = [
    ...ex.map((_, i) => ({ ex: i })),
    ...laws.filter((l) => lawTerms.has(l)).flatMap(instancesOf),
  ];
  if (insts.length === 0) {
    const rg = rootGoal(s.own);
    return {
      status: "open",
      stop: "ambiguous",
      text:
        "# " +
        s.own.short +
        ': its type is data, so any value of it checks: nothing says which body is wanted. Add a law that names it, or --spec examples ({"examples": [{"call": "f(2n)", "expect": "4n"}]}).\n' +
        (rg ? goalLines(rg) : ""),
    };
  }
  s.synth = { tried: 0, pruned: 0, shape: "", arms: [] };
  s.gen = synthesize(s.k, s.own, s.ds, insts, laws, s.synth, () => s.sketches);
  if (s.ds.body.trim() !== "?TODO") {
    // a body with holes: the holes are the arms (one shape, the body itself)
    const r = attempt(FUEL_FINAL, () => checkDef(s.k, s.ds.body));
    if (r && r.holes.length) {
      const ats = r.holes.map((h) => h.at),
        body = s.ds.body;
      s.sketches.push({
        label: "the body's holes",
        arms: r.holes.map((h, i) =>
          goalOf(h.raw, s.own, [], true, "hole" + (i + 1)),
        ),
        pf: (ls) => ({
          t: "body",
          text: body,
          ats,
          subs: ls.map((l) => tm(l)),
        }),
      });
    }
  }
  return null;
};
const addSubmissions = (s: Session, t: Task): string[] => {
  const notes: string[] = [];
  for (const raw of (t.submissions ?? []).slice(s.subs)) {
    s.subs++;
    // a whole file: its body of the target; else the text is the body itself
    let body = raw;
    if (
      /^\s*(import|def|type|law)\b/m.test(raw) &&
      DEF_LINE.test(raw.split("\n").find((l) => DEF_LINE.test(l)) ?? "")
    ) {
      const lines = raw.split("\n"),
        li = defLine(lines, s.own.short);
      if (li < 0) {
        notes.push(
          "# submission " + s.subs + ": no def " + s.own.short + " in it",
        );
        continue;
      }
      let he = li;
      for (let depth = 0; he < lines.length; he++) {
        depth += brackets(lines[he]);
        if (depth <= 0 && /:\s*$/.test(lines[he].replace(/#.*$/, ""))) break;
      }
      let be = he + 1;
      while (
        be < lines.length &&
        (lines[be].startsWith(" ") || lines[be].trim() === "")
      )
        be++;
      body = lines
        .slice(he + 1, be)
        .join("\n")
        .replace(/\s+$/, "");
    }
    if (s.kind === "proof" && s.search) {
      const root = s.search.root;
      if (!root.alts) {
        try {
          expand(root);
        } catch (e) {
          if (e !== TIMEOUT) throw e;
          root.alts ??= [];
        }
      }
      const a = holesRoot(s, body, "sketch" + s.subs + ".", root);
      if (typeof a === "string") {
        notes.push("# submission " + s.subs + ": " + a);
        continue;
      }
      a.w = -1; // an agent's sketch goes first
      root.alts!.unshift(a);
      if (a.kids.length === 0) close(a);
      calcAlt(a);
      update(root);
      notes.push(
        "# submission " +
          s.subs +
          ": " +
          a.kids.length +
          " holes added to the search",
      );
    } else if (s.kind === "synth") {
      const r = attempt(FUEL_FINAL, () => checkDef(s.k, body));
      if (!r) {
        notes.push(
          "# submission " +
            s.subs +
            ": it does not check: " +
            firstLine(lastErr),
        );
        continue;
      }
      const ats = r.holes.map((h) => h.at);
      s.sketches.push({
        label: "submission " + s.subs,
        arms: r.holes.map((h, i) =>
          goalOf(h.raw, s.own, [], true, "sketch" + (i + 1)),
        ),
        pf: (ls) => ({
          t: "body",
          text: body,
          ats,
          subs: ls.map((l) => tm(l)),
        }),
      });
      notes.push(
        "# submission " +
          s.subs +
          ": " +
          r.holes.length +
          " holes queued as a shape",
      );
    }
  }
  return notes;
};
// check: "none" for a progress report, "closed" when a slice ends, "all" when the job ends
const reportOf = (s: Session, t: Task, check: PartialCheck): Report => {
  const ms = performance.now() - s.t0;
  if (s.kind === "proof" && s.search) {
    S = s.search;
    const root = S.root;
    if (root.pf) return provenText(s.k, s.ds, root.pf, ms);
    const stop: Outcome =
      root.pn >= INF
        ? "exhausted:steps"
        : S.nodes >= MAX_NODES
          ? "exhausted:nodes"
          : ranOut();
    const why = (
      {
        "exhausted:steps": "every step failed",
        "exhausted:nodes": "node cap",
        "exhausted:memory": "memory share",
        "exhausted:time": "time",
      } as Record<string, string>
    )[stop];
    const head =
      "# " +
      s.own.short +
      ": " +
      (check !== "none" ? "OPEN" : "searching") +
      " after " +
      secs(ms) +
      " (" +
      S.nodes +
      " goals; stopped by " +
      why +
      (S.internal ? ", " + S.internal + " internal errors" : "") +
      ")";
    const r = openText(s.k, s.ds, root, head, !!t.helpers, check, ms);
    // openText gives a proof when a partial with no hole checks: that report has its own stop
    return {
      ...r,
      nodes: S.nodes,
      stop: r.stop ?? (r.status === "proven" ? undefined : stop),
    };
  }
  if (s.synth) {
    const st = s.synth;
    return {
      status: "running",
      stop: ranOut(),
      text:
        "# " +
        s.own.short +
        ": synthesizing (" +
        secs(ms) +
        ", shape: " +
        (st.shape || "-") +
        ", " +
        st.tried +
        " bodies tried, " +
        st.pruned +
        " leaves refuted early)\n" +
        st.arms
          .map(
            (a, i) =>
              "# arm " +
              (i + 1) +
              " (" +
              (a.goal.path || "/") +
              "): " +
              a.leaves.length +
              " leaves" +
              (a.leaves.length ? ": " + a.leaves.slice(0, 4).join(" | ") : ""),
          )
          .join("\n"),
    };
  }
  return { status: "running", text: "# starting" };
};
type Done = (report: Report, fin: boolean, s?: Session) => void;
// one slice of a job: load (warm when unchanged), continue its session, report. The search stops itself
// at the slice's end and at the memory share; outside it, the memory share ends the slice open, not done
const runSlice = async (t: Task): Promise<void> => {
  const t0 = performance.now();
  jobDeadline = t0 + Math.max(t.sliceMs, t.budgetMs ?? 0);
  holdMs = t.holdMs ?? 0;
  holdUntil = 0;
  let deps: Record<string, string> | undefined;
  const done: Done = (report, fin, s) => {
    send({
      t: "slice",
      id: t.id,
      report: { ...report, ms: Math.round(performance.now() - (s?.t0 ?? t0)) },
      done: fin,
      spentMs: Math.round(performance.now() - t0),
      deps,
    });
    if (fin) dropSession(t.id);
  };
  try {
    const L = await loadBook(t.file);
    if (typeof L === "string")
      return done({ status: "error", text: HONEST + "\n# " + L }, true);
    deps = L.hashes;
    await sliceOn(t, L, t0 + Math.max(200, t.sliceMs), done);
  } catch (e) {
    if (e !== TIMEOUT) throw e;
    deadline = Infinity;
    const why = overMem
      ? "the worker's memory share (" +
        Math.round(memCap / 1048576) +
        " MiB; BEND_SYNTH_MEM_MB raises it), so the worker drops other files' books and the cold sessions, or all it holds if that is not enough"
      : "time";
    done(
      {
        status: "open",
        stop: ranOut(),
        text:
          HONEST +
          "\n# " +
          t.target +
          ": OPEN: this slice was stopped by " +
          why +
          " after " +
          secs(performance.now() - t0) +
          ", outside the search (loading the book, starting the search, or reporting); the job goes on in its next slice",
      },
      false,
    );
  }
};
const sliceOn = async (
  t: Task,
  L: Book,
  until: number,
  done: Done,
): Promise<void> => {
  BK = L;
  let s = sessions.get(t.id);
  if (s && (s.stamp !== L.stamp || s.entry !== L.entry)) {
    dropSession(t.id);
    s = undefined;
  }
  if (!s) {
    const made = newSession(t, L);
    if (!("id" in made))
      return done({ ...made, text: HONEST + "\n" + made.text }, true);
    s = made;
    sessions.set(t.id, s);
    if (sessions.size > 4) dropSession(sessions.keys().next().value!);
    const r = withHidden(s, () => startSearch(s!, t));
    if (r) return done({ ...r, text: HONEST + "\n" + r.text }, true, s);
    // hints first: the goals at once, before any search
    send({
      t: "progress",
      id: t.id,
      report: {
        status: "running",
        text: HONEST + "\n" + withHidden(s, () => firstHints(s!)),
      },
    });
  }
  const sess = s;
  const notes = [
    ...(sess.ds.stub
      ? [
          "# " +
            sess.own.short +
            " is a law with no def: searched as `" +
            sess.ds.header +
            "` at the end of " +
            path.basename(sess.ds.file),
        ]
      : []),
    ...withHidden(sess, () => addSubmissions(sess, t)),
  ];
  if (t.kind === "goals")
    return done(
      {
        status: "open",
        stop: "goals",
        text: HONEST + "\n" + withHidden(sess, () => goalsText(sess)),
      },
      true,
      sess,
    );
  if (sess.kind === "proof") {
    S = sess.search!;
    await withHiddenAsync(sess, () =>
      run(until, t.id, () =>
        send({ t: "progress", id: t.id, report: reportOf(sess, t, "none") }),
      ),
    );
    const root = S.root;
    const fin = !!root.pf || root.pn >= INF || S.nodes >= MAX_NODES;
    // the job ends with this slice when its budget does (the supervisor gives a slice at most what is left)
    const ends = fin || (t.budgetMs ?? 0) <= t.sliceMs;
    const rep = withHidden(sess, () => {
      deadline = Infinity;
      return reportOf(sess, t, ends ? "all" : "closed");
    });
    return done(
      {
        ...rep,
        text:
          HONEST +
          "\n" +
          (notes.length ? notes.join("\n") + "\n" : "") +
          rep.text,
      },
      fin || rep.status === "proven",
      sess,
    );
  }
  // synthesis
  deadline = until;
  let result: Report | undefined;
  let yielded = performance.now();
  try {
    for (;;) {
      if (late()) break;
      const r = withHidden(sess, () => sess.gen!.next());
      if (r.done) {
        result = r.value;
        break;
      }
      if (r.value === "time") break;
      if (performance.now() - yielded > 100) {
        if (memoryGuard(t.id)) break;
        deadline = Infinity;
        await Bun.sleep(0);
        deadline = until;
        yielded = performance.now();
      }
    }
  } catch (e) {
    deadline = Infinity;
    uninstall(sess.k);
    return done(
      {
        status: "error",
        text:
          HONEST +
          "\n# internal error: " +
          String((e as Error)?.stack ?? e).slice(0, 800),
      },
      true,
      sess,
    );
  } finally {
    deadline = Infinity;
  }
  if (result) {
    uninstall(sess.k);
    return done(
      {
        ...result,
        text:
          HONEST +
          "\n" +
          (notes.length ? notes.join("\n") + "\n" : "") +
          result.text,
      },
      true,
      sess,
    );
  }
  const rep = reportOf(sess, t, "none");
  return done(
    {
      ...rep,
      text:
        HONEST +
        "\n" +
        (notes.length ? notes.join("\n") + "\n" : "") +
        rep.text,
    },
    false,
    sess,
  );
};
const withHiddenAsync = async (s: Session, f: () => Promise<void>) => {
  const def = BK.raw[s.k];
  if (!s.hide || def.v === null) return f();
  BK.raw[s.k] = { ...def, v: null };
  BK.hidden.set(s.k, def);
  resetNf(s.k);
  try {
    await f();
  } finally {
    BK.raw[s.k] = def;
    BK.hidden.delete(s.k);
    resetNf(s.k);
  }
};
const firstHints = (s: Session): string => {
  if (s.kind === "proof" && s.search) {
    const root = s.search.root;
    if (root.key === -1)
      return (
        root.alts?.[0]?.kids
          .map((k, i) => "# hole " + (i + 1) + "\n" + goalLines(k.g))
          .join("\n") ?? ""
      );
    return "# " + s.own.short + ": the goal\n" + goalLines(root.g);
  }
  const rg = rootGoal(s.own);
  return (
    "# " +
    s.own.short +
    ": a program to synthesize\n" +
    (rg ? goalLines(rg) : "")
  );
};
const goalsText = (s: Session): string => {
  const out: string[] = [];
  const nodes =
    s.kind === "proof" && s.search
      ? s.search.root.key === -1
        ? (s.search.root.alts?.[0]?.kids ?? [])
        : [s.search.root]
      : [];
  if (!nodes.length) return firstHints(s);
  deadline = performance.now() + 3000;
  try {
    for (const [i, n0] of nodes.entries()) {
      S = s.search!;
      let n = n0;
      if (n.g.pend > 0) {
        const all = introAll(n.g);
        const k = all && mkNode(all.g, null, 0, 0);
        if (k) n = k;
      }
      try {
        n.alts = leafAlts(n);
      } catch (e) {
        if (e !== TIMEOUT) throw e;
        n.alts ??= [];
      }
      const nfa = n.A ?? nf(n.g.ty, LD(n.g), true);
      const derived = (S.facts.get(factsKey(n.g)) ?? [])
        .filter((f) => f.i < 0 && !f.pf.startsWith("Equal.sym("))
        .slice(0, 12);
      out.push(
        "# " +
          (nodes.length > 1 ? "hole " + (i + 1) : s.own.short) +
          "\n" +
          goalLines(n.g) +
          (nfa ? "\n# in normal form: " + clip(sh(n.g, nfa), 2000) : "") +
          (derived.length
            ? "\n# facts derived from the context:\n" +
              derived
                .map(
                  (f) =>
                    "#   " +
                    clip(f.pf, 200) +
                    " : " +
                    clip(attempt(FUEL_NF, () => sh(n.g, f.T)) ?? "?", 300),
                )
                .join("\n")
            : "") +
          (n.pf ? "\n# closes by: " + inline(n.pf) : triedLines(n, 12)),
      );
    }
  } finally {
    deadline = Infinity;
    dropTemps();
  }
  return out.join("\n");
};
// bench: every proven lemma of a file (or a data def its laws name) searched again with its body hidden,
// each in its own budget. A slice benches defs from b.next on, until the slice's time is spent (at least
// one), so a bench shares the workers as any job does; its report is the rows of this slice
const runBench = async (t: Task): Promise<void> => {
  const b = t.bench;
  if (!b) throw new Error("a bench task carries its bench");
  const s0 = performance.now();
  const L = await loadBook(t.file);
  if (typeof L === "string")
    return send({
      t: "slice",
      id: t.id,
      report: { status: "error", text: "ERR " + L },
      done: true,
      spentMs: Math.round(performance.now() - s0),
    });
  BK = L;
  const re = new RegExp(b.regex || ".");
  const defs = ownDefs().filter(
    (k) =>
      re.test(shortOf(k)) &&
      BK.raw[k].v !== null &&
      !BK.raw[k].i &&
      defSrc(k) &&
      BK.order.get(k)! >= BK.n0 &&
      (BK.files.get(k)?.ns ?? "") === "" &&
      todoAt(defSrc(k)!.body).length === 0,
  );
  const tally: Bench["tally"] = {
    proof: [...b.tally.proof],
    program: [...b.tally.program],
  };
  let total = b.totalMs,
    i = b.next;
  const rows: string[] = [];
  for (
    ;
    i < defs.length && (i === b.next || performance.now() - s0 < t.sliceMs);
    i++
  ) {
    const k = defs[i];
    const isProof = isLemmaType(k);
    if (
      returnsSort(k) ||
      (!isProof && (b.proofsOnly || lawsOf(k).length === 0))
    )
      continue;
    const kind = isProof ? "proof" : "program";
    tally[kind][1]++;
    const id = t.id + ":" + k;
    const t0 = performance.now();
    let last: Report | undefined;
    send = ((orig) => (m: FromWorker) => {
      if (m.t === "slice" && m.id === id) last = m.report;
      else if (m.t !== "progress" && m.t !== "lemma") orig(m);
    })(send);
    try {
      await runSlice({
        id,
        kind: "bench",
        file: t.file,
        target: shortOf(k),
        sliceMs: b.defMs,
      });
    } finally {
      send = rootSend;
    }
    dropSession(id);
    if (overMem) {
      BK.nfs.clear();
      nfObj = new WeakMap();
      nfHeld = 0;
      Bun.gc(true);
      overMem = false;
    }
    const ms = Math.round(performance.now() - t0);
    total += ms;
    const good = last?.status === "proven" || last?.status === "synthesized";
    if (good) tally[kind][0]++;
    rows.push(
      (good ? "OK " : "-- ") +
        String(ms).padStart(6) +
        " ms  " +
        shortOf(k) +
        (isProof ? "" : "  [program]") +
        (good ? "" : "  (" + (last?.status ?? "?") + ")") +
        (b.verbose && last && !good
          ? "\n" +
            last.text
              .split("\n")
              .filter((l) => !l.includes("helper, not the judge"))
              .map((l) => "     " + l)
              .join("\n")
          : ""),
    );
    await Bun.sleep(0);
  }
  const fin = i >= defs.length;
  const [po, pn] = tally.proof,
    [go, gn] = tally.program;
  if (fin)
    rows.push(
      "# bench " +
        path.basename(L.entry) +
        ": " +
        po +
        " / " +
        pn +
        " proofs" +
        (gn ? ", " + go + " / " + gn + " programs (laws as evidence)" : "") +
        " found again in " +
        secs(total),
    );
  send({
    t: "slice",
    id: t.id,
    report: {
      status: !fin ? "running" : po + go === pn + gn ? "proven" : "partial",
      stop: fin && po + go !== pn + gn ? "exhausted:time" : undefined,
      text: rows.join("\n"),
    },
    done: fin,
    spentMs: Math.round(performance.now() - s0),
    deps: L.hashes,
    bench: { ...b, next: i, tally, totalMs: total },
  });
};

// ---- the worker process ----
let rootSend: (m: FromWorker) => void = () => {};
// still past the memory share: every book, session and memo goes, BK and S too (they keep the last book alive)
const shed = () => {
  books.clear();
  sessions.clear();
  lawTerms.clear();
  openNames.clear();
  examples = [];
  BK = undefined as unknown as Book;
  S = undefined as unknown as Search;
  dropCaches();
};
export const workerMain = async (bendDir: string) => {
  rootSend = send = (m) => {
    process.send?.(m);
  };
  try {
    await loadBend(bendDir);
  } catch (e) {
    send({ t: "fatal", message: String((e as Error)?.message ?? e) });
    setTimeout(() => process.exit(1), 50);
    return;
  }
  const mb = Number(process.env.BEND_SYNTH_MEM_MB) || 0;
  // the share the search keeps to: well under the OS limit (a JS heap grows in steps, and a step past the
  // job object's limit is a crash, not an error)
  if (mb) memCap = mb * 0.7 * 1048576;
  const queue: Task[] = [];
  let busy = false;
  const pump = async () => {
    if (busy) return;
    busy = true;
    try {
      while (queue.length) {
        const t = queue.shift()!;
        try {
          if (t.kind === "bench") await runBench(t);
          else await runSlice(t);
        } catch (e) {
          send({
            t: "slice",
            id: t.id,
            report: {
              status: "error",
              text:
                HONEST +
                "\n# internal error (please report it): " +
                String(
                  (e as Error)?.stack ??
                    (e instanceof Stop ? e.why : errText(e)),
                ).slice(0, 1500),
            },
            done: true,
            spentMs: 0,
          });
          dropSession(t.id);
        } finally {
          deadline = Infinity;
          BR.f = Infinity;
          for (const k of [...installed.keys()]) uninstall(k);
          // past the share, the job keeps its book and search when dropping the rest is enough
          if (overMem) {
            dropCaches();
            dropOthers(t.id);
            if (!underShare()) shed();
            overMem = false;
          }
        }
      }
    } finally {
      busy = false;
    }
  };
  process.on(
    "message",
    (m: { t: "task"; task: Task } | { t: "drop"; id: string }) => {
      if (m.t === "drop") {
        dropSession(m.id);
        return;
      }
      queue.push(m.task);
      void pump();
    },
  );
  process.on("disconnect", () => process.exit(0));
  send({ t: "ready", pid: process.pid });
};
// in-process use (tests, bench without a server): the same tasks, answered through a callback
export const local = async (bendDir: string) => {
  if (!B) await loadBend(bendDir);
  return {
    run: async (t: Task, on: (m: FromWorker) => void): Promise<Report> => {
      let out: Report | undefined;
      rootSend = send = (m) => {
        on(m);
        if (m.t === "slice" && m.id === t.id) out = m.report;
      };
      if (t.kind === "bench") await runBench(t);
      else await runSlice(t);
      return out!;
    },
    drop: dropSession,
  };
};

if (import.meta.main) {
  const [cmd, dir] = process.argv.slice(2);
  if (cmd === "worker") {
    const { contain } = await import("./contain.ts");
    const mb = Number(process.env.BEND_SYNTH_MEM_MB) || 768;
    // a worker it cannot contain loads no Bend
    let ok = true;
    try {
      memUsed = contain(mb);
    } catch (e) {
      ok = false;
      process.send?.({
        t: "fatal",
        message: String((e as Error)?.message ?? e),
      });
      setTimeout(() => process.exit(1), 50);
    }
    if (ok) await workerMain(dir);
  } else {
    console.error("engine.ts is bend-synth's worker; run synth.ts");
    process.exit(1);
  }
}
