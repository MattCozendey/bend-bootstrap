// Per-def checker: runs Bend's own term_check + def_check on each def of one file, and Bend's own
// declaration check on each type (book_valid's ADT branch: kind, and each field against it),
// trusting what it imports, and prints every failure instead of stopping at the first.
// `bend --check-only` stays the judge; this only makes the repair loop fast.
// Usage: bun run chkdefs <file.bend> [REGEX] [--all]
//   REGEX  checks only the defs whose name matches.
//   --all  also checks imported defs (with REGEX, to pick some).
//   --quick  print each name before checking it and exit on the first failure.
//   --keep-going  report all failures with --quick.
//   --open  list bodyless declarations in the loaded book without checking it.
//   --changed  select edited definitions and types since HEAD. Callers still need a full check.
//   --types  check only type declarations.

// imports
import * as fs from "node:fs";
import { execFileSync } from "node:child_process";
import * as B from "../../bend/bend2/bend.ts";

// types
type Tld = { $: string; v: unknown; T: unknown; u: unknown; e?: unknown };
type Book = { order: string[]; tlds: Record<string, Tld> };
type Ctr = { k: string; n: number; T: B.HTerm };
type Adt = { $: "ADT"; n: number; T: B.HTerm; c: Ctr[] };
type Counts = { ok: number; fail: number; trusted: number };

// constants
const ARGS = process.argv.slice(2);
const [FILE, PATTERN] = ARGS.filter((a) => !a.startsWith("--"));
const ALL = ARGS.includes("--all");
const TYPES = ARGS.includes("--types");
const QUICK = ARGS.includes("--quick");
const FILTER = PATTERN === undefined ? undefined : new RegExp(PATTERN);
const SLOW_MS = 5000;
const SPAN_KEYS = ["f", "x", "A", "h", "a", "b", "B", "t", "e"];
const SPAN_DEPTH = 6;

// functions

const getChanged = (file: string): Set<string> => {
  const diff = execFileSync("git", ["diff", "--no-ext-diff", "--ignore-space-at-eol", "-U0", "HEAD", "--", file],
    { encoding: "utf8", maxBuffer: 32 * 1024 * 1024 });
  const ranges = [...diff.matchAll(/^@@ -[\d,]+ \+(\d+)(?:,(\d+))? @@/gm)].map(([, start, count]) =>
    [Number(start), Number(start) + Math.max(1, Number(count ?? 1))] as const);
  const defs = fs.readFileSync(file, "utf8").split("\n").flatMap((line, i) => {
    const name = /^(?:def|type)\s+([^\s(:<]+)/.exec(line)?.[1];
    return name === undefined ? [] : [{ name, line: i + 1 }];
  });
  return new Set(defs.filter(({ line }, i) =>
    ranges.some(([start, end]) => start < (defs[i + 1]?.line ?? Infinity) && end > line)
  ).flatMap(({ name }) => [name, name.slice(name.indexOf(".") + 1)]));
};

// The source file object of a term: law fills (named `spec:...`) are found by it, not by name.
const getSpanFile = (t: unknown, depth = 0): unknown => {
  if (t === null || typeof t !== "object" || depth > SPAN_DEPTH) return undefined;
  const o = t as Record<string, unknown> & { s?: { file?: unknown } };
  if (o.s?.file !== undefined) return o.s.file;
  return SPAN_KEYS.map((k) => getSpanFile(o[k], depth + 1)).find((r) => r !== undefined);
};

const getErrText = (e: unknown): string => {
  try {
    // err_show normalizes the entire context, including concrete compiler images.
    if (QUICK && (e as { $?: string })?.$ === "Err") {
      const err = e as B.Err;
      const span = err.spn;
      const names = B.ctx_scope(err.ctx);
      const line = span?.file.str.slice(0, span.beg).split("\n").length;
      const show = (x: B.Expr) => typeof x === "string" ? x :
        B.term_show(B.term_lower(x, names.length), -1, names, span?.file).slice(0, 1200);
      return [line && `${line}>| ${span?.file.str.split("\n")[line - 1]}`,
        "expected " + show(err.exp), err.obs !== undefined && "observed " + show(err.obs)]
        .filter(Boolean).join("\n");
    }
    return (e as { $?: string })?.$ === "Err" ? B.err_show(e) : String((e as Error)?.stack ?? e);
  } catch {
    return String(e);
  }
};

const loadBook = async (entry: string): Promise<{ book: Book; nbase: number }> => {
  const book: Book = B.book_nil();
  await B.book_load(book, B.BASE_BEND, "", new Map());
  const nbase = book.order.length;
  try {
    await B.book_load(book, entry, "", new Map([[B.BASE_BEND, ""]]));
  } catch (e) {
    console.log(`LOADFAIL\n${getErrText(e).split("\n").filter((l) => l.length < 400).slice(0, 40).join("\n")}`);
    process.exit(2);
  }
  return { book, nbase };
};

// Mirrors Bend's book_valid: each def is checked against the defs before it, so a later def's
// body is hidden (v: null) until its turn.
const checkBook = (book: Book, nbase: number): void => {
  if (ARGS.includes("--open")) {
    const open = [...new Set(book.order.slice(nbase))].filter((name) => {
      const def = book.tlds[name] as (Tld & { b?: boolean; i?: string[] }) | undefined;
      return def?.$ === "Def" && def.v === null && !def.b && !def.i;
    });
    open.forEach((name) => console.log(`OPEN ${name}`));
    console.log(`Bodyless declarations: ${open.length}. Run preflight for explicit holes.`);
    return;
  }
  const changed = ARGS.includes("--changed") ? getChanged(FILE!) : undefined;
  const tlds = book.tlds;
  const last = new Map(book.order.map((k, i) => [k, i]));
  const entryFile = book.order
    .slice(nbase)
    .filter((k) => !k.includes(":") && tlds[k]?.$ === "Def")
    .map((k) => getSpanFile(tlds[k].v) ?? getSpanFile(tlds[k].T))
    .find((f) => f !== undefined);
  const isHere = (k: string, t: Tld): boolean => {
    const f = getSpanFile(t.v) ?? getSpanFile(t.T);
    return f !== undefined && entryFile !== undefined ? f === entryFile : !k.includes(":");
  };
  book.tlds = Object.fromEntries(
    Object.entries(tlds).map(([k, t]) => [k, last.has(k) && t.$ === "Def" ? { ...t, v: null } : t]),
  );
  const t0 = Date.now();
  const counts = book.order.reduce(
    (acc, k, i) => {
      const tld = tlds[k];
      const isFinal = last.get(k) === i;
      const isDef = isFinal && tld.$ === "Def" && tld.v !== null && !TYPES;
      const isAdt = isFinal && tld.$ === "ADT";
      const isMine = i >= nbase && (ALL || isHere(k, tld)) && (FILTER?.test(k) ?? true)
        && (changed === undefined || changed.has(k.slice(k.lastIndexOf(":") + 1)));
      const next = !isDef && !isAdt ? acc : !isMine ? { ...acc, trusted: acc.trusted + 1 }
        : isAdt ? checkAdt(book, k, tld as unknown as Adt, acc) : checkDef(book, k, tld, acc);
      if (isFinal) book.tlds[k] = tld;
      return next;
    },
    { ok: 0, fail: 0, trusted: 0 },
  );
  console.log(`DONE ok=${counts.ok} fail=${counts.fail} trusted=${counts.trusted} in ${((Date.now() - t0) / 1000).toFixed(1)}s`);
  if ((QUICK || changed !== undefined) && counts.ok + counts.fail === 0) {
    console.error("No definitions selected. Check the file without filters.");
    process.exit(2);
  }
  if ((QUICK || changed !== undefined) && counts.fail > 0) process.exit(1);
};

// Mirrors book_valid's ADT branch: the signature against Type, the kind off its tip, then each
// constructor's parameters and fields (a live field against the kind), and the tip's shape.
const checkAdt = (book: Book, k: string, adt: Adt, acc: Counts): Counts => {
  if (QUICK) console.log(`CHECK type ${k}`);
  try {
    B.term_check(book, { t: B.Ref(k), n: 0, def: k, qs: [] }, adt.T, B.None(), B.Typ(B.Qua(B.Lone())), B.ctx_nil(), 0);
    const { doms, ret: kind } = B.tele_unbind(book, adt.T);
    if (kind.$ !== "Typ") {
      const ctx = doms.reduce((c, [q, x, A], d) => B.ctx_bind(c, d, q, x, A), B.ctx_nil());
      throw B.Err(book, ctx, `a kind (type ${B.name_key(k)}<..> is Kind(g))`, kind, kind.s ?? adt.T.s, k);
    }
    adt.c.forEach((ctr) => checkCtr(book, k, adt, kind, ctr));
    return { ...acc, ok: acc.ok + 1 };
  } catch (e) {
    console.log(`==== FAIL type ${k}\n${getErrText(e).split("\n").slice(0, 200).join("\n")}`);
    if (QUICK && !ARGS.includes("--keep-going")) process.exit(1);
    return { ...acc, fail: acc.fail + 1 };
  }
};

const checkCtr = (book: Book, k: string, adt: Adt, kind: B.HTerm, ctr: Ctr): void => {
  const { tel, ctx } = Array.from({ length: adt.n + ctr.n }).reduce<{ tel: B.HTerm; ctx: B.Ctx }>(({ tel, ctx }, _, d) => {
    const all = B.tele_head(book, tel, ctx, ctr.k);
    const goal = d >= adt.n && all.q.$ === "Lone" ? kind : B.Typ(B.Qua(all.q));
    B.term_check(book, { t: B.Ref(ctr.k), n: 0, def: ctr.k, qs: [] }, all.A, B.None(), goal, ctx, d);
    return { tel: all.B(B.Var(all.k, d)), ctx: B.ctx_bind(ctx, d, all.q, all.k, all.A) };
  }, { tel: ctr.T, ctx: B.ctx_nil() });
  const exp = `a telescope tipped at ${B.name_key(k)} applied to its own parameters`;
  const tip = B.term_wnf(book, tel);
  const isOwn = tip.$ === "ADT" && tip.k === k && tip.x.length === adt.n && tip.r.length === 0
    && tip.x.every((x, d) => { const w = B.term_wnf(book, x); return w.$ === "Var" && w.i === d; });
  if (!isOwn) throw B.Err(book, ctx, exp, tip, undefined, ctr.k);
};

const checkDef = (
  book: Book,
  k: string,
  tld: Tld,
  acc: Counts,
): Counts => {
  const ts = Date.now();
  if (QUICK) console.log(`CHECK ${k}`);
  try {
    B.term_check(book, { t: B.Ref(k), n: 0, def: k, qs: [], u: tld.u }, tld.T, B.None(), B.Typ(B.Qua(B.Lone())), B.ctx_nil(), 0);
    tld.e = B.def_check(book, k, tld);
    if (Date.now() - ts > SLOW_MS) console.log(`SLOW ${k} ${Date.now() - ts}ms`);
    return { ...acc, ok: acc.ok + 1 };
  } catch (e) {
    console.log(`==== FAIL ${k}\n${getErrText(e).split("\n").slice(0, 200).join("\n")}`);
    if (QUICK && !ARGS.includes("--keep-going")) process.exit(1);
    return { ...acc, fail: acc.fail + 1 };
  }
};

// side effects
if (FILE === undefined) {
  console.log("usage: bun run chkdefs <file.bend> [REGEX] [--all]");
  process.exit(1);
}
const { book, nbase } = await loadBook(fs.realpathSync(FILE));
checkBook(book, nbase);
