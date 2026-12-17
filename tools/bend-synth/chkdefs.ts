// Per-def checker: runs Bend's own term_check + def_check on each def of one file, trusting the
// defs it imports, and prints every failure instead of stopping at the first.
// `bend --check-only` stays the judge; this only makes the repair loop fast.
// Usage: bun run chkdefs <file.bend> [REGEX] [--all]
//   REGEX  checks only the defs whose name matches.
//   --all  also checks imported defs (with REGEX, to pick some).

// imports
import * as fs from "node:fs";
import * as B from "../../bend/bend2/bend.ts";

// types
type Tld = { $: string; v: unknown; T: unknown; u: unknown; e?: unknown };
type Book = { order: string[]; tlds: Record<string, Tld> };

// constants
const ARGS = process.argv.slice(2);
const [FILE, PATTERN] = ARGS.filter((a) => !a.startsWith("--"));
const ALL = ARGS.includes("--all");
const FILTER = PATTERN === undefined ? undefined : new RegExp(PATTERN);
const SLOW_MS = 5000;
const SPAN_KEYS = ["f", "x", "A", "h", "a", "b", "B", "t", "e"];
const SPAN_DEPTH = 6;

// functions

// The source file object of a term: law fills (named `spec:...`) are found by it, not by name.
const getSpanFile = (t: unknown, depth = 0): unknown => {
  if (t === null || typeof t !== "object" || depth > SPAN_DEPTH) return undefined;
  const o = t as Record<string, unknown> & { s?: { file?: unknown } };
  if (o.s?.file !== undefined) return o.s.file;
  return SPAN_KEYS.map((k) => getSpanFile(o[k], depth + 1)).find((r) => r !== undefined);
};

const getErrText = (e: unknown): string => {
  try {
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
      const isDef = isFinal && tld.$ === "Def" && tld.v !== null;
      const isMine = i >= nbase && (ALL || isHere(k, tld)) && (FILTER?.test(k) ?? true);
      const next = !isDef ? acc : !isMine ? { ...acc, trusted: acc.trusted + 1 } : checkDef(book, k, tld, acc);
      if (isFinal) book.tlds[k] = tld;
      return next;
    },
    { ok: 0, fail: 0, trusted: 0 },
  );
  console.log(`DONE ok=${counts.ok} fail=${counts.fail} trusted=${counts.trusted} in ${((Date.now() - t0) / 1000).toFixed(1)}s`);
};

const checkDef = (
  book: Book,
  k: string,
  tld: Tld,
  acc: { ok: number; fail: number; trusted: number },
): { ok: number; fail: number; trusted: number } => {
  const ts = Date.now();
  try {
    B.term_check(book, { t: B.Ref(k), n: 0, def: k, qs: [], u: tld.u }, tld.T, B.None(), B.Typ(B.Qua(B.Lone())), B.ctx_nil(), 0);
    tld.e = B.def_check(book, k, tld);
    if (Date.now() - ts > SLOW_MS) console.log(`SLOW ${k} ${Date.now() - ts}ms`);
    return { ...acc, ok: acc.ok + 1 };
  } catch (e) {
    console.log(`==== FAIL ${k}\n${getErrText(e).split("\n").slice(0, 200).join("\n")}`);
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
