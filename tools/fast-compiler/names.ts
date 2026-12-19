// bun tools/fast-compiler/names.ts INPUT
// INPUT is an emitted .bendtt Book or a UTF-8 file with one spelling per line.
// This measures Bend's JS output, including the tree model of linear memory.
// It does not time the self-hosted Wasm compiler. All queries hit. With duplicates
// the first occurrence supplies the result. Refresh measures an unchanged root.

// imports

import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { getArgs, getBend, run } from "../../src/Shared/shared.ts";

// types

type Handle<K extends string> = { readonly kind: K };
type Key = Handle<"key">;
type Book = Handle<"book">;
type Pool = Handle<"pool">;
type Index = Handle<"index">;
type Binding = Handle<"binding">;
type Snapshot = Handle<"snapshot">;
type Route = Handle<"route">;
type Hit = { readonly value: { readonly v: { readonly i: number } } };
type Library = {
  snapshot: (pool: Pool, book: Book) => Snapshot;
  handle: (id: number) => Route;
  direct: (s: Snapshot, h: Route) => Hit;
  shadow: (s: Snapshot, k: Key, i: number) => Snapshot;
  remove: (s: Snapshot, k: Key) => Snapshot;
  empty: () => Key;
  prepend: (byte: number, tail: Key) => Key;
  book: () => Book;
  cons: (key: Key, position: number, tail: Book) => Book;
  index: (book: Book) => Index;
  pool: (book: Book, end: number) => { readonly value: Pool };
  find: (pool: Pool, key: Key) => { readonly value: number };
  prepare: (pool: Pool, id: number, ix: Index) => Binding;
  refresh: (bound: Binding, ix: Index) => Binding;
  read: (bound: Binding) => Hit;
  named: (ix: Index, key: Key) => Hit;
  by_id: (pool: Pool, id: number, ix: Index) => Hit;
};

// constants

const WARMUP = 2;
const SAMPLES = 7;
const REPEATS = 100;

// functions

const getTimed = <T>(action: () => T) => {
  const start = performance.now();
  const value = action();
  return { ms: performance.now() - start, value };
};

const getMedian = (xs: readonly number[]) =>
  xs.toSorted((a, b) => a - b)[Math.floor(xs.length / 2)]!;

// side effects

const [input] = getArgs("INPUT");
const text = readFileSync(input, "utf8");
const names = input.endsWith(".bendtt")
  ? Array.from(text.matchAll(/^(?:opaque )?(\S+) : /gm), match => match[1]!)
  : text.replace(/\r?\n$/, "").split(/\r?\n/);
if (names.length === 0 || names.length > 0x3fffffff) throw Error("Expected 1 to 2^30 - 1 names");
const tmp = mkdtempSync(join(import.meta.dir, ".measure-"));
try {
  const js = join(tmp, "names.mjs");
  run(getBend(join(import.meta.dir, "names.bend"), js));
  const lib: Library = (await import(pathToFileURL(js).href)).default;
  const keys = names.map(name => Buffer.from(name).reduceRight(
    (tail, byte) => lib.prepend(byte, tail), lib.empty()));
  const book = keys.reduceRight((tail, key, i) => lib.cons(key, i, tail), lib.book());
  // A deterministic permutation visits each position exactly once, for any length.
  const order = Array.from(keys.keys()).sort((a, b) =>
    (Math.imul(a, 0x9e3779b1) >>> 0) - (Math.imul(b, 0x9e3779b1) >>> 0));
  const rounds = Array.from({ length: REPEATS });
  const samples = Array.from({ length: WARMUP + SAMPLES }, () => {
    const index = getTimed(() => lib.index(book));
    const pool = getTimed(() => lib.pool(book, keys.length * 4).value);
    const ids = getTimed(() => keys.map(k => lib.find(pool.value, k).value));
    const snapshot = getTimed(() => lib.snapshot(pool.value, book));
    const handles = getTimed(() => ids.value.map(id => lib.handle(id)));
    const direct = getTimed(() => rounds.reduce<number>((total) =>
      order.reduce((s, i) => s + lib.direct(snapshot.value, handles.value[i]!).value.v.i, total), 0));
    const editRead = getTimed(() => order.reduce((sum, i) => {
      const next = lib.shadow(snapshot.value, keys[i]!, i);
      const restored = lib.remove(next, keys[i]!);
      return sum + lib.direct(next, handles.value[i]!).value.v.i + lib.direct(restored, handles.value[i]!).value.v.i;
    }, 0));
    const prepared = getTimed(() => ids.value.map(id => lib.prepare(pool.value, id, index.value)));
    const named = getTimed(() => order.reduce((s, i) => s + lib.named(index.value, keys[i]!).value.v.i, 0));
    const byId = getTimed(() => order.reduce((s, i) => s + lib.by_id(pool.value, ids.value[i]!, index.value).value.v.i, 0));
    const bound = getTimed(() => rounds.reduce<number>((total) =>
      order.reduce((s, i) => s + lib.read(prepared.value[i]!).value.v.i, total), 0));
    const refresh = getTimed(() => order.reduce((s, i) =>
      s + lib.read(lib.refresh(prepared.value[i]!, index.value)).value.v.i, 0));
    return {
      times: { index: index.ms, pool: pool.ms, ids: ids.ms, prepare: prepared.ms,
        snapshot: snapshot.ms, handles: handles.ms, direct: direct.ms / REPEATS, editRead: editRead.ms,
        named: named.ms, byId: byId.ms, bound: bound.ms / REPEATS, refresh: refresh.ms },
      sum: direct.value + editRead.value + named.value + byId.value + bound.value + refresh.value,
    };
  }).slice(WARMUP);
  console.log(`Bun ${Bun.version}, ${keys.length} names, ${new Set(names).size} distinct, ${SAMPLES} samples`);
  console.log("Median microseconds per entry");
  for (const stage of Object.keys(samples[0]!.times) as (keyof (typeof samples)[number]["times"])[]) {
    const ms = getMedian(samples.map(sample => sample.times[stage]));
    console.log(stage, (ms * 1000 / keys.length).toFixed(4));
  }
  console.log("Checksum", samples.reduce((sum, s) => sum + s.sum, 0));
} finally {
  rmSync(tmp, { recursive: true, force: true });
}
