// bun tools/fast-compiler/packed.ts INPUT
// INPUT is a .bendtt file or one name per line. The pinned Bend JS backend
// runs construction, lookup and persistent edits. A separate Wasm loop times
// the emitted load and store on the same handles in private linear memory.
// It excludes interning, history management, snapshot publication and FFI.

// imports

import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { getArgs, getBend, run } from "../../src/Shared/shared.ts";

// types

type Key = { readonly kind: "key" };
type Book = { readonly kind: "book" };
type Store = { readonly kind: "store" };
type Result<T> = { readonly $: "Some"; readonly value: T } | { readonly $: "None" };
type Code = {
  readonly head: { readonly $: "Wasm.Instr.load" | "Wasm.Instr.store"; readonly offset: number };
  readonly tail: { readonly $: string };
};
type Library = {
  key: () => Key;
  prepend: (b: number, k: Key) => Key;
  empty: () => Book;
  cons: (k: Key, i: number, ds: Book) => Book;
  build: (ds: Book) => Result<Store>;
  find: (s: Store, k: Key) => Result<number>;
  read: (s: Store, id: number) => number;
  change: (s: Store, id: number, row: number) => Result<Store>;
  load_op: (base: number) => Code;
  store_op: (base: number) => Code;
};
type Kernel = {
  memory: WebAssembly.Memory;
  reads: (bytes: number) => number;
  writes: (bytes: number) => number;
};

// constants

const I32 = 0x7f;
const GET = 0x20;
const SET = 0x21;
const TEE = 0x22;
const CONST = 0x41;
const ADD = 0x6a;
const SUB = 0x6b;
const LOAD = 0x28;
const STORE = 0x36;
const LOOP = 0x03;
const BR_IF = 0x0d;
const END = 0x0b;

// functions

const getValue = <T>(r: Result<T>) => {
  if (r.$ === "None") throw Error("Packed path declined");
  return r.value;
};

const getTimed = <T>(f: () => T) => {
  const t = performance.now();
  const value = f();
  return { value, ms: performance.now() - t };
};

const getUleb = (x: number): number[] => x < 128 ? [x] : [128 | (x & 127), ...getUleb(x >>> 7)];

const getBlock = (xs: number[]) => [...getUleb(xs.length), ...xs];

const getOp = (code: Code, tag: Code["head"]["$"]) => {
  if (code.head.$ !== tag || code.tail.$ !== "Nil") throw Error("Unexpected column operation");
  return [tag === "Wasm.Instr.load" ? LOAD : STORE, 2, ...getUleb(code.head.offset)];
};

// The first column contains a permuted stream of handles. Address the
// visible rows at a fixed offset. Local 0 counts down in bytes, local 1
// accumulates a checksum. Writes publish the current nonzero byte count.
const getLoop = (body: number[]) => getBlock([
  1, 1, I32,
  LOOP, 0x40,
  GET, 0, CONST, 4, SUB, TEE, 0, LOAD, 2, 0,
  ...body,
  GET, 0, BR_IF, 0, END,
  GET, 1, END,
]);

// side effects

const [input] = getArgs("INPUT");
const text = readFileSync(input, "utf8");
const names = input.endsWith(".bendtt")
  ? Array.from(text.matchAll(/^(?:opaque )?(\S+) : /gm), m => m[1]!)
  : text.replace(/\r?\n$/, "").split(/\r?\n/);
if (!names.length || names.length > 0xfffffff) throw Error("Expected 1 to 2^28 - 1 keys");
const tmp = mkdtempSync(join(import.meta.dir, ".packed-"));
try {
  const js = join(tmp, "packed.mjs");
  run(getBend(join(import.meta.dir, "packed.bend"), js));
  const lib: Library = (await import(pathToFileURL(js).href)).default;
  const keys = names.map(name => Buffer.from(name).reduceRight((t, b) => lib.prepend(b, t), lib.key()));
  const ds = keys.reduceRight((b, k, i) => lib.cons(k, i + 1, b), lib.empty());
  const built = getTimed(() => getValue(lib.build(ds)));
  const found = getTimed(() => keys.map(k => getValue(lib.find(built.value, k))));
  const order = Array.from(keys.keys()).sort((a, b) =>
    (Math.imul(a, 0x9e3779b1) >>> 0) - (Math.imul(b, 0x9e3779b1) >>> 0));
  const ids = order.map(i => found.value[i]!);
  const rows = getTimed(() => ids.map(id => lib.read(built.value, id)));
  const edits = getTimed(() => ids.reduceRight((s, id, i) => getValue(lib.change(s, id, 4 * (i + 1))), built.value));
  const first = new Map(names.map((key, i) => [key, i + 1] as const).reverse());
  console.log("visible row mismatches", rows.value.filter((v, i) => v !== first.get(names[order[i]!]!)).length);
  const bytes = 4 * ids.length;
  const pages = Math.ceil((bytes * 2 + 4) / 65536);
  const load = getOp(lib.load_op(bytes), "Wasm.Instr.load");
  const store = getOp(lib.store_op(bytes), "Wasm.Instr.store");
  const module = new WebAssembly.Module(Uint8Array.from([
    0, 97, 115, 109, 1, 0, 0, 0,
    1, ...getBlock([1, 0x60, 1, I32, 1, I32]),
    3, ...getBlock([2, 0, 0]),
    5, ...getBlock([1, 0, ...getUleb(pages)]),
    7, ...getBlock([3, 6, ...Buffer.from("memory"), 2, 0,
      5, ...Buffer.from("reads"), 0, 0, 6, ...Buffer.from("writes"), 0, 1]),
    10, ...getBlock([2, ...getLoop([...load, GET, 1, ADD, SET, 1]),
      ...getLoop([GET, 0, CONST, 4, ADD, ...store])]),
  ]));
  const kernel = new WebAssembly.Instance(module).exports as Kernel;
  const mem = new Uint32Array(kernel.memory.buffer);
  mem.set(ids);
  ids.forEach((id, i) => { mem[(bytes + id) / 4] = rows.value[i]!; });
  console.log("keys, distinct, native benchmark pages", ids.length, new Set(ids).size, pages);
  console.log("Bend JS ms for build, resolve, read, edit", built.ms, found.ms, rows.ms, edits.ms);
  console.log("first row before/after edits", lib.read(built.value, ids[0]!), lib.read(edits.value, ids[0]!));
  console.log("native read sum, modeled sum", kernel.reads(bytes), rows.value.reduce((s, x) => (s + x) | 0, 0));
  const repeat = Math.ceil(1_000_000 / ids.length);
  for (const op of ["reads", "writes"] as const) {
    const samples = Array.from({ length: 13 }, () => getTimed(() => {
      for (let i = 0; i < repeat; i++) kernel[op](bytes);
    }).ms).slice(4).toSorted((a, b) => a - b);
    console.log(op, samples[4]! * 1e6 / (repeat * ids.length), "ns/op");
  }
  console.log("native write mismatches", ids.filter(id => lib.read(edits.value, id) !== mem[(bytes + id) / 4]).length);
  console.log("post-write sum", kernel.reads(bytes));
} finally {
  rmSync(tmp, { recursive: true, force: true });
}
