// bun tools/fast-compiler/native.ts INPUT
// Assemble the Bend-generated instruction lists and time private epochs.
// Input is one spelling per line or a .bendtt Book. Times exclude staging.

// imports

import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { getArgs, getBend, run } from "../../src/Shared/shared.ts";

// types

type List<T> = { $: "Nil" } | { $: "Con"; head: T; tail: List<T> };
type Code = List<Instr>;
type Instr = {
  $: string; n: number; i: number; l: number; x: number; offset: number;
  op: { $: string }; bt: { $: string }; body: Code;
};
type Func = { typeidx: number; locals: number; body: Code };
type Library = {
  functions: (d: number, full: boolean) => { $: "None" } | { $: "Some"; value: List<Func> };
};
export type Exports = {
  memory: WebAssembly.Memory;
  build: (end: number) => number;
  find: (at: number, len: number, insert: number) => number;
  edit: (id: number, row: number) => number;
  read: (end: number) => number;
  replace: (row: number, end: number) => number;
  probe: (end: number) => number;
};

type Epoch = {
  bytes: Uint8Array<ArrayBuffer>; names: string[]; d: number; n: number; pages: number; end: number;
  e: Exports; mem: Uint8Array<ArrayBuffer>; words: Uint32Array<ArrayBuffer>; full: boolean;
};

// constants

export const SYMBOLS = ["find", "edit", "build", "read", "replace", "probe"];

const OPS: Record<string, number> = {
  eq: 0x46, ne: 0x47, lt_u: 0x49, gt_u: 0x4b, le_u: 0x4d, ge_u: 0x4f,
  add: 0x6a, sub: 0x6b, and: 0x71, or: 0x72, shl: 0x74, shr_u: 0x76,
};

// functions

const uleb = (n: number): number[] => n < 128 ? [n] : [128 | (n & 127), ...uleb(n >>> 7)];

const sleb = (n: number): number[] => n >= -64 && n < 64 ? [n & 127] : [128 | (n & 127), ...sleb(n >> 7)];

const block = (xs: number[]) => [...uleb(xs.length), ...xs];

const encode = (x: Instr): number[] => {
  switch (x.$) {
    case "Wasm.Instr.const": return [0x41, ...sleb(x.n | 0)];
    case "Wasm.Instr.local_get": return [0x20, ...uleb(x.i)];
    case "Wasm.Instr.local_set": return [0x21, ...uleb(x.i)];
    case "Wasm.Instr.local_tee": return [0x22, ...uleb(x.i)];
    case "Wasm.Instr.op": {
      const op = OPS[x.op.$.slice(8)];
      if (op === undefined) throw Error(x.op.$);
      return [op];
    }
    case "Wasm.Instr.eqz": return [0x45];
    case "Wasm.Instr.load": return [0x28, 2, ...uleb(x.offset)];
    case "Wasm.Instr.load8_u": return [0x2d, 0, ...uleb(x.offset)];
    case "Wasm.Instr.store": return [0x36, 2, ...uleb(x.offset)];
    case "Wasm.Instr.block":
    case "Wasm.Instr.loop":
      return [x.$ === "Wasm.Instr.block" ? 2 : 3, x.bt.$ === "Wasm.Blocktype.i32" ? 0x7f : 0x40, ...body(x.body)];
    case "Wasm.Instr.br": return [0x0c, ...uleb(x.l)];
    case "Wasm.Instr.br_if": return [0x0d, ...uleb(x.l)];
    case "Wasm.Instr.call": return [0x10, ...uleb(x.x)];
    default: throw Error(x.$);
  }
};

const body = (code: Code): number[] => {
  const bytes: number[] = [];
  for (let c = code; c.$ === "Con"; c = c.tail) bytes.push(...encode(c.head));
  return [...bytes, 11];
};

// Sum resolved IDs from a second copy of the input without host crossings.
const probe = (base: number) => [
  3, 0x40, 0x20, 1,
  0x20, 0, 0x41, 4, 0x6b, 0x22, 0, 0x28, 2, ...uleb(base), 0x22, 2,
  0x20, 0, 0x28, 2, ...uleb(base + 4), 0x20, 2, 0x6b, 0x41, 0, 0x10, 0,
  0x6a, 0x21, 1, 0x20, 0, 0x0d, 0, 11, 0x20, 1, 11,
];

const getBytes = (g: Library, d: number, pages: number, full: boolean) => {
  const bundle = g.functions(d, full);
  if (bundle.$ === "None") throw Error("Invalid column stride");
  const funcs: number[][] = [];
  const types: number[] = [];
  for (let xs = bundle.value; xs.$ === "Con"; xs = xs.tail) {
    types.push(xs.head.typeidx);
    funcs.push([xs.head.locals, ...body(xs.head.body)]);
  }
  types.push(0);
  funcs.push([2, ...probe(10 * d)]);
  const bytes = Uint8Array.from([
    0, 97, 115, 109, 1, 0, 0, 0,
    1, ...block([3, ...[1, 2, 3].flatMap(n => [0x60, n, ...Array<number>(n).fill(127), 1, 127])]),
    3, ...block([types.length, ...types]),
    5, ...block([1, 0, ...uleb(pages)]),
    7, ...block([7, ...block([...Buffer.from("memory")]), 2, 0,
      ...SYMBOLS.flatMap((name, i) => [...block([...Buffer.from(name)]), 0, i])]),
    10, ...block([6, ...funcs.map(([n, ...xs]) => block([1, n!, 127, ...xs])).flat()]),
  ]);
  return bytes;
};

const report = (label: string, n: number, action: () => number) => {
  const count = Math.ceil(100_000 / n);
  let checksum = 0;
  const samples = Array.from({ length: 21 }, () => {
    const t = performance.now();
    for (let j = 0; j < count; j++) checksum = (checksum + action()) | 0;
    return (performance.now() - t) / count;
  }).slice(6).toSorted((a, b) => a - b);
  console.log(label, samples[7]!.toFixed(6), "ms", (1e6 * samples[7]! / n).toFixed(2), "ns/key", checksum);
};

const getEpoch = (g: Library, names: string[], failedMs?: number): Epoch => {
  const n = names.length;
  const d = Math.max(32, 4 * 2 ** Math.ceil(Math.log2(n + 1)));
  const size = names.reduce((a, s) => a + Buffer.byteLength(s), 0);
  const pages = Math.ceil((11 * d + 2 * size) / 65536);
  if (!n || d > 2 ** 28 || 11 * d + 2 * size >= 2 ** 32) throw Error("Input outside private layout");
  const full = failedMs !== undefined;
  const bytes = getBytes(g, d, pages, full);
  const e = new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports as Exports;
  const mem = new Uint8Array(e.memory.buffer);
  const words = new Uint32Array(mem.buffer);
  let p = 11 * d;
  for (const [i, name] of names.entries()) {
    words[8 * d / 4 + i] = p;
    words[10 * d / 4 + i] = p + size;
    p += Buffer.from(name).copy(mem, p);
  }
  words[8 * d / 4 + n] = p;
  words[10 * d / 4 + n] = p + size;
  mem.copyWithin(p, 11 * d, p);
  const end = 4 * n;
  const t = performance.now();
  const accepted = e.build(end);
  const elapsed = performance.now() - t;
  if (!accepted) {
    if (failedMs !== undefined) throw Error("Build declined");
    console.log("Sampled build declined after", elapsed, "ms. Retrying with complete spelling hash.");
    return getEpoch(g, names, elapsed);
  }
  console.log("first build including failed attempts, excluding staging and instantiation", elapsed + (failedMs ?? 0), "ms");
  return { bytes, names, d, n, pages, end, e, mem, words, full };
};

const measure = ({ names, d, n, pages, end, e, mem, words }: Epoch) => {
  const rebuild = () => {
    // Clear only roots and visible state. New allocations overwrite all payloads.
    mem.fill(0, 0, d + 4);
    words[2 * d / 4] = 0;
    words[3 * d / 4] = 0;
    mem.fill(0, 4 * d, 6 * d);
    return e.build(end);
  };
  const first = new Map<string, number>();
  for (let i = n - 1; i >= 0; i--) first.set(names[i]!, i + 1);
  const ids = words.subarray(9 * d / 4, 9 * d / 4 + n);
  console.log(n, "names", first.size, "distinct", 8 * d, "reserved index bytes", pages, "total pages");
  console.log("visible row mismatches", names.filter((s, i) => words[(4 * d + ids[i]!) / 4] !== first.get(s)).length);
  console.log("probe and built sums", e.probe(end), ids.reduce((a, b) => (a + b) | 0, 0));
  report("reset + build", n, rebuild);
  report("resolve", n, () => e.probe(end));
  // Alter only the second copy. 0xff cannot begin a valid UTF-8 name.
  // Long keys keep the same suffix, so this also exercises collision rejection.
  for (let i = 0; i < n; i++) {
    const q = words[10 * d / 4 + i]!;
    if (q < words[10 * d / 4 + i + 1]!) mem[q] = 255;
  }
  report("prefix changed", n, () => e.probe(end));
  report("read in order", n, () => e.read(end));
  // Shuffle use sites only. The dictionary and its immutable input stay put.
  let seed = 17;
  for (let i = n - 1; i > 0; i--) {
    seed = (Math.imul(1664525, seed) + 1013904223) >>> 0;
    const j = Math.floor(seed * (i + 1) / 2 ** 32);
    const tmp = ids[i]!;
    ids[i] = ids[j]!;
    ids[j] = tmp;
  }
  report("read shuffled", n, () => e.read(end));
  // Include the host crossing for one-at-a-time incremental edits.
  const stride = Math.max(1, Math.floor(n / 1024));
  const sample = ids.filter((_, i) => i % stride === 0);
  report("push + pop", sample.length, () => {
    let sum = 0;
    for (const id of sample) {
      sum += e.edit(id, n + 1);
      sum += e.edit(id, 0);
    }
    return sum;
  });
  console.log("restored row sum, expected", e.read(end), names.reduce((a, k) => (a + first.get(k)!) | 0, 0));
  let row = 1;
  report("replace", n, () => e.replace(++row, end));
  console.log("read after replacements, expected", e.read(end), Math.imul(row, n));
};

export const getWorkload = async (input: string) => {
  const text = readFileSync(input, "utf8");
  const names = input.endsWith(".bendtt")
    ? Array.from(text.matchAll(/^(?:opaque )?(\S+) : /gm), m => m[1]!)
    : text.replace(/\r?\n$/, "").split(/\r?\n/);
  const tmp = mkdtempSync(join(import.meta.dir, ".native-"));
  try {
    const js = join(tmp, "native.mjs");
    run(getBend(join(import.meta.dir, "../../src/Compiler/Fast/Native/impl.bend"), js));
    return getEpoch((await import(pathToFileURL(js).href)).default, names);
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
};

// side effects

if (import.meta.main) {
  const [input] = getArgs("INPUT");
  measure(await getWorkload(input));
}
