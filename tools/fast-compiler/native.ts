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

// In row mode query only keys in an accepted build. No refused probe may reach the load.
const probe = (base: number, rows: number) => [
  3, 0x40, 0x20, 1,
  0x20, 0, 0x41, 4, 0x6b, 0x22, 0, 0x28, 2, ...uleb(base), 0x22, 2,
  0x20, 0, 0x28, 2, ...uleb(base + 4), 0x20, 2, 0x6b, 0x41, 0, 0x10, 0,
  ...(rows ? [0x28, 2, ...uleb(rows)] : []),
  0x6a, 0x21, 1, 0x20, 0, 0x0d, 0, 11, 0x20, 1, 11,
];

export const getBytes = (g: Library, d: number, pages: number, full: boolean, rows = false) => {
  const bundle = g.functions(d, full);
  if (bundle.$ === "None") throw Error("Invalid column stride");
  const funcs: number[][] = [];
  const types: number[] = [];
  for (let xs = bundle.value; xs.$ === "Con"; xs = xs.tail) {
    types.push(xs.head.typeidx);
    funcs.push([xs.head.locals, ...body(xs.head.body)]);
  }
  types.push(0);
  funcs.push([2, ...probe(10 * d, rows ? 4 * d : 0)]);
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

// Join valid UTF-8 input once. Byte counts are UTF-16 lengths only for ASCII.
export const getArena = (names: string[], base: number, text = names.join("")) => {
  const bytes = Buffer.from(text);
  const ascii = text.length === bytes.length;
  const offsets = new Uint32Array(names.length + 1);
  let at = base;
  for (let i = 0; i < names.length; i++) {
    offsets[i] = at;
    at += ascii ? names[i]!.length : Buffer.byteLength(names[i]!);
  }
  offsets[names.length] = at;
  return { bytes, offsets };
};

// A definition ordinal already has a handle in column 9 after build.
// Only stage another copy for workloads that resolve independent spellings.
export const stageQueries = (e: Exports, d: number, keys: ReturnType<typeof getArena>) => {
  new Uint32Array(e.memory.buffer).set(keys.offsets, 10 * d / 4);
  new Uint8Array(e.memory.buffer).set(keys.bytes, keys.offsets[0]!);
};

export const stage = (e: Exports, d: number, defs: ReturnType<typeof getArena>, keys?: ReturnType<typeof getArena>) => {
  const mem = new Uint8Array(e.memory.buffer);
  const words = new Uint32Array(mem.buffer);
  words.set(defs.offsets, 8 * d / 4);
  mem.set(defs.bytes, 11 * d);
  if (keys) stageQueries(e, d, keys);
};

// Make a second query stream with the same spellings at distinct addresses.
export const getKeys = (arena: ReturnType<typeof getArena>, d: number, e?: Exports) => {
  const size = arena.bytes.length;
  const offsets = e ? new Uint32Array(e.memory.buffer, 10 * d, arena.offsets.length)
    : new Uint32Array(arena.offsets.length);
  for (let i = 0; i < offsets.length; i++) offsets[i] = arena.offsets[i]! + size;
  return { bytes: arena.bytes, offsets };
};

// Encode straight into the final Wasm span. Avoid a second JS string table
// and two temporary offset columns on a fresh string-based request.
export const stageText = (e: Exports, d: number, names: string[], text: string) => {
  const mem = Buffer.from(e.memory.buffer);
  const words = new Uint32Array(mem.buffer);
  const base = 11 * d;
  const size = mem.write(text, base);
  const ascii = size === text.length;
  let at = base;
  for (let i = 0; i < names.length; i++) {
    words[2 * d + i] = at;
    words[10 * d / 4 + i] = at + size;
    at += ascii ? names[i]!.length : Buffer.byteLength(names[i]!);
  }
  words[2 * d + names.length] = at;
  words[10 * d / 4 + names.length] = at + size;
  mem.copyWithin(at, base, at);
  return { mem, words };
};

export const getLayout = (names: string[]) => {
  const n = names.length;
  const d = Math.max(32, 4 * 2 ** Math.ceil(Math.log2(n + 1)));
  if (!n || d > 2 ** 28) throw Error("Input outside private layout");
  const text = names.join("");
  const size = 11 * d + 2 * Buffer.byteLength(text);
  if (size >= 2 ** 32) throw Error("Input outside private layout");
  return { text, n, d, pages: Math.ceil(size / 65536) };
};

const getEpoch = (g: Library, names: string[], layout = getLayout(names), failedMs?: number): Epoch => {
  const { n, d, text, pages } = layout;
  const full = failedMs !== undefined;
  const bytes = getBytes(g, d, pages, full);
  const e = new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports as Exports;
  const { mem, words } = stageText(e, d, names, text);
  const end = 4 * n;
  const t = performance.now();
  const accepted = e.build(end);
  const elapsed = performance.now() - t;
  if (!accepted) {
    if (failedMs !== undefined) throw Error("Build declined");
    console.log("Sampled build declined after", elapsed, "ms. Retrying with complete spelling hash.");
    return getEpoch(g, names, layout, elapsed);
  }
  console.log("first build including failed attempts, excluding staging and instantiation", elapsed + (failedMs ?? 0), "ms");
  return { bytes, names, d, n, pages, end, e, mem, words, full };
};

// Private reuse with no live reader. New allocations overwrite payloads.
// Only heads, allocation cursors, visible rows and history heads need clearing.
export const reset = (mem: Uint8Array, words: Uint32Array, d: number) => {
  mem.fill(0, 0, d + 4);
  words[2 * d / 4] = 0;
  words[3 * d / 4] = 0;
  mem.fill(0, 4 * d, 6 * d);
};

export const shuffle = (ids: Uint32Array) => {
  let seed = 17;
  for (let i = ids.length - 1; i > 0; i--) {
    seed = (Math.imul(1664525, seed) + 1013904223) >>> 0;
    const j = Math.floor(seed * (i + 1) / 2 ** 32);
    const tmp = ids[i]!;
    ids[i] = ids[j]!;
    ids[j] = tmp;
  }
};

const measure = ({ names, d, n, pages, end, e, mem, words }: Epoch) => {
  const first = new Map<string, number>();
  for (let i = n - 1; i >= 0; i--) first.set(names[i]!, i + 1);
  const ids = words.subarray(9 * d / 4, 9 * d / 4 + n);
  console.log(n, "names", first.size, "distinct", 8 * d, "reserved index bytes", pages, "total pages");
  console.log("visible row mismatches", names.filter((s, i) => words[(4 * d + ids[i]!) / 4] !== first.get(s)).length);
  console.log("probe and built sums", e.probe(end), ids.reduce((a, b) => (a + b) | 0, 0));
  report("reset + build", n, () => {
    reset(mem, words, d);
    return e.build(end);
  });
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
  shuffle(ids);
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

export const getNames = (input: string) => {
  if (!input.endsWith(".bendtt")) return readFileSync(input, "utf8").replace(/\r?\n$/, "").split(/\r?\n/);
  // The exporter starts declarations in column zero. Skip indented terms
  // without decoding them or retaining slices of the whole book.
  const data = readFileSync(input);
  const marker = Buffer.from(" : ");
  const names: string[] = [];
  for (let i = 0; i < data.length;) {
    const newline = data.indexOf(10, i);
    const end = newline < 0 ? data.length : newline;
    if (data[i]! > 32) {
      const at = data.subarray(i, end).indexOf(marker);
      if (at > 0) {
        const name = /^(?:opaque )?(\S+)$/.exec(data.toString("utf8", i, i + at));
        if (name) names.push(name[1]!);
      }
    }
    i = end + 1;
  }
  return names;
};

export const getLibrary = async (): Promise<Library> => {
  const tmp = mkdtempSync(join(import.meta.dir, ".native-"));
  try {
    const js = join(tmp, "native.mjs");
    run(getBend(join(import.meta.dir, "../../src/Compiler/Fast/Native/impl.bend"), js));
    return (await import(pathToFileURL(js).href)).default;
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
};

export const getWorkload = async (input: string) => getEpoch(await getLibrary(), getNames(input));

// side effects

if (import.meta.main) {
  const [input] = getArgs("INPUT");
  measure(await getWorkload(input));
}
