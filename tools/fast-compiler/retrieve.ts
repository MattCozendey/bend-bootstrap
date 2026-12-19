// bun tools/fast-compiler/retrieve.ts INPUT COMPILER.wasm
// Same wire format and output on both paths. The scan runs in the supplied
// compiler's generated Wasm. The index runs the Bend-generated native bundle.
// Timings include fresh instantiation, input staging, build, queries and output.
// File reading, test-data generation and compiling both modules happen once.

// imports

import { readFileSync } from "node:fs";
import { getArgs } from "../../src/Shared/shared.ts";
import { getBook, getResult } from "./fixture.ts";
import {
  getArena, getBytes, getKeys, getLayout, getLibrary, getNames, reset,
  shuffle, stage, stageQueries, stageText, type Exports,
} from "./native.ts";

// functions

const getRows = (module: WebAssembly.Module, data: Buffer, d: number) => {
  const e = new WebAssembly.Instance(module).exports as Exports;
  const words = new Uint32Array(e.memory.buffer);
  const mem = new Uint8Array(e.memory.buffer);
  const n = data[0]!;
  let p = 10 * d;
  let j = 1;
  for (let i = 0; i < n; i++) {
    words[2 * d + i] = p;
    const end = j + 1 + data[j]!;
    for (j++; j < end; j++) mem[p++] = data[j]!;
  }
  words[2 * d + n] = p;
  if (!e.build(n * 4)) return undefined;
  const out = Buffer.alloc(data[j++]!);
  mem.set(data.subarray(j), p);
  for (let i = 0; i < out.length; i++) {
    const len = mem[p++]!;
    const id = e.find(p, len, 0);
    if (id === -1) return undefined;
    out[i] = words[d + id / 4]!;
    p += len;
  }
  return out;
};

// Rotate the first method, keep all outputs live and validate outside the timer.
const measure = <T>(methods: (() => T)[], valid: (out: T) => boolean, repeat = 1) => {
  const times = methods.map(() => [] as number[]);
  for (let r = 0; r < 20; r++) {
    for (let j = 0; j < methods.length; j++) {
      const i = (r + j) % methods.length;
      const t = performance.now();
      const out = methods[i]!();
      const ms = performance.now() - t;
      if (!valid(out)) throw Error("Unexpected visible rows in method " + i);
      if (r >= 7) times[i]!.push(ms / repeat);
    }
  }
  console.log(...times.map(xs => xs.sort((a, b) => a - b)[6]!.toFixed(6)));
};

// side effects

const [input, compiler] = getArgs("INPUT", "COMPILER.wasm");
const loading = performance.now();
const names = getNames(input);
console.log("Read input and extract", names.length, "names ms", (performance.now() - loading).toFixed(6));
const lib = await getLibrary();
const scan = new WebAssembly.Module(getResult(new WebAssembly.Module(readFileSync(compiler)), getBook("retrieve.bend")));
console.log("Bun", Bun.version, "median ms of 13, fresh instance, self-hosted scan | native");
const sample = names.filter(s => Buffer.byteLength(s) <= 255);
for (const n of [1, 8, 32, 128]) {
  if (sample.length < n) continue;
  const defs = Array.from({ length: n }, (_, i) => sample[Math.floor(i * sample.length / n)]!);
  const d = Math.max(32, 4 * 2 ** Math.ceil(Math.log2(n + 1)));
  const module = new WebAssembly.Module(getBytes(lib, d, 2, false));
  let thorough: WebAssembly.Module | undefined;
  for (const count of [1, 16]) {
    const keys = Array.from({ length: count }, (_, i) => defs[Math.floor((i + 0.5) * n / count)]!);
    if (count > 1) {
      keys[0] = keys[1]!;
      keys[2] = "";
    }
    const wire = [defs, keys].flatMap(xs => [Buffer.of(xs.length),
      ...xs.map(s => Buffer.concat([Buffer.of(Buffer.byteLength(s)), Buffer.from(s)]))]);
    const data = Buffer.concat(wire);
    const expected = Buffer.from(keys.map(s => defs.indexOf(s) + 1));
    if (!getRows(module, data, d)) thorough ??= new WebAssembly.Module(getBytes(lib, d, 2, true));
    process.stdout.write(n + " defs " + count + " queries ");
    measure([
      () => getResult(scan, data),
      () => getRows(module, data, d) ?? getRows(thorough!, data, d),
    ], out => out?.equals(expected) ?? false);
  }
}

// For the full workload every definition is also a query at a different address.
// Measure the old per-name staging, bulk staging and pre-encoded parser output.
// The two incremental cases use the same index and the same push/pop transaction.
const { n, d, text, pages } = getLayout(names);
const arena = getArena(names, 11 * d, text);
const size = arena.bytes.length;
const keys = getKeys(arena, d);
const t = performance.now();
let module = new WebAssembly.Module(getBytes(lib, d, pages, false, true));
const getIndex = (mode: "per-key" | "bulk" | "direct" | "packed" | "ordinals", reuse?: Exports) => {
  const e = reuse ?? new WebAssembly.Instance(module).exports as Exports;
  if (reuse) reset(new Uint8Array(e.memory.buffer), new Uint32Array(e.memory.buffer), d);
  if (mode === "per-key") {
    const mem = new Uint8Array(e.memory.buffer);
    const words = new Uint32Array(e.memory.buffer);
    let at = 11 * d;
    for (let i = 0; i < n; i++) {
      words[2 * d + i] = at;
      words[10 * d / 4 + i] = at + size;
      at += Buffer.from(names[i]!).copy(mem, at);
    }
    words[2 * d + n] = at;
    words[10 * d / 4 + n] = at + size;
    mem.copyWithin(at, 11 * d, at);
  } else if (mode === "bulk") {
    const defs = getArena(names, 11 * d);
    stage(e, d, defs, getKeys(defs, d, e));
  } else if (mode === "direct") {
    stageText(e, d, names, names.join(""));
  } else {
    stage(e, d, arena, mode === "packed" ? keys : undefined);
  }
  return e.build(4 * n) ? e : undefined;
};

let live = getIndex("packed");
if (!live) {
  console.log("Sampled build refused. Warm medians use the full hash.");
  module = new WebAssembly.Module(getBytes(lib, d, pages, true, true));
  live = getIndex("packed");
  if (!live) throw Error("Full hash also declined");
}
const firstRead = live.probe(4 * n);
console.log(n, "names, one-time assembly + compile + instance + packed staging + build + query ms",
  (performance.now() - t).toFixed(6));
const first = new Map<string, number>();
for (let i = n - 1; i >= 0; i--) first.set(names[i]!, i + 1);
const sum = names.reduce((a, s) => (a + first.get(s)!) | 0, 0);
if (firstRead !== sum || live.read(4 * n) !== sum) throw Error("Incorrect initial lookup");
const e = live;
console.log("stage + build + read ms, fresh per-key | fresh bulk | fresh direct | fresh packed | reused direct | reused packed");
measure([
  () => getIndex("per-key")!.probe(4 * n),
  () => getIndex("bulk")!.probe(4 * n),
  () => getIndex("direct")!.probe(4 * n),
  () => getIndex("packed")!.probe(4 * n),
  () => getIndex("direct", e)!.probe(4 * n),
  () => getIndex("packed", e)!.probe(4 * n),
], x => x === sum);
// A caller holding definition ordinals can consume the handles that build
// already emitted. No comparison, staging of spelling queries or second walk
// of the directory. A resident rebuild borrows an unchanged spelling arena.
console.log("known ordinals ms, fresh packed | reused packed | resident arena");
measure([
  () => getIndex("ordinals")!.read(4 * n),
  () => getIndex("ordinals", e)!.read(4 * n),
  () => {
    reset(new Uint8Array(e.memory.buffer), new Uint32Array(e.memory.buffer), d);
    if (!e.build(4 * n)) throw Error("Resident rebuild declined");
    return e.read(4 * n);
  },
], x => x === sum);
// Resolve external use sites once in an order unrelated to insertion.
// Include staging and JS-to-Wasm calls in the preparation cost. Prepared
// readers use only stable handles and see the current top binding after edits.
const order = Uint32Array.from({ length: n }, (_, i) => i);
shuffle(order);
const sites = Array.from(order, i => names[i]!);
const queries = getArena(sites, 11 * d + size);
const ids = new Uint32Array(e.memory.buffer, 9 * d, n);
console.log("shuffled use sites ms, stage + resolve | stage + prepare + read");
measure([
  () => {
    stageQueries(e, d, queries);
    return e.probe(4 * n);
  },
  () => {
    stageQueries(e, d, queries);
    for (let i = 0; i < n; i++) {
      const p = queries.offsets[i]!;
      const handle = e.find(p, queries.offsets[i + 1]! - p, 0);
      if (handle <= 0) throw Error("Declared name unresolved");
      ids[i] = handle;
    }
    return e.read(4 * n);
  },
], x => x === sum);
const rows = new Uint32Array(e.memory.buffer, 4 * d, d / 4);
for (let i = 0; i < n; i++) {
  if (rows[ids[i]! / 4] !== first.get(sites[i]!)) throw Error("Incorrect prepared site " + i);
}
const id = ids[0]!;
console.log("push + shuffled read + pop ms per transaction, resolve again | prepared");
for (const limit of new Set([1, Math.min(64, n), n])) {
  let expected = 0;
  for (let i = 0; i < limit; i++) {
    const name = sites[i]!;
    expected = (expected + (name === sites[0] ? n + 1 : first.get(name)!)) | 0;
  }
  const repeat = Math.ceil(100_000 / limit);
  process.stdout.write("reads " + limit + " ");
  measure([e.probe, e.read].map(read => () => {
    let total = 0;
    for (let i = 0; i < repeat; i++) {
      if (!e.edit(id, n + 1)) throw Error("Push declined");
      total = (total + read(4 * limit)) | 0;
      if (!e.edit(id, 0)) throw Error("Pop declined");
    }
    return total;
  }), x => x === Math.imul(repeat, expected), repeat);
  if (e.read(4 * n) !== sum) throw Error("Previous binding was not restored");
}
