// bun tools/fast-compiler/wasm.ts src/main.wasm
// Set PACKED=1 to measure the packed storage model instead.
// Compile the retrieval benchmark with an existing compiler. Each timed
// call gets fresh Wasm memory. Timings cover run, including input decoding,
// data structure construction and output encoding. Nothing is installed.

// imports

import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { join } from "node:path";
import { getArgs, getBend, getLake, run } from "../../src/Shared/shared.ts";

// types

type Exports = {
  readonly memory: WebAssembly.Memory;
  readonly alloc: (size: number) => number;
  readonly run: (at: number, size: number) => number;
};

// constants

const WARMUP = 3;
const SAMPLES = 7;

// functions

const getRun = (module: WebAssembly.Module, data: Uint8Array) => {
  const { alloc, memory, run } = new WebAssembly.Instance(module).exports as Exports;
  const at = alloc(data.length) >>> 0;
  if (at === 0xffffffff) throw Error("Input does not fit");
  new Uint8Array(memory.buffer, at, data.length).set(data);
  const start = performance.now();
  const status = run(at, data.length);
  const ms = performance.now() - start;
  if (status !== 0) throw Error(`Wasm run returned ${status}`);
  const view = new DataView(memory.buffer);
  const bytes = new Uint8Array(memory.buffer, view.getUint32(0, true), view.getUint32(4, true));
  return { ms, pages: memory.buffer.byteLength / 65536, bytes: Buffer.from(bytes) };
};

// Rotate first place so each method runs at different points in the warmup.
const getMedians = (module: WebAssembly.Module, inputs: readonly Uint8Array[], expected: readonly Buffer[]) => {
  const rounds = Array.from({ length: WARMUP + SAMPLES }, (_, r) =>
    inputs.map((_, j) => {
      const i = (r + j) % inputs.length;
      const { ms, pages, bytes } = getRun(module, inputs[i]!);
      if (!bytes.equals(expected[i]!)) throw Error(`Unexpected output from method ${i}`);
      return { i, ms, pages };
    })).slice(WARMUP).flat();
  const times = inputs.map((_, i) => rounds.filter(x => x.i === i)
    .map(x => x.ms).toSorted((a, b) => a - b)[Math.floor(SAMPLES / 2)]!.toFixed(4));
  const pages = inputs.map((_, i) => Math.max(...rounds.filter(x => x.i === i).map(x => x.pages)));
  return [...times, "pages", ...pages];
};

// side effects

const [compiler] = getArgs("COMPILER.wasm");
const packed = process.env.PACKED === "1";
const host = new WebAssembly.Module(readFileSync(compiler));
const tmp = mkdtempSync(join(import.meta.dir, ".wasm-"));
try {
  const book = join(tmp, "runsnap.bendtt");
  const output = join(tmp, "runsnap.book");
  run(getBend(join(import.meta.dir, packed ? "packed-wasm.bend" : "runsnap.bend"), book));
  run(getLake(["lean", "src/Book/scripts/Write.lean"], { BOOK: book, OUTPUT: output }));
  const module = new WebAssembly.Module(getRun(host, readFileSync(output)).bytes);
  console.log(`Bun ${Bun.version}, median ms, ${SAMPLES} samples`);
  console.log(packed ? "defs count scanOnce build build+reads build+edits" : "defs reads named dense scanOnce indexOnce");
  for (const size of [1, 8, 32, 128]) {
    const key = Math.ceil(size / 2);
    const defs = Array.from({ length: size }, (_, i) => i + 1);
    for (const count of packed ? [64] : [1, 32, 255]) {
      const inputs = [0, 1, 2, 3].map(m => Uint8Array.of(m, count, key, ...defs));
      const hit = Buffer.alloc(count, key);
      const expected = packed
        ? [hit, Buffer.of(key), hit, Buffer.concat([Buffer.alloc(count, key + 1), Buffer.of(key)])]
        : [hit, hit, hit, hit];
      console.log(size, count, ...getMedians(module, inputs, expected));
    }
  }
} finally {
  rmSync(tmp, { recursive: true, force: true });
}
