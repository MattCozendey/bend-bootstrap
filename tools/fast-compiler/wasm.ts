// bun tools/fast-compiler/wasm.ts src/main.wasm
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
  return { ms, bytes: Buffer.from(bytes) };
};

// Rotate first place so each method runs at different points in the warmup.
const getMedians = (module: WebAssembly.Module, inputs: readonly Uint8Array[], expected: Buffer) => {
  const rounds = Array.from({ length: WARMUP + SAMPLES }, (_, r) =>
    inputs.map((_, j) => {
      const i = (r + j) % inputs.length;
      const { ms, bytes } = getRun(module, inputs[i]!);
      if (!bytes.equals(expected)) throw Error(`Unexpected output from method ${i}`);
      return { i, ms };
    })).slice(WARMUP).flat();
  return inputs.map((_, i) => rounds.filter(x => x.i === i)
    .map(x => x.ms).toSorted((a, b) => a - b)[Math.floor(SAMPLES / 2)]!.toFixed(4));
};

// side effects

const [compiler] = getArgs("COMPILER.wasm");
const host = new WebAssembly.Module(readFileSync(compiler));
const tmp = mkdtempSync(join(import.meta.dir, ".wasm-"));
try {
  const book = join(tmp, "runsnap.bendtt");
  const output = join(tmp, "runsnap.book");
  run(getBend(join(import.meta.dir, "runsnap.bend"), book));
  run(getLake(["lean", "src/Book/scripts/Write.lean"], { BOOK: book, OUTPUT: output }));
  const module = new WebAssembly.Module(getRun(host, readFileSync(output)).bytes);
  console.log(`Bun ${Bun.version}, median ms, ${SAMPLES} samples`);
  console.log("defs reads named dense scanOnce indexOnce");
  for (const size of [1, 8, 32, 128]) {
    const key = Math.ceil(size / 2);
    const defs = Array.from({ length: size }, (_, i) => i + 1);
    for (const count of [1, 32, 255]) {
      const inputs = [0, 1, 2, 3].map(m => Uint8Array.of(m, count, key, ...defs));
      console.log(size, count, ...getMedians(module, inputs, Buffer.alloc(count, key)));
    }
  }
} finally {
  rmSync(tmp, { recursive: true, force: true });
}
