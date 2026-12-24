// The time and memory of the store in a module of our backend (TODO.md, "How to measure a change of the compiler").
//
//   bun trial.ts <module.wasm> [defs, 20000] [runs, 5]
//
// To make the module, from the root of the repository (in WSL on Windows; W is a folder outside it):
//
//   bun bend/bend2/main.ts src/Solver/Store/bench/trial.bend -o W/trial.bendtt
//   sh -c 'ulimit -s 1953125; BUN_JSC_maxPerThreadStackUsage=2000000000 exec bun src/Solver/scripts/book.ts "$@"' -- W/trial.bendtt W/trial.book
//   bun src/Compiler/tests/host.ts src/main.wasm W/trial.book W/trial.wasm
//
// Each phase runs all phases before it too, from a fresh instance, so each row is a sum. With 20,000
// defs the phases after the open take less than the noise of the open.

// imports

import { readFileSync } from "node:fs";

// types

// what the module exports to its host
type Exports = {
  readonly memory: WebAssembly.Memory;
  // the memory of arrays
  readonly flat: WebAssembly.Memory;
  readonly alloc: (size: number) => number;
  readonly run: (at: number, size: number) => number;
};

// flat: the part of mib that is the memory of arrays
type Run = { readonly ms: number; readonly mib: number; readonly flat: number };

type Row = Run & { readonly name: string };

// constants

// the phases of trial.bend in order, and the bits of its checks that each one must give
const PHASES = [
  { name: "make the defs", bits: 0x100 },
  { name: "open the book", bits: 0x101 },
  { name: "100 mixed edits", bits: 0x103 },
  { name: "20 inserts at one place", bits: 0x107 },
  { name: "2,000 holes", bits: 0x10f },
  { name: "1,000 temporary defs", bits: 0x11f },
  { name: "drop them, and all checks", bits: 0x1ff },
];
// the words of the output: 16, with the status first and the bits of the checks last
const OUTPUT_BYTES = 64;
const BITS_AT = 60;
const MIB = 2 ** 20;

// functions

const getRun = (module: WebAssembly.Module, defs: number, phase: number, bits: number): Run => {
  Bun.gc(true);
  const start = performance.now();
  const { memory, flat, alloc, run } = new WebAssembly.Instance(module).exports as Exports;
  const at = alloc(5) >>> 0;
  const input = new DataView(memory.buffer, at, 5);
  input.setUint32(0, defs, true);
  input.setUint8(4, phase);
  const status = run(at, 5);
  const ms = performance.now() - start;
  if (status !== 0) throw Error(`phase ${phase}: the module ends with the status ${status}`);
  const [from = 0, size = 0] = new Uint32Array(memory.buffer, 0, 2);
  if (size !== OUTPUT_BYTES) throw Error(`phase ${phase}: ${size} bytes of output`);
  const output = new DataView(memory.buffer, from, size);
  const got = output.getUint32(BITS_AT, true);
  if (output.getUint32(0, true) !== 1 || got !== bits) throw Error(`phase ${phase}: the checks give ${got}, not ${bits}`);
  const flatMib = flat.buffer.byteLength / MIB;
  return { ms, mib: memory.buffer.byteLength / MIB + flatMib, flat: flatMib };
};

// side effects

const [wasm, defs = "20000", runs = "5"] = process.argv.slice(2);
if (wasm === undefined) throw Error("bun trial.ts <module.wasm> [defs] [runs]");
const module = new WebAssembly.Module(readFileSync(wasm));
// one round to warm up, and the rounds that count
const rounds = Array.from({ length: 1 + Number(runs) }, () =>
  PHASES.map(({ bits }, phase) => getRun(module, Number(defs), phase, bits)),
).slice(1);
const rows: readonly Row[] = PHASES.map(({ name }, phase) => {
  const all = rounds.flatMap((round) => round[phase] ?? []);
  return {
    name,
    ms: Math.min(...all.map(({ ms }) => ms)),
    mib: Math.max(...all.map(({ mib }) => mib)),
    flat: Math.max(...all.map(({ flat }) => flat)),
  };
});
console.log(`${defs} defs, the least of ${runs} runs; every check passes`);
rows.forEach(({ name, ms, mib, flat }) =>
  console.log(`up to: ${name.padEnd(28)}${ms.toFixed(1).padStart(8)} ms${mib.toFixed(1).padStart(8)} MiB, ${flat.toFixed(1)} of them for arrays`),
);
