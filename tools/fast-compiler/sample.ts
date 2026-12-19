// Node worker for flamegraph.ts. The staged module is the benchmark module, without hooks.

// imports

import { closeSync, openSync, readFileSync, readSync } from "node:fs";
import type { Exports } from "./native.ts";

// constants

const END = Number(process.argv[2]);
const D = Number(process.argv[3]);
const BYTES = readFileSync("native.wasm");
const WASM = new WebAssembly.Instance(new WebAssembly.Module(BYTES)).exports as Exports;
const MEM = new Uint8Array(WASM.memory.buffer);
const WORDS = new Uint32Array(MEM.buffer);
const SITE = 9 * D / 4;
const STRIDE = Math.max(1, Math.floor(END / 4096));

// functions

const resetAndBuild = () => {
  MEM.fill(0, 0, D + 4);
  WORDS[2 * D / 4] = 0;
  WORDS[3 * D / 4] = 0;
  MEM.fill(0, 4 * D, 6 * D);
  if (!WASM.build(END)) throw Error("Profile build declined");
};

const editPairs = () => {
  let sum = 0;
  for (let i = 0; i < END / 4; i += STRIDE) {
    const id = WORDS[SITE + i]!;
    sum += WASM.edit(id, END / 4 + 1);
    sum += WASM.edit(id, 0);
  }
  return sum;
};

const retrievalCycle = () => {
  resetAndBuild();
  const hits = WASM.probe(END);
  const rows = WASM.read(END);
  const edits = editPairs();
  const replaced = WASM.replace(1, END);
  return (hits + rows + edits + replaced) | 0;
};

// side effects

// Read directly into the spare Wasm instance to avoid a second copy of the spelling arena.
const fd = openSync("inputs.bin", "r");
try {
  let offset = 8 * D;
  while (offset < MEM.byteLength) {
    const count = readSync(fd, MEM, offset, Math.min(1 << 26, MEM.byteLength - offset), null);
    if (!count) throw Error("Incomplete profile input");
    offset += count;
  }
} finally {
  closeSync(fd);
}
const until = performance.now() + 1800;
let cycles = 0;
let checksum = 0;
do {
  checksum = (checksum + retrievalCycle()) | 0;
  cycles++;
} while (performance.now() < until);
console.log({ cycles, checksum });
