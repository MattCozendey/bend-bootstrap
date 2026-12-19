// Build benchmark programs with the supplied self-hosted binary.

// imports

import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { join } from "node:path";
import { getBend, getLake, run } from "../../src/Shared/shared.ts";

// types

type Program = {
  memory: WebAssembly.Memory;
  alloc: (size: number) => number;
  run: (at: number, size: number) => number;
};

// functions

export const getResult = (module: WebAssembly.Module, data: Buffer) => {
  const { alloc, memory, run } = new WebAssembly.Instance(module).exports as Program;
  const at = alloc(data.length) >>> 0;
  if (at === 0xffffffff) throw Error("Input does not fit");
  new Uint8Array(memory.buffer, at, data.length).set(data);
  if (run(at, data.length)) throw Error("Benchmark program failed");
  const view = new DataView(memory.buffer);
  return Buffer.from(new Uint8Array(memory.buffer, view.getUint32(0, true), view.getUint32(4, true)));
};

export const getBook = (file: string) => {
  const tmp = mkdtempSync(join(import.meta.dir, ".fixture-"));
  try {
    const book = join(tmp, "input.bendtt");
    const output = join(tmp, "input.book");
    run(getBend(join(import.meta.dir, file), book));
    run(getLake(["env", "lean", "-j1", "-s65536", "src/Book/scripts/Write.lean"], { BOOK: book, OUTPUT: output }));
    return readFileSync(output);
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
};
