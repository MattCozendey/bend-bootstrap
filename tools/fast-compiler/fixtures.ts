import { deepStrictEqual, equal } from "node:assert/strict";
import { readFileSync } from "node:fs";

export function load(path: string | Buffer) {
  const mod = new WebAssembly.Module(typeof path === "string" ? readFileSync(path) : path);
  deepStrictEqual(WebAssembly.Module.imports(mod), []);
  const wasm = new WebAssembly.Instance(mod).exports as {
    memory: WebAssembly.Memory; alloc(n: number): number; run(a: number, n: number): number;
  };
  return (input: Buffer, incremental = false) => {
    const size = input.length + Number(incremental);
    const a = wasm.alloc(size) >>> 0;
    if (a === 0xffffffff) throw Error("alloc failed");
    const span = new Uint8Array(wasm.memory.buffer, a, size);
    if (incremental) span[0] = 255;
    span.set(input, Number(incremental));
    equal(wasm.run(a, size), 0);
    const view = new DataView(wasm.memory.buffer);
    return Buffer.from(new Uint8Array(wasm.memory.buffer, view.getUint32(0, true), view.getUint32(4, true)));
  };
}

// Books are postfix. A singleton without its initial empty list prepends one binding.
export function book(...defs: Buffer[]) {
  return Buffer.concat([Buffer.from([11, 0]), ...defs.reverse().map(d => d.subarray(2))]);
}
export function helper(i: number, changed: boolean) {
  const name = [...Buffer.from("key" + i)].reverse().flatMap(c => [6, c]);
  return Buffer.from([11, 0, 5, 0, ...name, 29, 0, 29, 0, changed ? 10 : 9, 0, 13, 0, 12, 0]);
}
