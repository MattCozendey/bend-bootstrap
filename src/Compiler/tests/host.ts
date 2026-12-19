// The host of Wasm.run (src/Wasm/impl.bend, Host) in bun's engine, JavaScriptCore: runs a compiled
// module on the bytes of a file, and writes the bytes of its result to a file.
//
//   bun host.ts <module.wasm> [--incremental | --fuel N] [--profile] <input> <output>
//
// Prints result, out_of_memory or no_result, and exits with 0 on a result.

// imports

import { readFileSync, writeFileSync } from "node:fs";
import { getArgs } from "../../Shared/shared.ts";

// types

// what the module exports to its host
type Exports = {
  readonly memory: WebAssembly.Memory;
  readonly alloc: (size: number) => number;
  readonly run: (at: number, size: number) => number;
};

// constants

// what alloc gives when the input does not fit
const NO_ROOM = 0xffffffff;
// what each status of run says
const SAYS = ["result", "out_of_memory", "no_result"];

// side effects

// Dispatch once, before instantiating the module. Only the optional
// parent process loads the profiler. The child takes the ordinary path.
const session = process.argv[3] === "--incremental";
if (session) process.argv.splice(3, 1);
let budget: number | undefined;
const option = process.argv.indexOf("--fuel", 3);
if (option !== -1) {
  const value = process.argv[option + 1] ?? "";
  if (session || !/^\d+$/.test(value) || Number(value) > 255) {
    throw RangeError("--fuel requires an ordinary compilation and an integer from 0 to 255");
  }
  budget = Number(value);
  process.argv.splice(option, 2);
}
if (process.argv.length === 6) {
  const [module, a, b, c] = getArgs("<module.wasm>", "--profile", "<input>", "<output>");
  if (a === "--profile" || c === "--profile") {
    const { profile } = await import("../../../tools/fast-compiler/profile.ts");
    process.exit(profile(import.meta.path, module, a === "--profile" ? b : a, a === "--profile" ? c : b, session, budget));
  }
}

const [wasm, input, output] = getArgs("<module.wasm>", "<input>", "<output>");
const data = readFileSync(input);
if (budget !== undefined) {
  if (data.length < 2 || data[0] !== 11) throw Error("--fuel requires a serialized Book");
  // Book.read ignores this payload. Only the in-memory copy changes.
  data[1] = budget;
}
const { instance } = await WebAssembly.instantiate(readFileSync(wasm), {});
const { memory, alloc, run } = instance.exports as Exports;
const size = data.length + Number(session);
const at = alloc(size) >>> 0;
if (at === NO_ROOM) {
  console.log("out_of_memory");
  process.exit(1);
}
const span = new Uint8Array(memory.buffer, at, size);
if (session) span[0] = 255;
span.set(data, Number(session));
const status = run(at, size) >>> 0;
if (status === 0) {
  const view = new DataView(memory.buffer);
  writeFileSync(
    output,
    new Uint8Array(memory.buffer, view.getUint32(0, true), view.getUint32(4, true)),
  );
}
console.log(SAYS[status] ?? `status ${status}`);
process.exit(status === 0 ? 0 : 1);
