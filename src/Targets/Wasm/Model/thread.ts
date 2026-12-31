// The thread of a WASM machine: getWasmMachine of host.ts starts it, and says there what the two share.

// imports

import { type Pointer, ptr, toArrayBuffer } from "bun:ffi";
import { workerData } from "node:worker_threads";
import { BASE, CLOSED, COUNT, ENDS, FROM, IDLE, LENGTH, NUMBERS_AT, OVER, PARTS, SIZE, STATE, STATUS, WORDS } from "./host.ts";

// types

type Exports = {
  readonly memory: WebAssembly.Memory;
  readonly alloc: (size: number) => number;
  readonly run: (at: number, size: number) => number;
};

type Kind = (typeof ENDS)[number];

// constants

// what alloc gives when the input does not fit
const NO_ROOM = 0xffffffff;
// how many of ENDS are what run gives
const RUN_ENDS = 4;

const { shared, module } = workerData as { readonly shared: SharedArrayBuffer; readonly module: Uint8Array<ArrayBuffer> };
const words = new Int32Array(shared, 0, WORDS);
const numbers = new Float64Array(shared, NUMBERS_AT);

// functions

// the exports of the module, or why there are none
const tryExports = (): Exports | "refused" => {
  try {
    return new WebAssembly.Instance(new WebAssembly.Module(module), {}).exports as Exports;
  } catch {
    return "refused";
  }
};

const getBytes = (at: number, size: number): Uint8Array =>
  size === 0 ? new Uint8Array() : new Uint8Array(toArrayBuffer(at as Pointer, 0, size));

// runs a turn on the parts, and gives how it ended
const getTurn = ({ memory, alloc, run }: Exports): Kind => {
  const count = numbers[COUNT]!;
  const list = new Float64Array(getBytes(numbers[PARTS]!, 16 * count).slice().buffer);
  const parts = Array.from({ length: count }, (_, k) => getBytes(list[2 * k]!, list[2 * k + 1]!));
  const size = parts.reduce((sum, part) => sum + part.length, 0);
  if (size > NO_ROOM) return "out_of_memory";
  const at = alloc(size) >>> 0;
  if (at === NO_ROOM) return "out_of_memory";
  const input = new Uint8Array(memory.buffer, at, size);
  parts.reduce((to, part) => (input.set(part, to), to + part.length), 0);
  const status = run(at, size) >>> 0;
  if (status === 0 || status === 3) {
    const [from = 0, length = 0] = new Uint32Array(memory.buffer, 0, 2);
    numbers[FROM] = from;
    numbers[SIZE] = length;
  }
  return status < RUN_ENDS ? ENDS[status]! : "unsupported";
};

const tryTurn = (exports: Exports): Kind => {
  try {
    return getTurn(exports);
  } catch (error) {
    if (error instanceof WebAssembly.RuntimeError) return "trap";
    if (error instanceof RangeError) return "out_of_stack";
    // the host waits for an end, so a fault of this file is a wrong one
    console.error(error);
    return "unsupported";
  }
};

// side effects

const exports = tryExports();
// a machine that ended stays so
let ended: Kind | undefined = exports === "refused" ? "refused" : undefined;
while (Atomics.load(words, CLOSED) === 0) {
  while (Atomics.load(words, STATE) === IDLE) Atomics.wait(words, STATE, IDLE);
  if (Atomics.load(words, STATE) === OVER) break;
  const kind: Kind = ended ?? tryTurn(exports as Exports);
  if (kind !== "reply") ended = kind;
  if (exports !== "refused") {
    numbers[BASE] = ptr(new Uint8Array(exports.memory.buffer));
    numbers[LENGTH] = exports.memory.buffer.byteLength;
  }
  words[STATUS] = ENDS.indexOf(kind);
  Atomics.store(words, STATE, IDLE);
  Atomics.notify(words, STATE);
}
process.exit(0);
