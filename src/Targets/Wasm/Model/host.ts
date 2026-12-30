// The WASM machine of a pair (host.bend beside this file): the module runs on a thread of its own (thread.ts), in bun's engine.
// The two threads share the block of control words below, and hand each other addresses of memory.

// imports

import { type Pointer, ptr, toArrayBuffer } from "bun:ffi";
import { Worker } from "node:worker_threads";
import type { Bytes, End, Machine, Site } from "../../Pair/Model/machine.ts";

// constants

// the places of the control words: 32 bits for STATE and STATUS, and 64 for each number after them
export const STATE = 0;
export const STATUS = 1;
// the numbers: where the list of the parts is and how many they are, and then what the thread says: where its memory is and
// how many bytes it has, and which bytes there the step gave
export const [PARTS, COUNT, BASE, LENGTH, FROM, SIZE] = [0, 1, 2, 3, 4, 5] as const;
const NUMBERS = 6;
export const NUMBERS_AT = 8;
// the states. The host sets RUN and OVER, and the thread IDLE
export const [IDLE, RUN, OVER] = [0, 1, 2] as const;
// by the status of a step
export const ENDS = ["halt", "out_of_memory", "no_result", "reply", "refused", "trap", "out_of_stack", "unsupported"] as const;

// functions

// the machine of a module, whose bytes nobody writes any more
export const getWasmMachine = (module: Uint8Array): Machine => {
  const shared = new SharedArrayBuffer(NUMBERS_AT + 8 * NUMBERS);
  const words = new Int32Array(shared, 0, 2);
  const numbers = new Float64Array(shared, NUMBERS_AT, NUMBERS);
  const worker = new Worker(new URL("./thread.ts", import.meta.url), { workerData: { shared, module } });
  // the thread never stops by itself, and it must not keep the process
  worker.unref();
  const set = (state: number): void => {
    Atomics.store(words, STATE, state);
    Atomics.notify(words, STATE);
  };
  const getCopy = ({ at, size }: Site): Bytes =>
    size === 0 ? new Uint8Array() : new Uint8Array(toArrayBuffer((numbers[BASE]! + at) as Pointer, 0, size)).slice();
  // the parts of the step that runs, and their list
  let kept: readonly unknown[] = [];
  return {
    isOpen: () => true,
    step: (parts) => {
      const list = Float64Array.from(parts.flatMap((part) => [part.length === 0 ? 0 : ptr(part), part.length]));
      kept = [parts, list];
      numbers[PARTS] = list.length === 0 ? 0 : ptr(list);
      numbers[COUNT] = parts.length;
      set(RUN);
    },
    isBusy: () => Atomics.load(words, STATE) === RUN,
    collect: (): End => {
      while (Atomics.load(words, STATE) === RUN) Atomics.wait(words, STATE, RUN);
      kept = [];
      const kind = ENDS[words[STATUS]!]!;
      return kind === "halt" || kind === "reply" ? { kind, bytes: getCopy({ at: numbers[FROM]!, size: numbers[SIZE]! }) } : { kind };
    },
    read: (sites) => (sites.every(({ at, size }) => at + size <= numbers[LENGTH]!) ? sites.map(getCopy) : undefined),
    // the engine cannot end code that runs: such a step keeps its parts and its thread until the process ends
    stop: () => {
      if (Atomics.load(words, STATE) === IDLE) set(OVER);
    },
  };
};
