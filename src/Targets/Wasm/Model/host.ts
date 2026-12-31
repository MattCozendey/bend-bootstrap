// The WASM machine of a pair (host.bend beside this file): the module runs on a thread of its own (thread.ts), in bun's engine.
// The two threads share the block of control words below, and hand each other addresses of memory.

// imports

import { type Pointer, ptr, toArrayBuffer } from "bun:ffi";
import { Worker } from "node:worker_threads";
import type { Bytes, End, Machine, Site } from "../../Pair/Model/machine.ts";

// constants

// the places of the control words: 32 bits for these, and 64 for each number after them. CLOSED: 1 when nobody needs the machine
export const [STATE, STATUS, CLOSED] = [0, 1, 2] as const;
export const WORDS = 4;
// the numbers: where the list of the parts is and how many they are, and then what the thread says: where its memory is and
// how many bytes it has, and which bytes there the step gave
export const [PARTS, COUNT, BASE, LENGTH, FROM, SIZE] = [0, 1, 2, 3, 4, 5] as const;
const NUMBERS = 6;
export const NUMBERS_AT = 4 * WORDS;
// the states. The host sets RUN and OVER, and the thread IDLE
export const [IDLE, RUN, OVER] = [0, 1, 2] as const;
// by the status of a step. fault: of the host itself, and thread.ts wrote it to the standard error
export const ENDS = ["halt", "out_of_memory", "no_result", "reply", "refused", "trap", "out_of_stack", "fault"] as const;

// the parts of steps that ran on when their machine was stopped, and whether each one still does
let left: readonly { readonly words: Int32Array; readonly kept: readonly unknown[] }[] = [];

// functions

// the machine of a module, whose bytes nobody writes any more
export const getWasmMachine = (module: Uint8Array): Machine => {
  const shared = new SharedArrayBuffer(NUMBERS_AT + 8 * NUMBERS);
  const words = new Int32Array(shared, 0, WORDS);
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
    isDone: (limit) => {
      const end = performance.now() + limit;
      for (let rest = limit; Atomics.load(words, STATE) === RUN && rest > 0; rest = end - performance.now()) Atomics.wait(words, STATE, RUN, rest);
      return Atomics.load(words, STATE) !== RUN;
    },
    collect: (): End => {
      while (Atomics.load(words, STATE) === RUN) Atomics.wait(words, STATE, RUN);
      kept = [];
      const kind = ENDS[words[STATUS]!]!;
      if (kind === "fault") throw Error("WASM machine: a fault of its thread");
      return kind === "halt" || kind === "reply" ? { kind, bytes: getCopy({ at: numbers[FROM]!, size: numbers[SIZE]! }) } : { kind };
    },
    read: (sites) => (sites.every(({ at, size }) => at + size <= numbers[LENGTH]!) ? sites.map(getCopy) : undefined),
    // the engine cannot end code that runs, so the thread ends, and gives its memory back, after its step
    stop: () => {
      Atomics.store(words, CLOSED, 1);
      left = left.filter((other) => Atomics.load(other.words, STATE) === RUN);
      if (Atomics.compareExchange(words, STATE, IDLE, OVER) === IDLE) Atomics.notify(words, STATE);
      else left = [...left, { words, kept }];
    },
  };
};
