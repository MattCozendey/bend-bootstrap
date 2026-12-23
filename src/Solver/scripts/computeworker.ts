// The thread of computehost.ts that runs compiled code, so that the host can end a run that does
// not end. For each job it compiles the bytes of a book with the compiler module when the job
// has some, runs the module on the bytes of the input, and posts the output.

// Imports
import { readFileSync } from "node:fs";
import { type MessagePort, parentPort, workerData } from "node:worker_threads";
import { MAIN } from "../../Shared/shared.ts";

// Types
// what a compiled module exports to its host (src/Wasm/impl.bend, Host)
type Exports = {
  readonly memory: WebAssembly.Memory;
  readonly alloc: (size: number) => number;
  readonly run: (at: number, size: number) => number;
};
// the number of a book; the bytes of that book, or none when the thread is to have its module;
// the input; and where the output goes
export type Job = {
  readonly key: number;
  readonly book: Uint8Array;
  readonly input: Uint8Array;
  readonly port: MessagePort;
};
// the module of the last book that compiled, and the number of that book
type Kept = { readonly key: number; readonly module: WebAssembly.Module } | undefined;

// Constants
// what alloc gives when the input does not fit
const NO_ROOM = 0xffffffff;

// Functions
// what the module gives on the input: its bytes, or undefined when it gives no result (it ran
// out of memory or of stack, or the evaluation gives none)
export const tryRun = (module: WebAssembly.Module, input: Uint8Array): Uint8Array | undefined => {
  try {
    const { memory, alloc, run } = new WebAssembly.Instance(module, {}).exports as Exports;
    const at = alloc(input.length) >>> 0;
    if (at === NO_ROOM) return undefined;
    new Uint8Array(memory.buffer).set(input, at);
    if (run(at, input.length) >>> 0 !== 0) return undefined;
    const view = new DataView(memory.buffer);
    return new Uint8Array(memory.buffer, view.getUint32(0, true), view.getUint32(4, true)).slice();
  } catch {
    return undefined;
  }
};

// the module of the job's book, or undefined when the compiler gives none
const tryModule = (compiler: WebAssembly.Module, job: Job): Kept => {
  try {
    const bytes = tryRun(compiler, job.book);
    return bytes === undefined ? undefined : { key: job.key, module: new WebAssembly.Module(bytes) };
  } catch {
    return undefined;
  }
};

// takes the next job, and goes on with the module that is kept after it
const serve = (compiler: WebAssembly.Module, signal: Int32Array, kept: Kept): void => {
  parentPort?.once("message", (job: Job) => {
    const next = job.book.length === 0 ? kept : tryModule(compiler, job);
    job.port.postMessage(next?.key === job.key ? tryRun(next.module, job.input) : undefined);
    Atomics.store(signal, 0, 1);
    Atomics.notify(signal, 0);
    serve(compiler, signal, next);
  });
};

// Side effects
if (parentPort !== null) {
  serve(new WebAssembly.Module(readFileSync(MAIN)), new Int32Array(workerData as SharedArrayBuffer), undefined);
}
