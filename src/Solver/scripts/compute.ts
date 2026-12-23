// The host's part of proofs by computation, timed: compiles a compute book once with the
// compiler module, then answers its requests with the compiled module, all in one run and
// one by one, and compares the answers with the ones given.
//
//   bun src/Solver/scripts/compute.ts src/main.wasm OUT ANSWERS
//
// OUT.book, OUT.req and OUT.json come from computebook.ts. ANSWERS is a file with one byte
// for each request, in their order: 49 for equal, 48 for different.

// Imports
import { readFileSync } from "node:fs";
import { getArgs } from "../../Shared/shared.ts";

// Types
// what a compiled module exports to its host (src/Wasm/impl.bend, Host)
type Exports = {
  readonly memory: WebAssembly.Memory;
  readonly alloc: (size: number) => number;
  readonly run: (at: number, size: number) => number;
};
type Law = { readonly name: string; readonly end: number; readonly none?: string };

// Constants
const [COMPILER_PATH, OUT, ANSWERS_PATH] = getArgs("<compiler.wasm>", "<OUT>", "<ANSWERS>");
// what alloc gives when the input does not fit
const NO_ROOM = 0xffffffff;

// Functions
// what the module gives on the input: its bytes, or undefined when it gives no result (it ran
// out of memory or of stack, or the evaluation gives none)
const tryRun = (module: WebAssembly.Module, input: Uint8Array): Uint8Array | undefined => {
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

const getMs = (from: number): string => (performance.now() - from).toFixed(1);

const getText = (bytes: Uint8Array | undefined): string => Buffer.from(bytes ?? []).toString("latin1");

// Side effects
const laws = (JSON.parse(readFileSync(`${OUT}.json`, "utf8")) as readonly Law[]).filter((law) => law.none === undefined);
const requests = readFileSync(`${OUT}.req`);
const expected = getText(readFileSync(ANSWERS_PATH));
const book = readFileSync(`${OUT}.book`);
const compiler = new WebAssembly.Module(readFileSync(COMPILER_PATH));
const compileStart = performance.now();
const compiled = tryRun(compiler, book);
if (compiled === undefined) throw new Error("the compiler gave no module");
const module = new WebAssembly.Module(compiled);
console.log(`compile once: ${getMs(compileStart)} ms, a module of ${compiled.length} bytes`);
// the module gives the answer of the last request first
const allStart = performance.now();
const all = [...getText(tryRun(module, requests))].reverse().join("");
console.log(`all ${laws.length} requests in one run: ${getMs(allStart)} ms`);
const eachStart = performance.now();
const each = laws.map((law, at) => getText(tryRun(module, requests.subarray(laws[at - 1]?.end ?? 0, law.end)))).join("");
const eachMs = performance.now() - eachStart;
console.log(`one run for each request: ${eachMs.toFixed(1)} ms, ${(eachMs / laws.length).toFixed(3)} ms each`);
const wrong = laws.filter((_, at) => all[at] !== expected[at] || each[at] !== expected[at]);
console.log(
  `${all.length} answers, ${[...all].filter((answer) => answer === "1").length} equal; ${wrong.length} are not the given answer${wrong.length === 0 ? "" : `: ${wrong.slice(0, 5).map((law) => law.name).join(", ")}`}`,
);
