// bun tools/fast-compiler/incremental.ts empty.book echo.book [definitions] [revisions]
// Compare every emitted module with a real clean compile. Times include
// alloc, copying and run. Input construction is outside both timers.
import { deepStrictEqual, equal, throws } from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { REPO } from "../../src/Shared/shared.ts";
import { encodeSession, decodeSession, type Batch, type Edit } from "./session.ts";

function load(path: string | Buffer) {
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
const [e, x, count = "8192", rounds = "512"] = process.argv.slice(2);
if (!e || !x) throw Error("expected empty.book and echo.book");
const empty = readFileSync(e), echo = readFileSync(x);
const n = Number(count), revisions = Number(rounds);
if (![n, revisions].every(i => Number.isSafeInteger(i) && i > 0)) throw RangeError("positive counts required");
const compiler = load(join(REPO, "src/main.wasm"));
const clean = (book: Buffer) => compiler(book);
const session = (trace: Buffer) => compiler(trace, true);
const edit = (kind: Edit["kind"], definition: Buffer): Edit => ({ kind, definition });
const batch = (fuel: number, ...edits: Edit[]): Batch => ({ fuel, edits });
const main = (d: Buffer) => edit("replace", d);
// Books are postfix. A singleton without its initial empty list prepends one binding.
function book(...defs: Buffer[]) {
  return Buffer.concat([Buffer.from([11, 0]), ...defs.reverse().map(d => d.subarray(2))]);
}
function helper(i: number, changed: boolean) {
  const name = [...Buffer.from("key" + i)].reverse().flatMap(c => [6, c]);
  return Buffer.from([11, 0, 5, 0, ...name, 29, 0, 29, 0, changed ? 10 : 9, 0, 13, 0, 12, 0]);
}
const h = helper(0, false), changed = helper(0, true);
const mixed = [
  batch(0), batch(1, edit("replace", changed)), batch(2, main(empty), main(echo)),
  batch(0, edit("insert", empty)), batch(1, edit("delete", empty)),
  batch(3, edit("delete", echo), main(empty), edit("insert", empty)),
  batch(1, edit("delete", h)), batch(255, main(echo)),
];
const books = [
  book(empty, h), book(empty, changed), book(echo, changed), book(empty, echo, changed),
  book(echo, changed), book(empty, changed), empty, echo,
];
const expected = books.map(clean);
const probe = Buffer.from([1, 2, 3]);
const mixedTimes: number[] = [];
for (const fuel of [undefined, 0, 1, 255]) {
  const input = encodeSession(books[0]!, mixed.map(b => ({ ...b, fuel: fuel ?? b.fuel })));
  const t = performance.now();
  const out = session(input);
  mixedTimes.push(performance.now() - t);
  const got = decodeSession(out, mixed.length);
  deepStrictEqual(got, expected);
  deepStrictEqual(load(got[7]!)(probe), probe);
  equal(load(got[0]!)(probe).length, 0);
}
console.log("Mixed publication ms, per-batch budgets | 0 | 1 | 255", ...mixedTimes);
// Alternate fresh and incremental order on changing outputs. Reuse one
// compiler instance and keep transport construction out of both timings.
const changing = encodeSession(books[0]!, mixed);
const paired = [[], []] as [number[], number[]];
for (let j = 0; j < 5; j++) {
  for (const which of (j % 2 ? [1, 0] : [0, 1]) as (0 | 1)[]) {
    const t = performance.now();
    if (which) {
      const result = session(changing);
      paired[1].push(performance.now() - t);
      deepStrictEqual(decodeSession(result, mixed.length), expected);
    } else {
      const result = books.map(clean);
      paired[0].push(performance.now() - t);
      deepStrictEqual(result, expected);
    }
  }
}
console.log("Mixed median ms, fresh | incremental", ...paired.map(c => c.sort((a, b) => a - b)[2]));
throws(() => encodeSession(empty, [batch(256)]));
throws(() => decodeSession(Buffer.alloc(0), 1));
for (const bad of [Buffer.alloc(0), Buffer.from([1, 7]), encodeSession(empty, [batch(1, main(books[0]!))]),
  encodeSession(empty, [batch(1, main(echo))]).subarray(0, -1)]) equal(session(bad).length, 0);

const helpers = Array.from({ length: n }, (_, i) => helper(i, false));
const initial = book(empty, ...helpers);
const changes = Array.from({ length: revisions }, (_, i) => helper(i % n, Math.floor(i / n) % 2 === 0));
// Force a late materialization after many writes to the same deep binding.
// Full fuel collapses the unpublished overwrites to the last one.
const small = book(empty, ...helpers.slice(0, 256));
const burst = Array.from({ length: 32 }, (_, i) => edit("replace", helper(Math.min(n, 256) - 1, i % 2 === 1)));
const burstExpected = clean(book(echo, ...helpers.slice(0, Math.min(n, 256) - 1), helper(Math.min(n, 256) - 1, true)));
const costs = [0, 8, 255].map(() => [] as number[]);
for (let j = 0; j < 6; j++) {
  for (let i = 0; i < costs.length; i++) {
    const k = (i + j) % costs.length;
    const input = encodeSession(small, [batch([0, 8, 255][k]!, ...burst, main(echo))]);
    const t = performance.now();
    const out = session(input);
    if (j) costs[k]!.push(performance.now() - t);
    deepStrictEqual(decodeSession(out, 1)[0], burstExpected);
  }
}
console.log("Burst median ms, fuel 0 | 8 | 255", ...costs.map(c => c.sort((a, b) => a - b)[2]));
const trace = encodeSession(initial, changes.map(d => batch(1, edit("replace", d))));
const times = [];
let outputs: Buffer[] = [];
for (let j = 0; j < 8; j++) {
  const t = performance.now();
  const result = session(trace);
  if (j) times.push(performance.now() - t);
  outputs = decodeSession(result, revisions);
}
const cold = [];
for (const [i, d] of changes.entries()) {
  helpers[i % n] = d;
  const input = book(empty, ...helpers);
  const t = performance.now();
  const result = clean(input);
  cold.push(performance.now() - t);
  deepStrictEqual(outputs[i], result);
}
const ms = times.sort((a, b) => a - b)[3]!;
const fresh = cold.reduce((a, b) => a + b, 0);
console.log({ helpers: n, revisions, initialBytes: initial.length, traceBytes: trace.length,
  sessionMs: ms, minMs: times[0], maxMs: times[6], freshMs: fresh, speedup: fresh / ms });
