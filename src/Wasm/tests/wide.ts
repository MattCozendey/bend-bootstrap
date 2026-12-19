// bun src/Wasm/tests/wide.ts WORK [--spec]
// Run the same modules under Bun, the two Bend targets in Host.lean, and,
// with --spec, the repository's pinned reference interpreter via oracle.ml.
// A run returns all 16 bytes, so every lane and both halves of i64 matter.

// imports

import { deepStrictEqual, equal, ok } from "node:assert/strict";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { getBend, getLake, REPO, run } from "../../Shared/shared.ts";
import { getSpec } from "./spec.ts";

// types

type Bytes = readonly number[];
type Fixture = {
  readonly name: string;
  readonly code: Bytes;
  readonly expect?: "baseline" | "trap" | "invalid";
};

// constants

const HIGH = 0x8123_4567_89ab_cdefn;
const LANES = [128, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 128];
const READS = [16, 20, 24, 28];
const STORE32 = [0x36, 2, 0];
const STORE64 = [0x37, 3, 0];
const STORE128 = [0xfd, 11, 4, 0];

// functions

const getLeb = (n: bigint, signed = true): number[] => {
  const low = Number(n & 127n);
  const rest = n >> 7n;
  return rest === (signed && low >= 64 ? -1n : 0n)
    ? [low]
    : [low + 128, ...getLeb(rest, signed)];
};
const getSized = (bytes: Bytes) => [...getLeb(BigInt(bytes.length), false), ...bytes];
const getI32 = (n: number) => [0x41, ...getLeb(BigInt(n))];
const getI64 = (n: bigint) => [0x42, ...getLeb(BigInt.asIntN(64, n))];
const getVector = (xs: Bytes) => [0xfd, 12, ...xs];
const getWrite = (code: Bytes, store: Bytes) => [...getI32(16), ...code, ...store];
const get32 = (name: string, code: Bytes): Fixture => ({ name, code: getWrite(code, STORE32) });
const get64 = (name: string, code: Bytes): Fixture => ({ name, code: getWrite(code, STORE64) });
const get128 = (name: string, code: Bytes): Fixture => ({ name, code: getWrite(code, STORE128) });
const getInvalid = (name: string, code: Bytes): Fixture => ({ name, code, expect: "invalid" });
const getTrap = (name: string, code: Bytes): Fixture => ({ name, code, expect: "trap" });

// run writes the result span to memory[0..8]. The extra export reads it
// one i32 at a time for oracle.ml, whose actions use only i32 values.
const getModule = (code: Bytes) => Uint8Array.from([
  0, 97, 115, 109, 1, 0, 0, 0,
  1, ...getSized([2, 0x60, 1, 127, 1, 127, 0x60, 2, 127, 127, 1, 127]),
  3, ...getSized([3, 0, 1, 0]),
  5, ...getSized([1, 0, 1]),
  7, ...getSized([4,
    ...getSized([...Buffer.from("memory")]), 2, 0,
    ...getSized([...Buffer.from("alloc")]), 0, 0,
    ...getSized([...Buffer.from("run")]), 0, 1,
    ...getSized([...Buffer.from("read")]), 0, 2,
  ]),
  10, ...getSized([3,
    ...getSized([0, ...getI32(32), 11]),
    ...getSized([0,
      ...getI32(0), ...getI32(16), ...STORE32,
      ...getI32(4), ...getI32(16), ...STORE32,
      ...code, ...getI32(0), 11,
    ]),
    ...getSized([0, 0x20, 0, 0x28, 2, 0, 11]),
  ]),
]);

// side effects

const [dir, mode] = process.argv.slice(2);
if (!dir || (mode !== undefined && mode !== "--spec") || process.argv.length > 4) {
  throw Error("usage: bun src/Wasm/tests/wide.ts WORK [--spec]");
}
const work = resolve(dir);
const at = (name: string) => join(work, name);
mkdirSync(work, { recursive: true });

const fixtures: readonly Fixture[] = [
  { ...get32("legacy", getI32(42)), expect: "baseline" },
  get64("minimum", getI64(1n << 63n)),
  get64("maximum", getI64((1n << 63n) - 1n)),
  get64("padded-negative", [0x42, ...Array(9).fill(255), 127]),
  get64("padded-positive", [0x42, ...Array(9).fill(128), 0]),
  get64("carry", [...getI64(0xffff_ffffn), ...getI64(1n), 0x7c]),
  get64("borrow", [...getI64(0n), ...getI64(1n), 0x7d]),
  get64("wraparound", [...getI64(-1n), ...getI64(1n), 0x7c]),
  get64("extend", [...getI32(-1), 0xad]),
  get32("wrap", [...getI64(HIGH), 0xa7]),
  ...[0x83, 0x84, 0x85].map((op) =>
    get64(`i64-${op}`, [...getI64(HIGH), ...getI64(0xaabb_ccdd_eeff_0011n), op])),
  ...[0, 1, 31, 32, 33, 63, 64, 127, -1].flatMap((n) =>
    [0x86, 0x88].map((op) => get64(`shift-${op}-${n}`, [...getI64(HIGH), ...getI64(BigInt(n)), op]))),
  get32("zero", [...getI64(0n), 0x50]),
  get32("high-only", [...getI64(1n << 32n), 0x50]),
  get32("equal", [...getI64(HIGH), ...getI64(HIGH), 0x51]),
  get32("unequal", [...getI64(HIGH), ...getI64(HIGH & 0xffff_ffffn), 0x52]),
  get128("lanes", getVector(LANES)),
  get128("splat", [...getI32(0x1234), 0xfd, 15]),
  ...[78, 80, 81].map((op) =>
    get128(`vector-${op}`, [...getVector(LANES), ...getVector(LANES.toReversed()), 0xfd, op])),
  get128("lane-equality", [...getVector(LANES), ...getI32(-128), 0xfd, 15, 0xfd, 35]),
  get32("bitmask", [...getVector(LANES), 0xfd, 100]),
  get32("search", [...getVector(LANES), ...getI32(6), 0xfd, 15, 0xfd, 35, 0xfd, 100]),
  get32("padded-simd", [...getVector(LANES), 0xfd, 228, 128, 128, 128, 0]),
  get64("live-across-block", [...getI64(HIGH), 2, 64, 11]),
  get64("live-across-call", [...getI64(HIGH), ...getI32(0), 0x10, 0, 0xad, 0x7c]),
  get32("branch-discards-vector", [2, 127, ...getVector(LANES), ...getI32(7), 0x0c, 0, 11]),
  get64("branch-if-keeps-i64", [...getI64(HIGH), ...getI32(1), ...getI32(0), 0x0d, 0, 0xad, 0x7c]),
  get32("branch-table", [2, 127, ...getI64(HIGH), ...getI32(19), ...getI32(0), 0x0e, 0, 0, 11]),
  get32("asymmetric-mask", [...getVector([128, 128, 1, 0, 2, 128, 3, 1, 128, 4, 128, 0, 0, 128, 0, 1]), 0xfd, 100]),
  get64("unaligned64", [
    ...getI32(65524), ...getI64(HIGH), 0x37, 0, 3, ...getI32(65526), 0x29, 0, 1,
  ]),
  get128("page-end", [
    ...getI32(65519), ...getVector(LANES), 0xfd, 11, 4, 1, ...getI32(65520), 0xfd, 0, 4, 0,
  ]),
  get128("unaligned128", [
    ...getI32(31), ...getVector(LANES), 0xfd, 11, 0, 2, ...getI32(32), 0xfd, 0, 0, 1,
  ]),
  getTrap("load64-oob", getWrite([...getI32(65529), 0x29, 3, 0], STORE64)),
  getTrap("store64-oob", [...getI32(65528), ...getI64(HIGH), 0x37, 3, 1]),
  getTrap("load128-oob", getWrite([...getI32(65521), 0xfd, 0, 4, 0], STORE128)),
  getTrap("store128-oob", [...getI32(65521), ...getVector(LANES), ...STORE128]),
  getTrap("overflow", getWrite([...getI32(-1), 0xfd, 0, 0, 1], STORE128)),
  getInvalid("bad-signed", getWrite([0x42, ...Array(9).fill(128), 1], STORE64)),
  getInvalid("long-signed", getWrite([0x42, ...Array(10).fill(128), 0], STORE64)),
  getInvalid("long-simd", getWrite([...getVector(LANES), 0xfd, 228, 128, 128, 128, 128, 0], STORE32)),
  getInvalid("short-vector", [0xfd, 12, 1, 2]),
  getInvalid("overalign64", getWrite([...getI32(0), 0x29, 4, 0], STORE64)),
  getInvalid("overalign128", [...getI32(0), ...getVector(LANES), 0xfd, 11, 5, 0]),
  getInvalid("i32-as-i64", getWrite([...getI32(1), ...getI32(2)], STORE64)),
  getInvalid("i64-as-vector", getWrite([...getI64(1n), ...getI64(2n)], STORE128)),
  getInvalid("vector-as-i64", getWrite([...getVector(LANES), 0xa7], STORE32)),
  getInvalid("i64-as-local", [...getI64(HIGH), 0x21, 0]),
  getInvalid("wrong-block-result", getWrite([2, 127, ...getI64(HIGH), 11], STORE32)),
  getInvalid("marker", getWrite([
    2, 255, 255, 255, 255, 15, ...getI32(0), ...getI32(1), ...getI32(2), 11, 0xa7,
  ], STORE32)),
  getInvalid("block-sees-outer", getWrite([...getI64(HIGH), 2, 127, 0xa7, 11], STORE32)),
  getInvalid("call-splits-vector", getWrite([...getVector(LANES), 0x10, 0], STORE32)),
  getInvalid("branch-splits-i64", getWrite([2, 127, ...getI64(HIGH), 0x0c, 0, 11], STORE32)),
  getInvalid("operand-underflow", getWrite([0x7c], STORE64)),
];

const cases = fixtures.map(({ name, code, expect }) => {
  const module = getModule(code);
  writeFileSync(at(name + ".wasm"), module);
  equal(WebAssembly.validate(module), expect !== "invalid", name);
  if (expect === "invalid") return { name, module, result: "unsupported" };
  const wasm = new WebAssembly.Instance(new WebAssembly.Module(module)).exports as {
    alloc(n: number): number;
    run(a: number, n: number): number;
    memory: WebAssembly.Memory;
  };
  equal(wasm.alloc(0), 32);
  try {
    equal(wasm.run(32, 0), 0, name);
  } catch (e) {
    if (expect !== "trap" || !(e instanceof WebAssembly.RuntimeError)) throw e;
    return { name, module, result: "trap" };
  }
  ok(expect !== "trap", name);
  const memory = Buffer.from(wasm.memory.buffer);
  equal(memory.readUInt32LE(0), 16);
  equal(memory.readUInt32LE(4), 16);
  const bytes = memory.subarray(16, 32);
  const values = READS.map((addr) => "values " + memory.readUInt32LE(addr).toString(16));
  return { name, module, values, result: "result " + bytes.toString("hex"), baseline: expect === "baseline" };
});
console.log(`Native Wasm passed ${cases.length} cases`);

if (mode === "--spec") {
  const spec = getSpec(work);
  const paths = cases.map(({ name, module }) => {
    const file = at(name + ".wast");
    const binary = Array.from(module, (x) => "\\" + x.toString(16).padStart(2, "0")).join("");
    writeFileSync(file, [
      `(module binary "${binary}")`,
      '(invoke "alloc" (i32.const 0))',
      '(invoke "run" (i32.const 32) (i32.const 0))',
      ...READS.map((addr) => `(invoke "read" (i32.const ${addr}))`),
    ].join("\n"));
    return file;
  });
  const oracle = Bun.spawnSync([spec.oracle], { stdin: Buffer.from(paths.join("\n") + "\n") });
  ok(oracle.success, oracle.stderr.toString());
  const answers = oracle.stdout.toString().trim().split(/^script /m).slice(1);
  equal(answers.length, cases.length);
  cases.forEach(({ name, result, values }, index) => {
    const [path, verdict, instance, alloc, status, ...words] = answers[index]!.trim().split("\n");
    equal(path, paths[index]);
    if (result === "unsupported") {
      ok(verdict === "invalid" || verdict === "malformed", name);
      return;
    }
    deepStrictEqual([verdict, instance, alloc], ["valid", "instance", "values 20"], name);
    equal(status, result === "trap" ? "trap" : "values 0", name);
    if (values !== undefined) deepStrictEqual(words, values, name);
  });
  console.log(`Pinned reference interpreter passed ${cases.length} cases`);
}

writeFileSync(at("empty.in"), "");
const jobs = cases.flatMap(({ name, baseline, result }) =>
  ["baseline", "fast"].flatMap((target) => {
    // alloc and run include one function end each. The shortest wide store
    // needs 13 steps. The preceding instruction budget must fail.
    const edge = name === "minimum" && target === "fast";
    return (edge ? [12, 13] : [256]).map((budget) => ({
      name, target, budget, output: at(name + "." + target + "." + budget),
      want: budget === 12 ? "not_done" : baseline || target === "fast" ? result : "unsupported",
    }));
  }));
writeFileSync(at("wide.jobs"), jobs.map(({ name, output, target, budget }) =>
  [at(name + ".wasm"), at("empty.in"), output, target, budget].join("\t") + "\n").join(""));
run(getBend(join(REPO, "src/Wasm/target.bend"), at("target.bendtt")));
run(getLake(["build", "+Interpreter.Run:olean", "+Shared.Script:olean", "+Shared.DataForm:olean"]));
run(getLake(["env", "lean", "-j1", "-s4194304", "src/Wasm/scripts/Host.lean"], {
  BOOK: at("target.bendtt"), JOBS: at("wide.jobs"),
}));
const failures = jobs.filter(({ name, target, output, want }) => {
  const got = readFileSync(output, "utf8").trim().replace("\n", " ");
  if (got === want) return false;
  console.error(`${name} (${target}) gave ${got}, expected ${want}`);
  return true;
});
equal(failures.length, 0, "Bend and native results differ");
console.log(`Bend targets passed ${jobs.length} checks`);
