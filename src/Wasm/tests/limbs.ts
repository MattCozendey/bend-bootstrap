// bun src/Wasm/tests/limbs.ts WORK
// Differential checks of wide.bend against BigInt and individual bytes.

// imports

import { deepStrictEqual, strictEqual } from "node:assert/strict";
import { mkdirSync } from "node:fs";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { getArgs, getBend, REPO, run } from "../../Shared/shared.ts";

// types

type I64 = { readonly $: "I64"; readonly lo: number; readonly hi: number };
type Word = { $: "WNil" } | { $: "WCon"; head: boolean; tail: Word };
type Bytes = { $: "Nil" } | { $: "Con"; head: Word; tail: Bytes };

// constants

const CASES = 16_000;
const EDGES = [0, 1, 2, 31, 32, 33, 63, 64, 127, 128, 255, 256, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff];
const BITS = [0, 1, 2, 3, 4, 5, 6, 7];
const WORDS = Array.from({ length: 256 }, (_, n) =>
  BITS.reduceRight<Word>((tail, bit) => ({ $: "WCon", head: !!(n & (1 << bit)), tail }), { $: "WNil" })
);

// functions

const getBytes = (ns: readonly number[]) =>
  ns.reduceRight<Bytes>((tail, n) => ({ $: "Con", head: WORDS[n]!, tail }), { $: "Nil" });

const getI64 = (lo: number, hi: number): I64 => ({ $: "I64", lo, hi });

const getInt = (x: I64) => BigInt(x.lo) + (BigInt(x.hi) << 32n);

const getVector = (bytes: Uint8Array) => {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  return {
    $: "V128",
    a: view.getUint32(0, true), b: view.getUint32(4, true),
    c: view.getUint32(8, true), d: view.getUint32(12, true),
  };
};

const getSigned = (x: bigint, min: number): number[] => {
  const byte = Number(x & 127n);
  const high = x >> 7n;
  if (min <= 1 && high === (byte < 64 ? 0n : -1n)) return [byte];
  return [byte | 128, ...getSigned(high, min - 1)];
};

// An independent deterministic word for each case and position.
const getWord = (n: number) => {
  const a = Math.imul(n ^ (n >>> 16), 0x7feb352d);
  const b = Math.imul(a ^ (a >>> 15), 0x846ca68b);
  return (b ^ (b >>> 16)) >>> 0;
};

// side effects

const [folder] = getArgs("WORK");
mkdirSync(folder, { recursive: true });
const modulePath = resolve(folder, "limbs.mjs");
run(getBend(join(REPO, "src/Wasm/wide.bend"), modulePath));
const { default: model } = await import(pathToFileURL(modulePath).href);

for (let j = 0; j < CASES; ++j) {
  const a = j < 256 ? getI64(EDGES[j % 16]!, EDGES[j >> 4]!) : getI64(getWord(64 * j), getWord(64 * j + 1));
  const b = j < 256 ? getI64(j, 0xffffffff) : getI64(getWord(64 * j + 2), getWord(64 * j + 3));
  const x = getInt(a), y = getInt(b);
  const results = {
    add: x + y, sub: x - y, and: x & y, or: x | y, xor: x ^ y,
    shl: x << (y & 63n), shr_u: x >> (y & 63n),
  };
  for (const [op, expected] of Object.entries(results)) {
    strictEqual(getInt(model["I64." + op](a, b)), BigInt.asUintN(64, expected), `i64.${op} case ${j}`);
  }
  strictEqual(model["I64.eqz"](a), Number(x === 0n));
  strictEqual(model["I64.eq"](a, a), 1);
  strictEqual(model["I64.eq"](a, b), Number(x === y));
  strictEqual(model["I64.ne"](a, b), Number(x !== y));
  strictEqual(model["I64.wrap"](a), a.lo);
  strictEqual(getInt(model["I64.extend"](a.lo)), BigInt(a.lo));

  const xs = Buffer.from(Array.from({ length: 16 }, (_, k) => getWord(64 * j + 4 + k) & 255));
  const ys = xs.map((c, k) => (getWord(64 * j + 36 + k) & 1) === 0 ? c : getWord(64 * j + 20 + k) & 255);
  const vx = getVector(xs), vy = getVector(ys);
  deepStrictEqual(model["V128.and"](vx, vy), getVector(xs.map((c, k) => c & ys[k]!)));
  deepStrictEqual(model["V128.or"](vx, vy), getVector(xs.map((c, k) => c | ys[k]!)));
  deepStrictEqual(model["V128.xor"](vx, vy), getVector(xs.map((c, k) => c ^ ys[k]!)));
  deepStrictEqual(model["V128.eq"](vx, vy), getVector(xs.map((c, k) => c === ys[k] ? 255 : 0)));
  deepStrictEqual(model["V128.splat"](a.lo), getVector(Buffer.alloc(16, a.lo & 255)));
  strictEqual(model["V128.bitmask"](vx), xs.reduce((s, c, k) => s | ((c >>> 7) << k), 0));
  const vector = model["V128.decode"](getBytes([...xs, 222])).value;
  deepStrictEqual(vector.x, vx);
  deepStrictEqual(vector.rest, getBytes([222]));

  // Exercise every signed group boundary in both minimal and padded form.
  const signed = BigInt.asIntN(j < 256 ? 64 : 1 + j % 64, x);
  for (const min of [1, 10]) {
    const bytes = getSigned(signed, min);
    const decoded = model["I64.decode"](getBytes([...bytes, 221])).value;
    strictEqual(getInt(decoded.x), BigInt.asUintN(64, signed));
    deepStrictEqual(decoded.rest, getBytes([221]));
  }
}

// After 63 bits the last byte must encode exactly 0 or -1. A continuation
// byte here must fail even if another zero follows.
for (let byte = 0; byte < 256; ++byte) {
  const d = model["I64.decode"](getBytes([...Array(9).fill(128), byte, 0]));
  strictEqual(d.$, byte === 0 || byte === 127 ? "Some" : "None");
}
for (let n = 0; n < 16; ++n) {
  strictEqual(model["V128.decode"](getBytes(Array(n).fill(123))).$, "None");
  strictEqual(model["I64.decode"](getBytes(Array(n).fill(128))).$, "None");
}
console.log(`${CASES} limb comparisons, all 256 SLEB64 final bytes and truncations passed`);
