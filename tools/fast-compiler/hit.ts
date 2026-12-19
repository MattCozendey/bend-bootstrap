// bun tools/fast-compiler/hit.ts REFERENCE.wasm
// Isolate the successful path. The probe omits reference code and returns
// zero bytes on a miss. Both timings include instantiation and copying.

// imports

import { readFileSync } from "node:fs";
import { getArgs } from "../../src/Shared/shared.ts";
import { getBook, getResult } from "./fixture.ts";

// functions

const check = (wasm: Buffer) => {
  if (!wasm.length) throw Error("Compiler declined the fixture");
  const program = new WebAssembly.Module(wasm);
  for (const n of [0, 1, 65520, 65521, 131073]) {
    if (getResult(program, Buffer.alloc(n, 42)).length) throw Error("Expected empty output");
  }
};

const measure = (a: WebAssembly.Module, b: WebAssembly.Module, input: Buffer) => {
  const methods = [a, b].map(module => {
    const expected = getResult(module, input);
    check(expected);
    return { module, expected, times: [] as number[] };
  });
  for (let r = 0; r < 58; r++) {
    for (const { module, expected, times } of r % 2 ? methods.toReversed() : methods) {
      const start = performance.now();
      const output = getResult(module, input);
      const elapsed = performance.now() - start;
      if (!output.equals(expected)) throw Error("Inconsistent compiler output");
      if (r >= 7) times.push(elapsed);
    }
  }
  console.log("Bun", Bun.version, input.length, "bytes in, fresh instance, 51 trials");
  methods.forEach(({ times, expected }, i) => {
    times.sort((x, y) => x - y);
    console.log(i ? "isolated hit" : "reference", expected.length, "bytes out, ms p10/median/p90",
      ...[5, 25, 45].map(j => times[j]!.toFixed(3)));
  });
};

// side effects

const [path] = getArgs("REFERENCE.wasm");
const reference = new WebAssembly.Module(readFileSync(path));
const hit = new WebAssembly.Module(getResult(reference, getBook("hit.bend")));
measure(reference, hit, getBook("../../src/Compiler/tests/progs/empty.bend"));
