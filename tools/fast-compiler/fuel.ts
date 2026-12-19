// bun tools/fast-compiler/fuel.ts empty.book echo.book [compiler.wasm]
import { deepStrictEqual, equal, notDeepStrictEqual } from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { REPO } from "../../src/Shared/shared.ts";
import { book, helper, load } from "./fixtures.ts";

const [e, x, path = join(REPO, "src/main.wasm")] = process.argv.slice(2);
if (!e || !x) throw Error("expected empty.book and echo.book");
const empty = readFileSync(e), echo = readFileSync(x);
const compile = load(path);
const input = Buffer.from([0, 1, 255]);
const hit = compile(empty);
equal(hit.length, 154);
function fueled(source: Buffer, budget: number) {
  const request = Buffer.from(source);
  request[1] = budget;
  return request;
}
const helpers = Array.from({ length: 256 }, (_, i) => helper(i, false));
for (const depth of [1, 2, 8, 32, 255, 256]) {
  const source = book(...helpers.slice(0, depth), empty);
  const base = compile(source);
  notDeepStrictEqual(base, hit);
  deepStrictEqual(load(base)(input), Buffer.alloc(0));
  deepStrictEqual(compile(fueled(source, depth - 1)), base);
  deepStrictEqual(compile(fueled(source, 255)), depth <= 255 ? hit : base);
  if (depth <= 255) deepStrictEqual(compile(fueled(source, depth)), hit);
}
for (const budget of [0, 1, 255]) {
  deepStrictEqual(compile(fueled(empty, budget)), hit);
  const shadow = book(helpers[0]!, echo, empty);
  const result = compile(fueled(shadow, budget));
  deepStrictEqual(result, compile(shadow));
  deepStrictEqual(load(result)(input), input);
  const missing = book(...helpers.slice(0, 4));
  deepStrictEqual(compile(fueled(missing, budget)), compile(missing));
}
const nested = book(helpers[0]!, empty, echo);
for (let n = 1; n <= 255; n++) deepStrictEqual(compile(fueled(nested, n)), hit);

// Alternate the order. Time only alloc, copies and execution on a warm instance.
for (const main of [empty, echo]) {
  const source = book(...helpers.slice(0, 32), main);
  const requests = [source, fueled(source, 32)];
  const expected = [compile(source), main === empty ? hit : compile(source)];
  const times: number[][] = [[], []];
  for (let j = 0; j < 13; j++) {
    for (const i of j % 2 ? [1, 0] : [0, 1]) {
      const start = performance.now();
      const result = compile(requests[i]!);
      const elapsed = performance.now() - start;
      deepStrictEqual(result, expected[i]!);
      if (j >= 2) times[i]!.push(elapsed);
    }
  }
  console.log(main === empty ? "empty" : "echo", "32 preceding helpers, median ms at fuel 0 and 32",
    ...times.map(samples => samples.sort((a, b) => a - b)[5]));
}
