// Run both Bend stages through the real Wasm host. Check the full fixed
// point before the caller publishes either binary.
import { ok } from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { REPO, run } from "../../src/Shared/shared.ts";

export function assemble(work: string) {
  const at = (name: string) => join(work, name);
  const compile = (compiler: string, input: string, output: string) =>
    run({ cmd: [process.execPath, join(REPO, "src/Compiler/tests/host.ts"), at(compiler), at(input), at(output)] });
  const same = (a: string, b: string) => readFileSync(at(a)).equals(readFileSync(at(b)));

  compile("main.wasm", "entry.book", "entry.wasm");
  compile("entry.wasm", "main.wasm", "fast.wasm");
  ok(!same("main.wasm", "fast.wasm"), "entry pass made no change");
  compile("main.wasm", "incremental.book", "incremental.wasm");
  for (const stage of ["main", "entry", "incremental"]) {
    compile("fast.wasm", stage + ".book", stage + ".again.wasm");
    ok(same(stage + ".wasm", stage + ".again.wasm"), stage + " failed to reproduce");
  }
  compile("entry.again.wasm", "main.again.wasm", "fast.again.wasm");
  ok(same("fast.wasm", "fast.again.wasm"), "linked compiler failed to reproduce");
}
