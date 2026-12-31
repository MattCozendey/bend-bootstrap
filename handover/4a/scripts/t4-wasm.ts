// t4-wasm.ts WORK: step 3 of tools/milestones.ts without the Lean interpreter, for the vector scripts only, twice, with the time. Run it from the root
// of a clean archive. It prints the totals of the report, and what is not as milestones.ts asks
import { mkdirSync, readdirSync } from "node:fs";
import { join, resolve } from "node:path";
const root = process.cwd();
const { getLake, run, runModule, SEED } = await import(join(root, "src/Shared/shared.ts"));
const { writeBooks } = await import(join(root, "src/Compiler/bench/books.ts"));
const { writeRunner } = await import(join(root, "src/Targets/Wasm/Model/tests/model.ts"));
const work = resolve(process.argv[2] ?? "");
const at = (f: string) => join(work, f);
mkdirSync(at("kept"), { recursive: true });
writeBooks([join(root, "src/Compiler/tests/forms.bend")], work);
runModule(SEED, at("forms.book"), at("forms.wasm"));
runModule(at("forms.wasm"), at("forms.book"), at("forms.bin"));
const only = readdirSync(join(root, "src/Targets/Wasm/Model/tests/bin")).filter((f) => /^(simd|relaxed).*\.bin\.wast$/.test(f)).map((f) => f.replace(/\.bin\.wast$/, "")).join(",");
const runner = writeRunner(at("kept"));
for (const k of [1, 2, 3]) {
  const out = at(`compiled${k}.log`);
  const t = performance.now();
  run(getLake(["lean", "src/Targets/Wasm/Model/scripts/WasmTests.lean"], { TESTS: join(root, "src/Targets/Wasm/Model/tests/bin"), OUT: out, PRIOR: at("prior.log"), ...runner, ONLY: only, FORMS: at("forms.bin") }));
  console.log(`run ${k}: ${((performance.now() - t) / 1000).toFixed(1)} s`);
}
