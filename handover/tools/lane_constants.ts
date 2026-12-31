// The constants and the ids of the two dispatch modules, for src/Targets/Spirv/Machine/proofs/group_ok.bend. In the repo root:
//   mkdir -p .cache/t && bun tools/compile.ts handover/tools/lane_constants.bend .cache/t/probe.wasm && bun handover/tools/lane_constants.ts
// It says for each: how many variables, the last id before the code (Wide), whether ok and the labels hold, and the constants.
import { writeFileSync, readFileSync } from "node:fs";
import { runModule } from "../../src/Shared/shared.ts";
for (const [n, b] of [["wait", []], ["group", [1]]] as const) {
  writeFileSync(`.cache/t/${n}.in`, new Uint8Array(b));
  const t = performance.now();
  runModule(".cache/t/probe.wasm", `.cache/t/${n}.in`, `.cache/t/${n}.out`);
  const o = readFileSync(`.cache/t/${n}.out`);
  const w = Array.from({ length: o.length / 4 }, (_, i) => o.readUInt32LE(4 * i));
  console.log(n, `${(performance.now() - t).toFixed(0)} ms, vars ${w[0]} id ${w[1]} ok ${w[2]} fresh ${w[3]} words ${w[4]} ks ${w[5]}`);
  console.log(w.slice(6).join(", "));
}
