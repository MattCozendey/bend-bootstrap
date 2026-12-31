import { runModule } from "../../src/Shared/shared.ts";
const D = `${import.meta.dir}/`;
for (const p of process.argv.slice(2)) {
  const t: Record<string, number[]> = { spirv: [], group: [] };
  for (let i = 0; i < 9; i++) for (const c of i % 2 ? ["spirv", "group"] : ["group", "spirv"]) { const s = performance.now(); runModule(`${D}${c}-compile.wasm`, `${D}${p}.book`, `${D}o.spirv`); t[c]!.push(performance.now() - s); }
  console.log(p, Object.entries(t).map(([c, v]) => `${c} least ${Math.min(...v).toFixed(0)} ms, median ${v.toSorted((a, b) => a - b)[4]!.toFixed(0)}`).join(" | "));
}
