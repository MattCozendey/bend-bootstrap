// a one-off check: in each of 6 batches, 8 WASM machines are stopped while they run. Threads and memory must not grow with the batches
import { readFileSync } from "node:fs";
import { getWasmMachine } from "./win/src/Targets/Wasm/Model/host.ts";
import * as G from "./win/src/Targets/shared/tests/gates.ts";
const state = () => `${Bun.spawnSync(["pwsh", "-NoProfile", "-Command", `$p=Get-Process -Id ${process.pid}; "$($p.Threads.Count) threads, $([math]::Round($p.PrivateMemorySize64/1MB)) MB"`]).stdout}`.trim();
const c = G.getWorkCase("even", 6, 100_000, 1); const module = new Uint8Array(readFileSync(`${import.meta.dirname}/win/.cache/Intel/work.wasm`));
const stops = process.argv[2] !== "keep";
console.log(stops ? "stopped in their step" : "never stopped", "| before", state());
for (let k = 0; k < 6; k++) {
  const ms = Array.from({ length: 8 }, () => getWasmMachine(module)); await Bun.sleep(300);
  ms.forEach((m) => m.step([c.input])); await Bun.sleep(30); const busy = ms.filter((m) => !m.isDone(0)).length;
  if (stops) ms.forEach((m) => m.stop()); await Bun.sleep(3000); Bun.gc(true); await Bun.sleep(200); console.log(`batch ${k}, ${busy} busy at the stop:`, state());
}
process.exit(0);
