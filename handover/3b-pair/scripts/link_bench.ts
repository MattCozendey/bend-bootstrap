import { readFileSync } from "node:fs";
import { getSession, getStop } from "../../../src/Session/host.ts";
const module = new WebAssembly.Module(readFileSync(process.argv[2]!));
const modes = process.argv[3]!.split(",").map(Number);
for (const mode of modes)
  for (const n of process.argv[4]!.split(",").map(Number)) for (const s of (process.argv[5] ?? "0").split(",").map(Number)) {
    const input = new Uint8Array([mode, n & 255, (n >> 8) & 255, n >> 16, s]);
    const times: number[] = [];
    let out = "";
    for (let k = 0; k < 5; k++) {
      const session = getSession(module);
      const start = performance.now();
      try {
        out = Buffer.from(getStop(session, input).bytes).toString("hex");
      } catch (error) {
        out = String(error);
      }
      times.push(performance.now() - start);
      if (times[0]! > 20000) break;
    }
    const ms = Math.min(...times);
    console.log(`mode ${mode} n ${n} steps ${s}: ${ms.toFixed(2)} ms, ${((ms * 1000) / n).toFixed(2)} us per value, out ${out} = ${out.match(/../g)?.reduceRight((x, y) => x * 256 + parseInt(y, 16), 0)}`);
  }
