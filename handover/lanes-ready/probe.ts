import { writeFileSync } from "node:fs"; import { join } from "node:path"; import { worker } from "./progs.ts";
const f = join(import.meta.dir, "work/probe.spv"); const X = join(import.meta.dir, "probe/target/release/probe.exe"); const nonce = Math.floor(Date.now() / 1000) % 1e8 * 10;
for (const d of ["Intel", "NVIDIA"]) for (const n of [20, 2000, 8000]) { const m = worker(n, nonce + n); writeFileSync(f, new Uint8Array(m.buffer));
  for (const modes of [["f", "f", "n", "f", "n"], ["f", "n", "f"], ["n", "f"]]) console.log(d, n, m.length, "words\n" + Bun.spawnSync([X, d, f, ...modes]).stdout.toString().trimEnd()); }
