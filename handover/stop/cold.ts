// cold.ts KIND CASE GROUPS: a run with an empty driver cache, then one with what it left
import { mkdtempSync, writeFileSync } from "node:fs"; import { basename } from "node:path";
import { LARGE, SMALL } from "./cases.ts";
const [k = "both", n = "work8", g = "8"] = process.argv.slice(2), c = ({ ...SMALL, ...LARGE })[n]!, T = mkdtempSync("/tmp/cold-");
writeFileSync(`${T}/in`, c.input);
for (const t of ["cold", "warm"]) { const s = Date.now(); const p = Bun.spawnSync([process.env.HOST ?? `${import.meta.dir}/spvhost`, "--stats", "--groups", g, "--turns", "2000", `${import.meta.dir}/${basename(c.file, ".bend")}.${k}.spirv`, `${T}/in`], { env: { ...process.env, MESA_SHADER_CACHE_DIR: T }, stdout: "pipe", stderr: "pipe", timeout: 60000 });
  console.log(k, n, t, Date.now() - s, "ms", p.exitCode === 0 && Buffer.from(c.want).equals(p.stdout) ? "right" : `exit ${p.exitCode} ${p.stderr.toString().slice(-160)}`); }
