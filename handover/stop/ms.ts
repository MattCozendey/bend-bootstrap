// ms.ts CASES KIND:GROUPS..: the least and the middle time in ms of 9 runs, taken in turn, with a warm driver cache
import { mkdtempSync, writeFileSync } from "node:fs"; import { basename } from "node:path";
import { LARGE, SMALL } from "./cases.ts";
const [ns, ...ks] = process.argv.slice(2), T = mkdtempSync("/tmp/ms-");
for (const n of ns!.split(",")) { const c = ({ ...SMALL, ...LARGE })[n]!, all = ks.map(() => [] as number[]); writeFileSync(`${T}/in`, c.input);
  for (let r = 0; r < 9; r++) ks.forEach((x, i) => { const [k, g] = x.split(":"); const s = performance.now(); const p = Bun.spawnSync([process.env.HOST ?? `${import.meta.dir}/spvhost`, "--groups", g!, "--turns", "2000", `${import.meta.dir}/${basename(c.file, ".bend")}.${k}.spirv`, `${T}/in`], { env: { ...process.env, MESA_SHADER_CACHE_DIR: `${import.meta.dir}/warm` }, stdout: "pipe", stderr: "pipe", timeout: 20000 });
    if (p.exitCode !== 0 || !Buffer.from(c.want).equals(p.stdout)) console.log("BAD", n, x, p.stderr.toString().slice(-100)); all[i]!.push(performance.now() - s); });
  console.log(n, ks.map((x, i) => { const a = all[i]!.sort((a, b) => a - b); return `${x} ${a[0]!.toFixed(0)}/${a[4]!.toFixed(0)}`; }).join("  ")); }
