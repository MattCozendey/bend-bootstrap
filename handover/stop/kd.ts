// kd.ts SECONDS: how often a lane that said "I leave" finds the value one dispatch later, in runs of the variant kd (1,000,000 for each time in the collections of the others)
import { writeFileSync } from "node:fs"; import { basename } from "node:path"; import { LARGE, SMALL } from "./cases.ts";
const all: any = { ...SMALL, ...LARGE }, end = Date.now() + 1000 * Number(process.argv[2] ?? 40); let shown = false;
for (const t of [100, 150, 250, 400, 700, 2000]) for (const n of ["work_even", "work_chain", "keep", "bitonic", "keep11"]) for (const g of [4, 8, 32]) { if (Date.now() > end) break;
  const c = all[n], i = `/tmp/kd.${n}`; writeFileSync(i, c.input);
  const p = Bun.spawnSync(["./spvhost", "--stats", "--groups", `${g}`, "--turns", `${t}`, `${basename(c.file, ".bend")}.kd.spirv`, i], { stdout: "pipe", stderr: "pipe", timeout: 30000 });
  const s = p.stderr.toString().trim().split("\n").at(-1)!; if (!shown) { console.log(Object.keys(JSON.parse(s)).join(" ")); shown = true; }
  const big = (JSON.stringify(JSON.parse(s)).match(/\d{7,}/g) ?? []).map(Number).filter((x) => x < 1e9), ok = p.exitCode === 0 && Buffer.from(c.want).equals(p.stdout);
  if (big.length || !ok) console.log(n, g, "lanes", t, "turns:", big.map((x) => Math.floor(x / 1e6)).join(","), ok ? "right" : `WRONG ${p.exitCode} ${s.slice(0, 90)}`); }
