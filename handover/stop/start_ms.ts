// start_ms.ts N KIND..: what the start of the lane module costs. For each case the least and the middle wall time in ms of N runs of the whole process, the kinds in a new order each time, and the
// middle number of dispatches. No option but --stats, as a user runs it. FIXED=G: --turns 2000 --groups G. CASES, HOST. From .cache/lanes, alone on the machine
import { mkdtempSync, writeFileSync } from "node:fs"; import { basename } from "node:path"; import { getWorkCase } from "../../src/Targets/shared/tests/gates.ts"; import { LARGE, SMALL } from "./cases.ts";
const N = Number(process.argv[2]), ks = process.argv.slice(3), D = import.meta.dir, T = mkdtempSync("/tmp/st-"), G = process.env.FIXED;
const all: any = { ...SMALL, ...LARGE }; for (const [s, d] of [["argument", 6], ["chain", 63], ["constructor", 6], ["even", 6], ["four", 3], ["pair", 6]] as const) all[`883${s}`] = getWorkCase(s, d, 883, 2532112662);
const mid = (a: number[]) => a.toSorted((x, y) => x - y)[a.length >> 1]!;
for (const n of process.env.CASES!.split(",")) { const c = all[n]; writeFileSync(`${T}/in`, c.input); const ms = ks.map(() => [] as number[]), ds = ks.map(() => [] as number[]);
  for (let r = 0; r < N; r++) for (const i of ks.map((_, i) => [Math.random(), i]).toSorted((a, b) => a[0]! - b[0]!).map((x) => x[1]!)) { const s = performance.now(), p = Bun.spawnSync([`${D}/${process.env.HOST ?? "spvhost"}`, "--stats", ...(G ? ["--turns", "2000", "--groups", G] : []), `${D}/${basename(c.file, ".bend")}.${ks[i]}.spirv`, `${T}/in`], { stdout: "pipe", stderr: "pipe" });
    ms[i]!.push(performance.now() - s); const e = p.stderr.toString(); ds[i]!.push((e.match(/"turns":/g) ?? []).length); if (p.exitCode !== 0 || !Buffer.from(c.want).equals(p.stdout)) console.log("BAD", n, ks[i], e.slice(-90)); }
  console.log(n.padEnd(15), ks.map((k, i) => `${k} ${Math.min(...ms[i]!).toFixed(0)}/${mid(ms[i]!).toFixed(0)}(${(100 * mid(ms[i]!) / mid(ms[0]!) - 100).toFixed(1)}%) ${mid(ds[i]!)}d`).join(" | ")); }
