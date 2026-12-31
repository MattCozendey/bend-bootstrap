// start_ms.ts N: the start of the lane module. For each case the least and the middle wall time in ms of N runs of the whole process, taken in turn, and the middle number of
// dispatches: today's module (one), and the lane compiler (prod) with each host of HOSTS (names in .cache/lanes). No option but --stats, as a user runs it. FIXED=G: --turns 2000 --groups G
import { mkdtempSync, writeFileSync } from "node:fs"; import { basename } from "node:path"; import { getWorkCase } from "../../src/Targets/shared/tests/gates.ts"; import { LARGE, SMALL } from "./cases.ts";
const N = Number(process.argv[2] ?? 7), D = import.meta.dir, T = mkdtempSync("/tmp/st-"), hosts = (process.env.HOSTS ?? "spvhost").split(","), G = process.env.FIXED;
const shapes = ([["argument", 6], ["chain", 63], ["constructor", 6], ["even", 6], ["four", 3], ["pair", 6]] as const).map(([s, d]) => [`${s} 883`, getWorkCase(s, d, 883, 2532112662)] as const);
const all: any = { ...SMALL, ...LARGE }, cases = [...shapes, ...(process.env.CASES ?? "keep,bitonic,share_rounds,arrays_kept,turns,keep11,bitonic12").split(",").filter((n) => all[n]).map((n) => [n, all[n]] as const)];
const mid = (a: number[]) => a.toSorted((x, y) => x - y)[a.length >> 1]!;
for (const [n, c] of cases) { writeFileSync(`${T}/in`, c.input); const ks = [["one", hosts[0]!], ...hosts.map((h) => ["prod", h])], ms = ks.map(() => [] as number[]), ds = ks.map(() => [] as number[]);
  for (let r = 0; r < N; r++) ks.forEach(([k, h], i) => { const s = performance.now(), p = Bun.spawnSync([`${D}/${h}`, "--stats", ...(G ? ["--turns", "2000", "--groups", G] : []), `${D}/${basename(c.file, ".bend")}.${k}.spirv`, `${T}/in`], { stdout: "pipe", stderr: "pipe" });
    ms[i]!.push(performance.now() - s); const e = p.stderr.toString(); ds[i]!.push((e.match(/"turns":/g) ?? []).length); if (p.exitCode !== 0 || !Buffer.from(c.want).equals(p.stdout)) console.log("BAD", n, k, h, e.slice(-90)); });
  console.log(n.padEnd(16), ks.map(([k, h], i) => `${k}@${h} ${Math.min(...ms[i]!).toFixed(0)}/${mid(ms[i]!).toFixed(0)} ms ${mid(ds[i]!)} d`).join(" | ")); }
