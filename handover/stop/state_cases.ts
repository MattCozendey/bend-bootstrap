// state_cases.ts SECONDS SEED: runs of the modules of state_cases.sh with lanes that are away for one or many dispatches at a time: how many are right, and what c4 counts
import { mkdtempSync, writeFileSync } from "node:fs"; import { basename, join } from "node:path"; import { LARGE, SMALL } from "./cases.ts";
const D = import.meta.dir, all: any = { ...SMALL, ...LARGE }, T = mkdtempSync(join(D, "case-")), end = Date.now() + 1000 * Number(process.argv[2]); let x = Number(process.argv[3] ?? 3);
const rnd = (n: number) => { x ^= x << 13; x >>>= 0; x ^= x >>> 17; x ^= x << 5; x >>>= 0; return x % n; };
const got = Object.fromEntries(["c4", "c5", "c8", "c1"].map(k => [k, { runs: 0, bad: 0, stops: 0, late: 0, with: 0 }]));
while (Date.now() < end) for (const k of Object.keys(got)) {
  const n = ["work8", "keep11", "keep", "bitonic12", "work8"][rnd(5)]!, c = all[n], i = join(T, n), t = () => [200, 300, 500, 1000][rnd(4)]!, many = [2, 4, 8, 32, 64][rnd(5)]!;
  const away = Array.from({ length: [1, 1, 2, 3, 5, 9][rnd(6)]! }, () => `${t()}:${[1, 1, 1, 2, 3, 5][rnd(6)]}`), args = ["--rounds", [...Array.from({ length: 1 + rnd(3) }, () => `${t()}:${many}`), ...away].join(",")]; writeFileSync(i, c.input);
  const p = Bun.spawnSync([join(D, "spvhost"), "--stats", ...args, join(D, `${basename(c.file, ".bend")}.${k}.spirv`), i], { stdout: "pipe", stderr: "pipe", timeout: 60000 }), s = Number(p.stderr.toString().match(/"stops":(\d+)/)?.[1] ?? 0), g = got[k]!, ok = p.exitCode === 0 && Buffer.from(c.want).equals(p.stdout);
  g.runs++; g.stops += s % 100000; g.late += Math.floor(s / 100000); if (s >= 100000) g.with++; if (!ok) { g.bad++; console.log("BAD", k, n, args.join(" "), p.stderr.toString().slice(0, 90), p.exitCode); } }
console.log(JSON.stringify(got));
