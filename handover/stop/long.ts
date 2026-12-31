// long.ts KIND SECONDS SEED: random runs with LONG dispatches, 20,000 to 1,000,000 turns, and limits of memory. A limit with which one lane is right must be right on all lanes. HOSTBIN=spvcheck with
// CHECK=1 (host_ready.patch) also says PAST when the first lane uses more pages than there are. From .cache/lanes
import { mkdtempSync, writeFileSync } from "node:fs"; import { basename, join } from "node:path"; import { LARGE, SMALL } from "./cases.ts";
const [k, secs, seed] = process.argv.slice(2), D = import.meta.dir, all: any = { ...SMALL, ...LARGE }, T = mkdtempSync(join(D, "long-")), end = Date.now() + 1000 * Number(secs); let x = Number(seed);
const rnd = (n: number) => { x ^= x << 13; x >>>= 0; x ^= x >>> 17; x ^= x << 5; x >>>= 0; return x % n; }, names = ["keep11", "keep13", "bitonic12", "work8", "keep13", "keep11"], least = new Map<string, number>();
const run = (n: string, a: string[]) => { const c = all[n], i = join(T, n); writeFileSync(i, c.input); const p = Bun.spawnSync([join(D, process.env.HOSTBIN ?? "spvhost"), "--stats", ...a, join(D, `${basename(c.file, ".bend")}.${k}.spirv`), i], { stdout: "pipe", stderr: "pipe", timeout: 100000 }), s = p.stderr.toString();
  return { ok: p.exitCode === 0 && Buffer.from(c.want).equals(p.stdout), oom: /out of memory/.test(s), slow: /in time/.test(s) || p.exitCode === null, past: s.match(/PAST.*/)?.[0], pages: Math.max(...(s.match(/"pages":\[([^\]]*)/)?.[1] ?? "0").split(",").map(Number)), said: s.slice(0, 120) }; };
const getLeast = (n: string) => { if (!least.has(n)) { let lo = 0, hi = run(n, ["--groups", "1", "--turns", "20000"]).pages; while (hi - lo > 1) { const m = (lo + hi) >> 1; if (run(n, ["--groups", "1", "--turns", "20000", "--max-pages", `${m}`]).ok) hi = m; else lo = m; } least.set(n, hi); } return least.get(n)!; };
let runs = 0, right = 0, oom = 0, slow = 0, past = 0, bad = 0;
while (Date.now() < end) { const n = names[rnd(6)]!, l = getLeast(n), max = Math.max(1, l - 10 + rnd([40, 200, 800][rnd(3)]!)), t = () => [20000, 50000, 100000, 200000, 500000, 1000000][rnd(6)]!, g = [2, 3, 4, 8, 8, 32][rnd(6)]!;
  const a = [...(rnd(2) ? ["--turns", `${t()}`, "--groups", `${g}`] : ["--rounds", Array.from({ length: 1 + rnd(3) }, () => `${rnd(3) ? t() : 500}:${g}`).join(",")]), "--max-pages", `${max}`], r = run(n, a); runs++;
  if (r.past) { past++; if (past < 6) console.log("PAST", n, `least ${l}`, a.join(" "), r.past, r.ok ? "right" : "NOT RIGHT"); }
  if (r.ok) right++; else if (r.slow) slow++; else if (r.oom && max < l) oom++; else { bad++; if (bad < 8) console.log("BAD", n, `least ${l}`, a.join(" "), r.said); } }
console.log(`${k} seed ${seed}: ${runs} runs, ${right} right, ${oom} out of memory below one lane's least, ${slow} longer than the host waits, ${past} PAST, ${bad} BAD`);
