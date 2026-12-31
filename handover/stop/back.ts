// back.ts SECONDS SEED: runs of the variant wb with little memory: how often the program goes back to its checkpoint, and that the result is right each time. wb adds to the
// stops for each way back: 10^8 while the first lane is parked, 10^7 in a collection, 10^6 with offers that others have, 10^5 else
import { mkdtempSync, writeFileSync } from "node:fs"; import { basename, join } from "node:path"; import { LARGE, SMALL } from "./cases.ts";
const D = import.meta.dir, all: any = { ...SMALL, ...LARGE }, T = mkdtempSync(join(D, "back-")), end = Date.now() + 1000 * Number(process.argv[2]); let x = Number(process.argv[3] ?? 3);
const rnd = (n: number) => { x ^= x << 13; x >>>= 0; x ^= x >>> 17; x ^= x << 5; x >>>= 0; return x % n; };
const run = (n: string, a: string[]) => { const c = all[n], i = join(T, n); writeFileSync(i, c.input); const p = Bun.spawnSync([join(D, "spvhost"), "--stats", ...a, join(D, `${basename(c.file, ".bend")}.wb.spirv`), i], { stdout: "pipe", stderr: "pipe", timeout: 60000 });
  const s = p.stderr.toString(); return { ok: p.exitCode === 0 && Buffer.from(c.want).equals(p.stdout), stops: Number(s.match(/"stops":(\d+)/)?.[1] ?? 0), pages: Math.max(...(s.match(/"pages":\[([^\]]*)/)?.[1] ?? "0").split(",").map(Number)), said: s.slice(0, 90) }; };
const names = ["keep", "bitonic", "work_even", "work_chain", "keep11"], least = new Map<string, number>(); const got = [0, 0, 0, 0]; let runs = 0, bad = 0;
const getLeast = (n: string) => { if (!least.has(n)) { let lo = 0, hi = run(n, ["--groups", "1", "--turns", "2000"]).pages; while (hi - lo > 1) { const m = (lo + hi) >> 1; if (run(n, ["--groups", "1", "--turns", "2000", "--max-pages", `${m}`]).ok) hi = m; else lo = m; } least.set(n, hi); } return least.get(n)!; };
while (Date.now() < end) { const n = names[rnd(5)]!, l = getLeast(n), max = l + rnd(3) * rnd(40), a = ["--groups", `${[2, 3, 4, 8, 32, 64][rnd(6)]}`, "--turns", `${[100, 300, 500, 1000, 2000][rnd(5)]}`, "--max-pages", `${max}`]; const r = run(n, a); runs++;
  [1e5, 1e6, 1e7, 1e8].forEach((k, i) => { if (Math.floor(r.stops / k) % 10) got[i]!++; }); if (!r.ok) { bad++; console.log("BAD", n, "least", l, a.join(" "), r.said); } }
console.log(`${runs} runs, ${bad} bad; ways back: ${got[3]} parked, ${got[2]} in a collection, ${got[1]} with offers, ${got[0]} else`);
