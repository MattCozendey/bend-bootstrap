// memory.ts KIND SECONDS SEED [CASE,..]: random limits of memory, lanes and turns, also from dispatch to dispatch. A limit with which one lane of KIND gives
// the wanted result must give it on all lanes. Below it, that or "out of memory", never another end. Env OLD=one also compares the least memory with that module
import { mkdtempSync, writeFileSync } from "node:fs";
import { basename, join } from "node:path";
import { LARGE, SMALL } from "./cases.ts";
const D = import.meta.dir;
const [kind = "stop", secs = "50", seed = "1", only] = process.argv.slice(2);
const T = mkdtempSync(join(D, "mem-")), all = { ...SMALL, ...LARGE };
let x = Number(seed) >>> 0 || 1;
const rnd = (n: number) => { x ^= x << 13; x >>>= 0; x ^= x >>> 17; x ^= x << 5; x >>>= 0; return x % n; };
const names = only?.split(",") ?? Object.keys(SMALL);
const run = (k: string, n: string, args: string[]) => {
  const c = all[n]!, input = join(T, n);
  writeFileSync(input, c.input);
  const p = Bun.spawnSync([join(D, process.env.HOSTBIN ?? "spvhost"), "--stats", ...args, join(D, `${basename(c.file, ".bend")}.${k}.spirv`), input], { timeout: 100_000, stdout: "pipe", stderr: "pipe" });
  const said = p.stderr.toString().trim().split("\n").at(-1) ?? "";
  let s: any = {}; try { s = JSON.parse(said); } catch {}
  return { ok: p.exitCode === 0 && Buffer.from(c.want).equals(p.stdout), oom: /out of memory/i.test(said), code: p.exitCode, said: said.slice(0, 150), stops: s.stops ?? 0, n: s.dispatches?.length, pages: Math.max(...(s.pages ?? [0])) };
};
const least = new Map<string, number>();
const getLeast = (k: string, n: string): number => {
  const key = `${k} ${n}`; if (least.has(key)) return least.get(key)!;
  let lo = 0, hi = run(k, n, ["--groups", "1"]).pages;
  while (hi - lo > 1) { const m = (lo + hi) >> 1; if (run(k, n, ["--groups", "1", "--max-pages", `${m}`]).ok) hi = m; else lo = m; }
  least.set(key, hi); return hi;
};
const end = Date.now() + Number(secs) * 1000;
let [runs, good, oom, bad, stops] = [0, 0, 0, 0, 0];
const L = [1, 2, 3, 8, 32, 64, 128], TU = [100, 300, 500, 1000, 2000];
while (Date.now() < end) {
  const n = names[rnd(names.length)]!, l = getLeast(kind, n);
  if (process.env.OLD) { const o = getLeast(process.env.OLD, n); if (o !== l) { bad++; least.set(`${process.env.OLD} ${n}`, l); console.log(`MORE ${n}: one lane needs ${l} pages, ${o} in ${process.env.OLD}`); } }
  const low = rnd(6) === 0, max = low ? Math.max(1, l - 1 - rnd(8)) : l + (rnd(2) ? rnd(12) : rnd(800));
  const how = rnd(2) ? ["--turns", `${TU[rnd(5)]}`, "--groups", `${L[rnd(7)]}`] : ["--rounds", Array.from({ length: 1 + rnd(9) }, () => `${TU[rnd(5)]}:${L[rnd(7)]}`).join(",")];
  const r = run(kind, n, [...how, "--max-pages", `${max}`]);
  runs++; stops += r.stops;
  if (r.ok) good++; else if (low && r.oom) oom++; else { bad++; console.log(`FAIL ${n} max ${max} (least ${l}) ${how.join(" ")}: exit ${r.code} ${r.said}`); }
}
console.log(`${kind} seed ${seed}: ${runs} runs, ${good} right, ${oom} out of memory where one lane is too, ${bad} BAD, ${stops} stops`);
