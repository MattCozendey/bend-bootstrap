// leaves.ts BASE : the imports of src/main.bend whose closure has a file changed since BASE, with the size of the closure in MB; smallest first
import { readFileSync, existsSync } from "node:fs"; import { dirname, resolve } from "node:path"; import { execSync } from "node:child_process";
const ch = new Set(execSync(`git diff --name-only ${process.argv[2]} HEAD -- src`).toString().split("\n").filter((f) => f.endsWith(".bend") && f !== "src/main.bend").map((f) => resolve(f)));
const deps = new Map<string, string[]>(), size = new Map<string, number>(); const load = (f: string) => { if (deps.has(f) || !existsSync(f)) return; const t = readFileSync(f, "utf8"); size.set(f, t.length); const ds = Array.from(t.matchAll(/^import\s+(\S+\.bend)/gm), (m) => resolve(dirname(f), m[1]!)); deps.set(f, ds); ds.forEach(load); };
const main = resolve("src/main.bend"); load(main); const reach = (r: string) => { const s = new Set<string>(); const go = (f: string) => { if (s.has(f) || !deps.has(f)) return; s.add(f); deps.get(f)!.forEach(go); }; go(r); return s; };
const all = deps.get(main)!.map((f) => ({ f, r: reach(f) })).filter((x) => Array.from(x.r).some((f) => ch.has(f)));
// only the imports that no other import reaches
const top = all.filter((x) => !all.some((y) => y.f !== x.f && y.r.has(x.f)));
top.map((x) => ({ ...x, mb: Array.from(x.r).reduce((a, f) => a + size.get(f)!, 0) / 1e6 })).sort((a, b) => a.mb - b.mb).forEach((x) => console.log(x.mb.toFixed(1), x.f.slice(process.cwd().length + 1)));
