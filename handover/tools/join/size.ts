// size.ts ROOT.. : bytes that each root reaches, alone and together, and the files that no root reaches of those that main reaches
import { readFileSync, existsSync } from "node:fs"; import { dirname, resolve } from "node:path";
const reach = (r: string) => { const seen = new Map<string, number>(); const go = (f: string) => { if (seen.has(f) || !existsSync(f)) return; const t = readFileSync(f, "utf8"); seen.set(f, Buffer.byteLength(t)); for (const m of t.matchAll(/^import\s+(\S+\.bend)/gm)) go(resolve(dirname(f), m[1]!)); }; go(resolve(r)); return seen; };
const main = reach("src/main.bend"); const all = new Set<string>(); const mb = (m: Map<string, number>) => (Array.from(m.values()).reduce((a, b) => a + b, 0) / 1e6).toFixed(2);
console.log("main", main.size, mb(main)); for (const r of process.argv.slice(2)) { const m = reach(r); m.forEach((_, k) => all.add(k)); console.log(r, m.size, mb(m)); }
const miss = Array.from(main.keys()).filter((f) => !all.has(f)); if (process.argv.length > 2) console.log("not reached:", miss.length, miss.slice(0, 10).join("\n"));
