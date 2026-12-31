import { readFileSync } from "node:fs"; import { dirname, resolve, relative } from "node:path";
const st = new Map<string, number>(); const path: string[] = []; const seen = new Set<string>();
const go = (f: string) => { if (st.get(f) === 2) return; if (st.get(f) === 1) { const c = [...path.slice(path.indexOf(f)), f].map((x) => relative("src", x)).join(" -> "); if (!seen.has(c)) { seen.add(c); console.log("CYCLE", c); } return; } st.set(f, 1); path.push(f); let t = ""; try { t = readFileSync(f, "utf8"); } catch {} for (const m of t.matchAll(/^import\s+(\S+\.bend)/gm)) go(resolve(dirname(f), m[1]!)); path.pop(); st.set(f, 2); };
go(resolve(process.argv[2] ?? "src/main.bend")); console.log("files", st.size);
