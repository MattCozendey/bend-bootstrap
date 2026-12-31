import { readFileSync, existsSync } from "node:fs"; import { dirname, resolve } from "node:path";
const seen = new Set<string>(); const go = (f: string) => { if (seen.has(f) || !existsSync(f)) return; seen.add(f); for (const m of readFileSync(f, "utf8").matchAll(/^import\s+(\S+\.bend)/gm)) go(resolve(dirname(f), m[1]!)); };
go(resolve("src/main.bend")); if (process.env.LIST) console.log([...seen].map((f) => f.slice(process.cwd().length + 1)).sort().join("\n")); for (const f of process.argv.slice(2)) if (!seen.has(resolve(f))) console.log("NOT REACHED", f); console.log(seen.size, "files");
