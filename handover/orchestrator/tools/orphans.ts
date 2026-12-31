// orphans.ts : files of src that src/main.bend does not reach (tops only: not imported by another file)
import { readFileSync, existsSync } from "node:fs"; import { dirname, resolve, relative } from "node:path"; import { execSync } from "node:child_process";
const all = execSync("git ls-files 'src/*.bend'").toString().split("\n").filter(Boolean).map((f) => resolve(f)); const ims = new Map(all.map((f) => [f, existsSync(f) ? Array.from(readFileSync(f, "utf8").matchAll(/^import\s+(\S+\.bend)/gm), (m) => resolve(dirname(f), m[1]!)) : []] as const));
const seen = new Set<string>(); const go = (f: string) => { if (seen.has(f)) return; seen.add(f); (ims.get(f) ?? []).forEach(go); }; go(resolve("src/main.bend"));
const out = all.filter((f) => !seen.has(f)); const used = new Set(out.flatMap((f) => ims.get(f)!)); console.log(out.length, "not reached;", "tops:"); out.filter((f) => !used.has(f)).forEach((f) => console.log(relative("src", f)));
