// slim.ts FROM TO: copies the files that the roots import, without their laws
import { mkdirSync, readFileSync, writeFileSync, existsSync } from "node:fs";
import { dirname, join, posix } from "node:path";
const [from, to, ...roots] = process.argv.slice(2);
const seen = new Set<string>();
const go = (p: string) => {
  if (seen.has(p)) return; seen.add(p);
  const text = readFileSync(join(from!, p), "utf8");
  const out: string[] = []; let skip = false; let n = 0;
  for (const l of text.split("\n")) {
    if (/^law /.test(l)) { skip = true; n++; continue; }
    if (skip && /^\S/.test(l) && !/^[)\]}]/.test(l)) skip = false;
    if (!skip) out.push(l);
  }
  mkdirSync(dirname(join(to!, p)), { recursive: true });
  writeFileSync(join(to!, p), out.join("\n"));
  for (const m of text.matchAll(/^import (\.\S+) as/gm)) go(posix.join(posix.dirname(p), m[1]!));
};
roots.forEach(go);
console.log(seen.size, "files");
