// shake.ts FROM TO FILE.. : copies only the defs, laws and types that the FILEs reach, with the proofs of the laws; writes TO/root.bend
import { mkdirSync, readFileSync, writeFileSync, rmSync, existsSync } from "node:fs";
import { dirname, join, posix } from "node:path";
import { Glob } from "bun";
const [from, to, ...roots] = process.argv.slice(2) as [string, string, ...string[]];
type Chunk = { kind: string; name: string; text: string; tokens: string[] };
type File = { imports: Map<string, string>; lines: Map<string, string>; chunks: Chunk[]; by: Map<string, Chunk[]> };
const TOKEN = /[A-Za-z_][\w]*(?:\.[\w]+)*/g;
const parse = (p: string): File => {
  const imports = new Map<string, string>(), lines = new Map<string, string>(); const chunks: Chunk[] = [];
  let cur: string[] | null = null; const done = () => { if (cur) { const t = cur.join("\n"); const m = /^(def|law|type) ([\w.~]+)/.exec(t); if (m) { const code = t.split("\n").map((l) => l.replace(/^\s*#.*$/, "")).join("\n"); chunks.push({ kind: m[1]!, name: m[2]!, text: code.trimEnd(), tokens: [...new Set(code.match(TOKEN) ?? [])] }); } } cur = null; };
  for (const l of readFileSync(join(from, p), "utf8").split("\n")) {
    const im = /^import (\.\S+) as (\w+)/.exec(l);
    if (im) { done(); imports.set(im[2]!, posix.join(posix.dirname(p), im[1]!)); lines.set(im[2]!, l); continue; }
    if (/^(def|law|type) /.test(l)) { done(); cur = [l]; continue; }
    if (l.startsWith("#")) continue;
    if (/^[^\s)\]}]/.test(l)) { done(); continue; }
    if (cur) cur.push(l);
  }
  done();
  const by = new Map<string, Chunk[]>(); for (const c of chunks) by.set(c.name, [...(by.get(c.name) ?? []), c]);
  return { imports, lines, chunks, by };
};
const files = new Map<string, File>();
const get = (p: string) => { let f = files.get(p); if (!f) { f = parse(p); files.set(p, f); } return f; };
// proofs: law key -> [file, chunk]
const proofs = new Map<string, [string, Chunk]>();
for (const q of new Glob("src/**/*.bend").scanSync({ cwd: from })) {
  const p = q.replaceAll("\\", "/"); const f = get(p);
  for (const c of f.chunks) if (c.kind === "def") {
    const i = c.name.indexOf("."); const a = i < 0 ? "" : c.name.slice(0, i);
    const t = f.imports.get(a);
    if (t && existsSync(join(from, t)) && get(t).by.get(c.name.slice(i + 1))?.some((x) => x.kind === "law")) proofs.set(`${t}:${c.name.slice(i + 1)}`, [p, c]);
    if (f.by.get(c.name)!.some((x) => x.kind === "law")) proofs.set(`${p}:${c.name}`, [p, c]);
  }
}
const kept = new Map<string, Set<Chunk>>(); const missing: string[] = [];
const work: [string, Chunk][] = [];
const add = (p: string, c: Chunk) => { let s = kept.get(p); if (!s) { s = new Set(); kept.set(p, s); for (const t of get(p).chunks) if (t.kind === "type") add(p, t); } if (!s.has(c)) { s.add(c); work.push([p, c]); if (c.kind === "law") { const g = proofs.get(`${p}:${c.name}`); if (g) add(...g); else missing.push(`${p}:${c.name}`); } } };
const touch = (p: string) => { if (!kept.has(p)) { kept.set(p, new Set()); for (const t of get(p).chunks) if (t.kind === "type") add(p, t); } };
const ref = (p: string, name: string) => { const f = get(p); const cs = f.by.get(name); if (cs) for (const c of cs) add(p, c); };
const isProofOf = (f: File, c: Chunk) => { const i = c.name.indexOf("."); const t = i < 0 ? undefined : f.imports.get(c.name.slice(0, i)); return t !== undefined && c.kind === "def" && !!get(t).by.get(c.name.slice(i + 1)); };
for (const r of roots) { touch(r); for (const c of get(r).chunks) add(r, c); }
while (work.length) {
  const [p, c] = work.pop()!; const f = get(p);
  for (const t of c.tokens) {
    ref(p, t);
    const i = t.indexOf("."); const a = i < 0 ? t : t.slice(0, i); const q = f.imports.get(a);
    if (q && i > 0) { touch(q); ref(q, t.slice(i + 1)); }
  }
}
rmSync(to, { recursive: true, force: true });
let n = 0;
for (const [p, s] of kept) {
  const f = get(p); const cs = f.chunks.filter((c) => s.has(c)); n += cs.length;
  const used = new Set(cs.flatMap((c) => c.tokens.map((t) => t.split(".")[0]!)));
  const im = [...f.lines].filter(([a]) => used.has(a) && kept.has(f.imports.get(a)!)).map(([, l]) => l);
  mkdirSync(dirname(join(to, p)), { recursive: true });
  writeFileSync(join(to, p), ["import Base", ...im, "", ...cs.map((c) => c.text + "\n")].join("\n"));
}
const lawFiles = new Set([...kept].flatMap(([p, s]) => [...s].filter((c) => c.kind === "law").map((c) => proofs.get(`${p}:${c.name}`)?.[0]).filter((x): x is string => !!x)));
// a file comes after those that it imports, and after the proofs of the laws that it uses
const order: string[] = []; const seen = new Set<string>();
const visit = (p: string): void => {
  if (seen.has(p) || !kept.has(p)) return;
  seen.add(p);
  const f = get(p);
  for (const c of f.chunks) if (kept.get(p)!.has(c)) for (const t of c.tokens) {
    const i = t.indexOf("."); const q = i > 0 ? f.imports.get(t.slice(0, i)) : undefined;
    for (const [a, n] of [[p, t], [q, t.slice(i + 1)]] as [string | undefined, string][]) if (a && kept.has(a)) {
      visit(a);
      if (get(a).by.get(n)?.some((x) => x.kind === "law")) { const g = proofs.get(`${a}:${n}`); if (g) visit(g[0]); }
    }
  }
  if (lawFiles.has(p)) order.push(p);
};
for (const r of roots) visit(r);
const all = [...[...new Set([...order, ...lawFiles])].filter((p) => !roots.includes(p)), ...roots];
writeFileSync(join(to, "root.bend"), ["import Base", ...all.map((p, i) => `import ./${p} as M${i}`), ""].join("\n"));
console.log(`shaken: ${kept.size} files, ${n} chunks, ${lawFiles.size} files of proofs${missing.length ? `, OPEN: ${missing.join(" ")}` : ""}`);
