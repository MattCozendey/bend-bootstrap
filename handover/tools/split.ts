// Found on w39 4ca2c439: a part that has a template with a function for an argument also needs a use of it, else "no term was found for the type of ..".
// split.ts [N] : writes src/root_1.bend .. src/root_N.bend: the body of src/main.bend, each with a part of its imports, so that together they reach each file of it
import { readFileSync, existsSync, writeFileSync } from "node:fs"; import { dirname, resolve } from "node:path";
const N = Number(process.argv[2] ?? 2); const size = new Map<string, number>(), deps = new Map<string, string[]>();
const load = (f: string) => { if (deps.has(f) || !existsSync(f)) return; const t = readFileSync(f, "utf8"); size.set(f, Buffer.byteLength(t)); const ds = Array.from(t.matchAll(/^import\s+(\S+\.bend)/gm), (m) => resolve(dirname(f), m[1]!)); deps.set(f, ds); ds.forEach(load); };
const main = resolve("src/main.bend"); load(main);
// a law brings the files that prove it: def ALIAS.law, where ALIAS is an import of the file that states it
const src = new Map(Array.from(deps.keys(), (f) => [f, readFileSync(f, "utf8")] as const)); const laws = new Map(Array.from(src, ([f, t]) => [f, new Set(Array.from(t.matchAll(/^law ([\w.~]+)/gm), (m) => m[1]!))] as const)); const extra = new Map<string, string[]>();
for (const [f, t] of src) { const names = new Map(Array.from(t.matchAll(/^import\s+(\S+\.bend)\s+as\s+(\w+)/gm), (m) => [m[2]!, resolve(dirname(f), m[1]!)] as const)); for (const m of t.matchAll(/^def (\w+)\.([\w.]+)/gm)) { const g = names.get(m[1]!); if (g !== undefined && laws.get(g)?.has(m[2]!)) extra.set(g, [...(extra.get(g) ?? []), f]); } }
for (const [g, fs] of extra) if (g !== main) deps.set(g, [...new Set([...deps.get(g)!, ...fs])]);
const reach = (rs: string[]) => { const s = new Set<string>(); const go = (f: string) => { if (s.has(f) || !deps.has(f)) return; s.add(f); deps.get(f)!.forEach(go); }; rs.forEach(go); return s; };
const text = readFileSync(main, "utf8").split("\n"); const imports = text.filter((l) => /^import\s+\S+\.bend/.test(l)); const body = text.filter((l) => !/^import\s/.test(l)).join("\n"); const others = text.filter((l) => /^import\s/.test(l) && !/\.bend/.test(l));
const file = (l: string) => resolve("src", /^import\s+(\S+)/.exec(l)![1]!); const used = (l: string) => { const n = /\sas\s+(\S+)/.exec(l)?.[1]; return n !== undefined && new RegExp(`\\b${n}\\.`).test(body.replace(/^#.*$/gm, "")); };
const held = (l: string) => used(l) || /role_plain\.bend|proofs\/role_goes\.bend/.test(l); // the files that use the templates of goes_map and goes_slot
const always = imports.filter(held); const rest = imports.filter((l) => !held(l)).map((l) => ({ l, r: reach([file(l)]) }));
const sum = (s: Iterable<string>) => { let n = 0; for (const f of s) n += size.get(f) ?? 0; return n; };
const base = reach(always.map(file)); const sets = Array.from({ length: N }, () => new Set(base)); const parts: string[][] = Array.from({ length: N }, () => []);
rest.sort((a, b) => sum(b.r) - sum(a.r)); const left = [...rest];
while (left.length > 0) { // the least full root takes the import that adds the least beside what it has, the largest first at the start
  const k = sets.map((s, i) => [sum(s), i] as const).sort((a, b) => a[0] - b[0])[0]![1];
  const add = (x: { r: Set<string> }) => { let n = 0; for (const f of x.r) if (!sets[k]!.has(f)) n += size.get(f)!; return n; };
  const best = parts.some((p) => p.length === 0) ? left.reduce((a, b) => (add(b) > add(a) ? b : a)) : left.reduce((a, b) => (add(b) / sum(b.r) < add(a) / sum(a.r) ? b : a));
  left.splice(left.indexOf(best), 1); parts[k]!.push(best.l); best.r.forEach((f) => sets[k]!.add(f)); }
// a template with a function for an argument needs a use in each part that has it, when the whole tree has one
const code = new Map(Array.from(src, ([f, t]) => [f, t.replace(/^\s*#.*$/gm, "")] as const));
const temps = Array.from(code).flatMap(([f, t]) => Array.from(t.matchAll(/^def ([\w.]+)\((~[^\n]*)/gm)).filter((m) => /~\w+: [^~]*(@|->)/.test(m[2]!)).map((m) => ({ f, n: m[1]! })));
const alias = new Map(Array.from(code, ([f, t]) => [f, Array.from(t.matchAll(/^import\s+(\S+\.bend)\s+as\s+(\w+)/gm), (m) => [m[2]!, resolve(dirname(f), m[1]!)] as const)] as const));
const esc = (n: string) => n.replace(/\./g, "\\.");
const uses = new Map(temps.map(({ f, n }) => [`${f}:${n}`, Array.from(code).filter(([g, t]) => g !== main && (g === f ? new RegExp(`(^|[^\\w.~])${esc(n)}\\(~`, "m").test(t.replace(new RegExp(`^def ${esc(n)}\\(`, "gm"), "")) : alias.get(g)!.some(([a, h]) => h === f && new RegExp(`(^|[^\\w.])${a}\\.${esc(n)}\\(~`).test(t)))).map(([g]) => g)] as const));
sets.forEach((s, i) => { for (let more = true; more;) { more = false; for (const { f, n } of temps) if (s.has(f)) { const us = uses.get(`${f}:${n}`)!; if (us.length === 0 || us.some((g) => s.has(g))) continue; const add = (g: string) => sum(Array.from(reach([g])).filter((x) => !s.has(x))); const best = us.reduce((a, b) => (add(b) < add(a) ? b : a)); console.log(`root_${i + 1}: ${f.slice(resolve("src").length + 1)}:${n} takes ${best.slice(resolve("src").length + 1)} +${(add(best) / 1e6).toFixed(1)} MB`); reach([best]).forEach((x) => s.add(x)); more = true; } } });
const real = new Map(Array.from(src, ([f, t]) => [f, Array.from(t.matchAll(/^import\s+(\S+\.bend)/gm), (m) => resolve(dirname(f), m[1]!))] as const)); const plain = (rs: string[]) => { const s = new Set<string>(); const go = (f: string) => { if (s.has(f) || !real.has(f)) return; s.add(f); real.get(f)!.forEach(go); }; rs.forEach(go); return s; };
const more = parts.map((p, i) => { const have = plain([...always, ...p].map(file)); const out: string[] = []; for (const f of sets[i]!) if (!have.has(f)) { out.push(f); plain([f]).forEach((g) => have.add(g)); } return out; });
// each file of the root is imported in the order in which src/main.bend comes to it, so a body stands before its use
const order: string[] = []; const met = new Set<string>(); const walk = (f: string) => { if (met.has(f) || !real.has(f)) return; met.add(f); real.get(f)!.forEach(walk); order.push(f); }; walk(main);
const line = new Map(imports.map((l) => [file(l), l] as const));
parts.forEach((p, i) => { const keep = order.filter((f) => f !== main && sets[i]!.has(f)); writeFileSync(`src/root_${i + 1}.bend`, [...others, ...keep.map((f, j) => line.get(f) ?? `import ./${f.slice(resolve("src").length + 1)} as RootMore${j}`)].join("\n") + "\n\n" + body); });
const all = reach([main]); all.delete(main); const seen = new Set(sets.flatMap((s) => Array.from(s))); console.log("main", all.size, (sum(all) / 1e6).toFixed(1), "MB"); sets.forEach((s, i) => console.log(`root_${i + 1}`, s.size, (sum(s) / 1e6).toFixed(1), "MB", parts[i]!.length, "imports")); console.log("not reached", Array.from(all).filter((f) => !seen.has(f)).length);
