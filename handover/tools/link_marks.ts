// link_marks.ts [ROOT]: gives Nums of src/Targets/Spirv/Link/proofs/rel.bend a third field, the marks of the forks, in each file that has one. Run it one time, on a tree without the field.
// A pattern of Nums binds ms. A value Nums{ps, ls} gets the ms that is there; a def that has none gets a parameter ms behind ls (or behind ps), and so do the defs that call it.
// The files PLAIN are of a program with no lanes: they give Nil{}.

// Imports
import { readdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";

// Types
type Block = { file: string; name: string; head: string; body: string };
type Taker = { at: number };

// Constants
const ROOT = resolve(process.argv[2] ?? ".");
const BASE = join(ROOT, "src/Targets/Spirv");
const REL = join(BASE, "Link/proofs/rel.bend");
const PLAIN = /\/(session|turn_out|session_[a-z_]*|turn_[a-z_]*)\.bend$|Spirv\/proofs\/|Build\/proofs\/|Machine\/proofs\//;
const FIELD = "+ms: Re.Marks()";
const TYPES = `# What the headers of the frames of a function say: whether a frame of it is a fork, and whether the call beside goes on under a frame of it
type Mark is Data:
  Mark{f: Nt.Fn, fork: Bool, beside: Bool}

def Marks() -> Data:
  List<&2, Mark>

# the places of the functions, the numbers of the labels, and the marks of the forks
type Nums is Data:
  Nums{ps: Pl.Places, ls: Lb.Labels, ms: Marks()}`;

// Functions
const listFiles = (dir: string): string[] =>
  readdirSync(dir, { withFileTypes: true }).flatMap(e => (e.isDirectory() ? listFiles(join(dir, e.name)) : e.name.endsWith(".bend") ? [join(dir, e.name)] : []));

// the place behind the bracket that closes the one at i
const getEnd = (s: string, i: number): number => {
  let depth = 0;
  for (let k = i; k < s.length; k++) {
    if ("({[".includes(s[k]!)) depth++;
    else if (")}]".includes(s[k]!) && --depth === 0) return k + 1;
  }
  return s.length;
};

// the parts of s between the commas that no bracket is around. A < is a bracket only behind a name, and - before > is none
const getParts = (s: string): string[] => {
  const cuts: number[] = [];
  let depth = 0;
  for (let k = 0; k < s.length; k++) {
    const c = s[k]!;
    if ("({[".includes(c) || (c === "<" && /\w/.test(s[k - 1] ?? ""))) depth++;
    else if (")}]".includes(c) || (c === ">" && !"-=".includes(s[k - 1] ?? "") && depth > 0)) depth--;
    else if (c === "," && depth === 0) cuts.push(k);
  }
  return [-1, ...cuts].map((c, i) => s.slice(c + 1, cuts[i] ?? s.length));
};

const hasMarks = (b: Block): boolean => /\bms\b/.test(b.head + b.body);
const getAliases = (s: string, file: string): Map<string, string> =>
  new Map([...s.matchAll(/^import (\S+\.bend) as (\w+)/gm)].map(m => [m[2]!, resolve(dirname(file), m[1]!)]));

const getBlocks = (file: string, s: string): Block[] =>
  s.split(/^(?=def |type |#|import )/m).map(t => {
    const m = /^def ([^\s(<]+)\(/.exec(t);
    const end = m ? getEnd(t, m[0].length - 1) : 0;
    return { file, name: m ? m[1]! : "", head: t.slice(0, end), body: t.slice(end) };
  });

// the patterns of a case, up to its colon, bind ms
const setPatterns = (t: string, nums: string): string =>
  t.replace(/^( *case )(.*)$/gm, (_, start: string, line: string) => {
    let end = 0;
    while (end < line.length && line[end] !== ":") end = "({[".includes(line[end]!) ? getEnd(line, end) : end + 1;
    const pattern = line.slice(0, end).replace(new RegExp(`(?<![\\w.])${nums}\\{(\\+?\\w+), (\\+?\\w+)\\}`, "g"), (_, a: string, b: string) => `${nums}{${a}, ${b}, ${a === "_" && b === "_" ? "_" : "+ms"}}`);
    return start + pattern + line.slice(end);
  });

const setValues = (t: string, nums: string, ms: string): string => {
  let out = "";
  let from = 0;
  for (const m of t.matchAll(new RegExp(`(?<![\\w.])${nums}\\{`, "g"))) {
    const open = m.index + m[0].length - 1;
    const end = getEnd(t, open);
    if (m.index < from || getParts(t.slice(open + 1, end - 1)).length !== 2) continue;
    out += t.slice(from, end - 1) + `, ${ms}}`;
    from = end;
  }
  return out + t.slice(from);
};

// each call of a def that takes ms gets it at its place
const setCalls = (t: string, takers: Map<string, Taker>, ms: string): string => {
  for (const [name, { at }] of takers) {
    const re = new RegExp(`(?<![\\w.])${name.replaceAll(".", "\\.")}\\(`, "g");
    let k = 0;
    for (let m = re.exec(t); m; re.lastIndex = k, m = re.exec(t)) {
      const open = m.index + m[0].length - 1;
      const end = getEnd(t, open);
      k = open + 1;
      const parts = getParts(t.slice(open + 1, end - 1));
      if (parts.length <= at) continue;
      const near = parts[at]!.trim();
      const value = /^Env\.l?s?p?s?\(/.test(near) ? near.replace(/^Env\.\w+/, "Env.ms") : ms;
      t = t.slice(0, open + 1) + [...parts.slice(0, at + 1), ` ${value}`, ...parts.slice(at + 1)].join(",") + t.slice(end - 1);
    }
  }
  return t;
};

const getPlace = (head: string): number => {
  const ps = getParts(head.slice(head.indexOf("(") + 1, -1));
  const find = (re: RegExp) => ps.findIndex(p => re.test(p.trim()));
  const ls = find(/^\+?-?(ls|lt): Lb\.Labels$/);
  return ls >= 0 ? ls : find(/^\+?-?(ps|full|all_bs|bs|rest_b)\b/);
};

// Side effects
const files = listFiles(BASE).filter(f => f !== REL);
// ins.bend says ProgEnv by the name that session.bend gives it, for a program with no lanes: here it is that of contracts.bend. So is the one def of session.bend that ins.bend uses for it
const INS = join(BASE, "Link/proofs/ins.bend");
const SESSION = join(BASE, "Link/proofs/session.bend");
const SHARED = "prog_env.same3";
const getText = (f: string): string => {
  const t = readFileSync(f, "utf8");
  if (f === INS) return t.replaceAll("Ss.ProgEnv(", "Ic.ProgEnv(");
  return f === SESSION ? t.replace(new RegExp(`^def ${SHARED}\\([^]*?^\\n`, "m"), d => d.replace(/(?<![\w.])ProgEnv\(/g, "Ic.ProgEnv(")) : t;
};
const texts = new Map(files.map(f => [f, getText(f)]));
const aliases = new Map(files.map(f => [f, getAliases(texts.get(f)!, f)]));
const getNums = (f: string): string => [...aliases.get(f)!].find(([, to]) => to === REL)?.[0] ?? "";
const blocks = files.flatMap(f => {
  const re = getNums(f);
  return getBlocks(f, texts.get(f)!).map(b => (re ? { ...b, body: setPatterns(b.body, `${re}.Nums`) } : b));
});

// which defs take ms
const takers = new Map<string, Taker>();
const getKey = (b: { file: string; name: string }) => `${b.file}#${b.name}`;
const getSeen = (f: string): Map<string, Taker> =>
  new Map([...takers].flatMap(([key, t]) => {
    const [file, name] = key.split("#") as [string, string];
    if (file === f) return [[name, t] as const];
    return [...aliases.get(f)!].filter(([, to]) => to === file).map(([a]) => [`${a}.${name}`, t] as const);
  }));
const isAsking = (b: Block, seen: Map<string, Taker>, nums: string): boolean => {
  const t = b.head + b.body;
  if (nums && setValues(t, nums, "ms") !== t) return true;
  return [...seen.keys()].some(n => t.includes(`${n}(`) && setCalls(t, new Map([[n, seen.get(n)!]]), "ms") !== t);
};
for (let more = true; more; ) {
  more = false;
  const seen = new Map(files.map(f => [f, getSeen(f)]));
  for (const b of blocks) {
    if (!b.name || (PLAIN.test(b.file) && b.name !== SHARED) || takers.has(getKey(b)) || hasMarks(b) || b.name === "Env.n") continue;
    const re = getNums(b.file);
    if (!isAsking(b, seen.get(b.file)!, re && `${re}.Nums`)) continue;
    const at = getPlace(b.head);
    if (at >= 0) takers.set(getKey(b), { at }), (more = true);
  }
}

const changed = new Map<string, string>();
for (const b of blocks) {
  const re = getNums(b.file);
  const own = takers.get(getKey(b));
  const ms = b.name === "Env.n" ? "Env.ms(e)" : own || hasMarks(b) ? "ms" : "Nil{}";
  const seen = getSeen(b.file);
  const fix = (t: string) => setCalls(re ? setValues(t, `${re}.Nums`, ms) : t, seen, ms);
  const params = own ? getParts(b.head.slice(b.head.indexOf("(") + 1, -1)) : [];
  const head = own ? `${b.head.slice(0, b.head.indexOf("(") + 1)}${[...params.slice(0, own.at + 1), ` ${FIELD.replace("Re.", re ? `${re}.` : "MISSING.")}`, ...params.slice(own.at + 1)].map(fix).join(",")})` : b.name ? b.head.slice(0, b.head.indexOf("(") + 1) + fix(b.head.slice(b.head.indexOf("(") + 1)) : b.head;
  const body = b.name || /^type/.test(b.body) ? fix(b.body) : b.body;
  changed.set(b.file, (changed.get(b.file) ?? "") + head + body);
}
for (const [f, t] of changed) if (t !== texts.get(f)) writeFileSync(f, t), console.log(f.slice(BASE.length + 1));

// the record Env of ins.bend has the field too, as its last one
const ins = readFileSync(INS, "utf8");
writeFileSync(INS, ins.replace("qs: Md.Bytes(), most: U32}", "qs: Md.Bytes(), most: U32, ms: Re.Marks()}").replace(/(case Env\{[^}]*)\}/g, "$1, _}").replace("ls, xs, qs, most}", "ls, xs, qs, most, Nil{}}")
  .replace("def Env.n(", "def Env.ms(e: Env) -> Re.Marks():\n  match e:\n    case Env{_, _, _, _, _, _, _, _, ms}: ms\n\ndef Env.n("));

const rel = readFileSync(REL, "utf8");
writeFileSync(REL, rel.replace(/# the places of the functions, and the numbers of the labels\ntype Nums is Data:\n.*\n/, `${TYPES}\n`)
  .replace(/case Nums\{(\w+), (\w+)\}/g, (_, a: string, b: string) => `case Nums{${a}, ${b}, _}`));
console.log(`${takers.size} defs take the marks`);
