// laws.ts BASE WORK: whether each law of BASE's frozen/laws.txt (BASE: a commit) still means at least what it meant there.
//
//   [PROGRAM=solver.wasm] [TODAY=folder] bun tools/laws.ts BASE WORK
//
// For each law it says one of:
//   same      the statement is the same, up to the names of its defs (and how many it rests on)
//   equal     our solver finds new -> old and old -> new
//   stronger  it finds new -> old only; old -> new may still hold
//   CHANGED   it finds no new -> old, or the law or a program of it is gone: the owner has to look. The exit code is 1
//
// Each law is proven already, so new -> old alone says nothing: its proof could prove old again from the code of the programs. So
// the programs that the row names are opaque holes here. A proof that is found then holds for all programs of these types, and
// Law.Seals of src/Solver/Core/laws.bend is why: nothing that is not opaque rests on an opaque body. No other opaque def may rest
// on a program, since its body is checked with all defs transparent.
//
// BASE gives the rows, the programs that they hide, and the solver. So no pull request brings its own judge or hides more.
// TODAY is the tree that is judged, or else the one of this script: CI runs the script of BASE on the tree of the pull request.
//
// A statement needs no proof, so only the specs are read, and each open law of them gets a stub: a premise Empty, which fills it,
// and which is not part of the statement that is compared. This does not say that a law is proven: tools/milestones.ts finds it
// in the book of src/main.bend, and the verdict judges that.
//
// A row of frozen/laws.txt is a def that proves a law, and the programs that the law is about, with commas between them.

// imports

import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join, relative, resolve } from "node:path";
import { getSession, getTurn } from "../src/Session/host.ts";
import { getArgs, getPosixPath, REPO } from "../src/Shared/shared.ts";
import { type Effort, getAnswers, getReaches, sendBook } from "../src/Solver/scripts/ask.ts";
import { getBook, getDefs } from "../src/Solver/scripts/bytes.ts";
import { getCompact } from "../src/Solver/scripts/compact.ts";
import { type Def, getBookBytes, getRefs, type Name, readBook, type Term } from "../src/Solver/scripts/protocol.ts";

// types

type Side = "old" | "new";
type Row = { readonly law: Name; readonly programs: readonly Name[] };
type Book = ReadonlyMap<Name, Def>;
// the def that has the statement of a law: the law itself, or the def of a spec that its proof names as its type
type Place = { readonly file: string; readonly def: string };
type Entry = { readonly files: readonly string[]; readonly places: ReadonlyMap<Name, Place> };
// what a def says, without the names of the defs that it uses, and these in their order. id: its side and its name
type Node = { readonly id: string; readonly side: Side; readonly def: Def; readonly says: string; readonly refs: readonly string[] };
type Nodes = ReadonlyMap<string, Node>;
type Classes = ReadonlyMap<string, number>;
type Statement = { readonly root: string; readonly term: Term };

// constants

const SIDES = ["old", "new"] as const;
const ROWS = "frozen/laws.txt";
const TODAY = resolve(process.env.TODAY ?? REPO);
const ENTRY = "laws_entry.bend";
const STUB = "no_proof";
const EFFORT: Effort = { fuel: 20_000, passes: 16 };
// the bytes of a name of a book that are no letter of a Bend name (src/Front)
const CODE = /_([0-9a-f]{2})_/g;

// functions

const fail = (why: string): never => {
  throw Error(why);
};

const getRows = (text: string): readonly Row[] =>
  text
    .split("\n")
    .filter((line) => line !== "")
    .map((line) => {
      const [law = "", programs = ""] = line.split(" ");
      return { law, programs: programs.split(",").filter((name) => name !== "-") };
    });

const getGit = (...args: readonly string[]): Buffer => {
  const { success, stdout, stderr } = Bun.spawnSync(["git", ...args], { cwd: REPO });
  return success ? stdout : fail(`git ${args.join(" ")}: ${stderr}`);
};

// the source of BASE, and that of today
const writeTrees = (base: string, folder: string): void => {
  SIDES.forEach((side) => mkdirSync(join(folder, side)));
  writeFileSync(join(folder, "old.tar"), getGit("archive", base, "src"));
  const { success, stderr } = Bun.spawnSync(["tar", "-xf", "old.tar", "-C", "old"], { cwd: folder });
  if (!success) fail(`tar: ${stderr}`);
  cpSync(join(TODAY, "src"), join(folder, "new/src"), { recursive: true });
};

// the files that the file imports, by the names that it gives them
const getImports = (file: string): readonly (readonly [string, string])[] =>
  [...readFileSync(file, "utf8").matchAll(/^import\s+(\.\S+)\s+as\s+(\S+)/gm)].map(([, to = "", as = ""]) => [as, resolve(dirname(file), to)]);

const getReached = (file: string, seen: ReadonlySet<string> = new Set()): ReadonlySet<string> =>
  seen.has(file) || !existsSync(file) ? seen : getImports(file).reduce<ReadonlySet<string>>((all, [, to]) => getReached(to, all), new Set([...seen, file]));

const getEscaped = (name: string): string => name.replaceAll(".", "\\.");

// Front_2f_Gate_2f_proof_3a_Law.Module.Seals is Law.Module.Seals of Front/Gate/proof.bend. A proof whose type is a def of a
// spec, with no arguments, needs only that spec
const getPlace = (src: string, law: Name): Place | undefined => {
  const [path = "", def = ""] = law.replace(CODE, (_, code: string) => String.fromCharCode(Number.parseInt(code, 16))).replaceAll("__", "_").split(":");
  const file = join(src, `${path}.bend`);
  if (!existsSync(file)) return undefined;
  const [, as, to = ""] = new RegExp(`^def ${getEscaped(def)}\\(\\) -> ([\\w]+)\\.([\\w.]+)\\(\\):$`, "m").exec(readFileSync(file, "utf8")) ?? [];
  const spec = getImports(file).find(([name]) => name === as)?.[1];
  return spec === undefined ? { file, def } : { file: spec, def: to };
};

const getName = (src: string, { file, def }: Place): Name =>
  `${getPosixPath(relative(src, file)).replace(/\.bend$/, "")}:${def}`.replaceAll("_", "__").replaceAll("/", "_2f_").replaceAll(":", "_3a_");

// the laws of the file that none of these files proves
const getOpen = (file: string, files: readonly string[]): readonly string[] =>
  [...readFileSync(file, "utf8").matchAll(/^law (\S+):/gm)]
    .map(([, law = ""]) => law)
    .filter(
      (law) =>
        !files.some((other) =>
          [...(other === file ? [""] : []), ...getImports(other).flatMap(([as, to]) => (to === file ? [`${as}.`] : []))].some((as) =>
            new RegExp(`^def ${getEscaped(as + law)}\\(`, "m").test(readFileSync(other, "utf8")),
          ),
        ),
    );

// writes an entry that imports the files, and the stubs; gives the names of the laws that got one
const writeEntry = (src: string, entry: string, roots: readonly string[]): ReadonlySet<Name> => {
  const files = [...roots.reduce<ReadonlySet<string>>((seen, file) => getReached(file, seen), new Set())];
  const open = files.map((file) => ({ file, laws: getOpen(file, files) })).filter(({ laws }) => laws.length > 0);
  open.forEach(({ file, laws }) => {
    const text = readFileSync(file, "utf8");
    writeFileSync(file, laws.reduce((done, law) => done.replace(new RegExp(`^law ${getEscaped(law)}:`, "m"), (line) => `${line}\n  for ${STUB}: Empty`), text));
  });
  const imported = [...new Set([...roots, ...open.map(({ file }) => file)])];
  const lines = [
    "import Base",
    ...imported.map((file, i) => `import ./${getPosixPath(relative(src, file))} as M${i}`),
    ...open.flatMap(({ file, laws }) => laws.map((law) => `\ndef M${imported.indexOf(file)}.${law}(${STUB}):\n  match ${STUB}:`)),
    "\ndef main(p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:\n  p\n",
  ];
  writeFileSync(join(src, entry), lines.join("\n"));
  return new Set(open.flatMap(({ file, laws }) => laws.map((def) => getName(src, { file, def }))));
};

const readEntry = async (src: string, entry: string): Promise<Book> => {
  const book = join(src, `${entry}tt`);
  const child = Bun.spawn([process.execPath, join(REPO, "tools/compile.ts"), join(src, entry), book], {
    env: { ...process.env, UNCHECKED: "1" },
    stdout: "ignore",
    stderr: "pipe",
  });
  const said = await new Response(child.stderr).text();
  if ((await child.exited) !== 0) fail(`${book}: ${said}`);
  return new Map(readBook(getBook(getDefs(readFileSync(book)))).map((def) => [def.name, def]));
};

// The term with each def renamed. Its parts that are no terms are texts and numbers
const getRenamed = (term: Term, rename: (name: Name) => Name): Term => {
  const go = (part: unknown): unknown => (!Array.isArray(part) ? part : part[0] === "Ref" ? ["Ref", rename(part[1] as Name)] : part.map(go));
  return go(term) as Term;
};

const getTermRefs = (term: Term): readonly Name[] => {
  const go = (part: unknown): readonly Name[] => (!Array.isArray(part) ? [] : part[0] === "Ref" ? [part[1] as Name] : part.flatMap(go));
  return go(term);
};

// A def that gives a type is the statement itself: its own type says nothing
const getStatement = (def: Def, stubs: ReadonlySet<Name>): Term => {
  if (def.type[0] === "Typ") return def.body;
  if (!stubs.has(def.name)) return def.type;
  const [tag, , premise, rest] = def.type;
  return tag === "All" && premise?.[0] === "Ref" && premise[1] === "Empty" && rest !== undefined ? rest : fail(`${def.name} has no stub`);
};

const getNode = (side: Side, def: Def, parts: readonly Term[]): Node => ({
  id: `${side}:${def.name}`,
  side,
  def,
  says: JSON.stringify([def.isOpaque, parts.map((part) => getRenamed(part, () => ""))]),
  refs: parts.flatMap(getTermRefs).map((name) => `${side}:${name}`),
});

// what the statement rests on. Of a program it is the type alone
// its defs are in the order of the book, since a def that runs may call only those before it
const getNodes = (side: Side, book: Book, root: Name, statement: Term, programs: ReadonlySet<Name>): Nodes => {
  const top = getNode(side, book.get(root) ?? fail(`no def ${root}`), [statement]);
  const nodes = new Map([[top.id, top]]);
  // a map gives also what comes in while its items are gone through
  for (const { refs } of nodes.values())
    for (const ref of refs) {
      if (nodes.has(ref)) continue;
      const def = book.get(ref.slice(side.length + 1)) ?? fail(`no def ${ref}`);
      nodes.set(ref, getNode(side, def, programs.has(def.name) ? [def.type] : [def.type, def.body]));
    }
  return new Map([...book.keys()].flatMap((name) => [nodes.get(`${side}:${name}`)].flatMap((node) => (node === undefined ? [] : [[node.id, node] as const]))));
};

// The coarsest classes in which two defs of one class say the same, of defs of the same classes: so their unfoldings are the same,
// whatever their names are. Each program is a class of its own
const getClasses = (nodes: Nodes, programs: ReadonlySet<Name>): Classes => {
  const getNumbers = (texts: readonly (readonly [string, string])[]): Classes => {
    const numbers = new Map<string, number>();
    return new Map(
      texts.map(([id, text]) => {
        const number = numbers.get(text) ?? numbers.size;
        numbers.set(text, number);
        return [id, number];
      }),
    );
  };
  const getSize = (classes: Classes): number => new Set(classes.values()).size;
  let classes = getNumbers([...nodes.values()].map(({ id, def, says }) => [id, `${programs.has(def.name) ? def.name : ""} ${says}`]));
  for (let size = 0; size !== getSize(classes); ) {
    size = getSize(classes);
    const last = classes;
    classes = getNumbers([...nodes.values()].map(({ id, refs }) => [id, [last.get(id), ...refs.map((ref) => last.get(ref))].join()]));
  }
  return classes;
};

// one book of both statements: what is the same is there once, each other def of the old side has a name of its own, and the
// programs are opaque. Each implication is a def, and a hole when no body is given
const getBridge = (nodes: Nodes, classes: Classes, programs: ReadonlySet<Name>, statements: Readonly<Record<Side, Statement>>): { readonly defs: readonly Def[]; readonly forth: Term; readonly back: Term } => {
  const roots = new Set(SIDES.map((side) => statements[side].root));
  const all = [...nodes.values()].filter(({ id }) => !roots.has(id));
  const news = all.filter(({ side }) => side === "new");
  const byClass = new Map(news.map(({ id, def }) => [classes.get(id), def.name]));
  const getOld = (name: Name): Name => byClass.get(classes.get(`old:${name}`)) ?? `old.${name}`;
  const olds = all.filter(({ id, side }) => side === "old" && !byClass.has(classes.get(id)));
  const [before, after] = [getRenamed(statements.old.term, getOld), statements.new.term];
  return {
    defs: [
      ...news.map(({ def }) => (programs.has(def.name) ? { ...def, isOpaque: true } : def)),
      ...olds.map(({ def }) => ({ ...def, name: getOld(def.name), type: getRenamed(def.type, getOld), body: getRenamed(def.body, getOld) })),
    ],
    forth: ["All", 1, after, before],
    back: ["All", 1, before, after],
  };
};

// an opaque def, no program, that rests on a program
const getLeak = (defs: readonly Def[], programs: ReadonlySet<Name>): Name | undefined => {
  const book = new Map(defs.map((def) => [def.name, def]));
  const rests = (name: Name): boolean => {
    const seen = new Set([name]);
    for (const one of seen) {
      const def = book.get(one);
      if (programs.has(one)) return true;
      if (def !== undefined) for (const ref of getRefs(def)) seen.add(ref);
    }
    return false;
  };
  return defs.find((def) => def.isOpaque && !programs.has(def.name) && rests(def.name))?.name;
};

// whether the solver finds a term of the type in the book, which is the same for all programs: first the function that gives
// back what it gets, then any that it makes itself
const isFound = (solver: WebAssembly.Module, defs: readonly Def[], programs: readonly Name[], type: Term): boolean => {
  const name = "bridge";
  return [false, true].some((isHole) => {
    const all: readonly Def[] = [...defs, { name, type, body: ["Lam", 1, ["Var", 0]], isOpaque: false }];
    const holes = [...programs.filter((program) => defs.some((def) => def.name === program)), ...(isHole ? [name] : [])];
    const session = getSession(solver);
    const turn = (command: Uint8Array): Uint8Array => getTurn(session, command);
    const bytes = getCompact(Buffer.from(getBookBytes(all), "latin1"));
    sendBook(turn, (at, size) => bytes.subarray(at, at + size), holes);
    // a refusal of a body that the solver guessed for a hole is no refusal of the bridge, so the holes have no bodies here
    const reaches = getReaches(() => all.map((def) => [def.name, getRefs(holes.includes(def.name) ? { ...def, body: ["Efq"] } : def)] as const));
    return getAnswers(turn, { defs: all, holes }, [name], reaches, EFFORT)[0]?.verdict === "found";
  });
};

// side effects

const since = performance.now();
const [base, workArg] = getArgs("BASE", "WORK");
const work = resolve(workArg);
mkdirSync(work, { recursive: true });
const folder = mkdtempSync(join(work, "laws-"));
process.on("exit", () => rmSync(folder, { recursive: true, force: true }));
writeTrees(base, folder);
writeFileSync(join(folder, "solver.wasm"), process.env.PROGRAM === undefined ? getGit("show", `${base}:bin/solver.wasm`) : readFileSync(process.env.PROGRAM));
const solver = new WebAssembly.Module(readFileSync(join(folder, "solver.wasm")));

const rows = getRows(`${getGit("show", `${base}:${ROWS}`)}`);
const today = new Map(getRows(readFileSync(join(TODAY, ROWS), "utf8")).map((row) => [row.law, row.programs.join()]));

const read = await Promise.all(
  SIDES.map(async (side) => {
    const src = join(folder, side, "src");
    const places = new Map(rows.flatMap(({ law }) => [getPlace(src, law)].flatMap((place) => (place === undefined ? [] : [[law, place] as const]))));
    // a statement in a file of proofs reads them all, so it is apart from the specs
    const files = [...new Set([...places.values()].map(({ file }) => file))];
    const isProof = (file: string): boolean => /\/proofs?[/.]/.test(getPosixPath(file));
    const groups = [files.filter((file) => !isProof(file)), files.filter(isProof)].filter((group) => group.length > 0);
    const entries = groups.map((group, i) => ({ entry: `${i}_${ENTRY}`, group }));
    const stubs = entries.map(({ entry, group }) => writeEntry(src, entry, group));
    const books = await Promise.all(entries.map(({ entry }) => readEntry(src, entry)));
    return new Map(
      [...places].map(([law, place]) => {
        const at = groups.findIndex((group) => group.includes(place.file));
        const root = getName(src, place);
        const book = books[at] ?? fail(`no book of ${place.file}`);
        const def = book.get(root);
        return [law, def && { book, root, term: getStatement(def, stubs[at] ?? new Set()) }] as const;
      }),
    );
  }),
);
console.log(`[${((performance.now() - since) / 1000).toFixed(1)} s] the statements are read`);

const verdicts = rows.map(({ law, programs: names }) => {
  const getVerdict = (): string => {
    const [old, now] = read.map((side) => side.get(law));
    if (!old) return fail(`${base} has no ${law}`);
    if (!now || !today.has(law)) return "CHANGED: the law is gone";
    if (today.get(law) !== names.join()) return `CHANGED: the row has other programs`;
    const programs = new Set(names);
    const nodes = new Map([...getNodes("old", old.book, old.root, old.term, programs), ...getNodes("new", now.book, now.root, now.term, programs)]);
    const lost = names.find((name) => !nodes.has(`new:${name}`) || !nodes.has(`old:${name}`));
    if (lost !== undefined) return `CHANGED: the law does not speak of ${lost}`;
    const classes = getClasses(nodes, programs);
    const ids = { old: `old:${old.root}`, new: `new:${now.root}` };
    if (classes.get(ids.old) === classes.get(ids.new)) return `same (${nodes.size / 2} defs)`;
    const moved = names.find((name) => classes.get(`old:${name}`) !== classes.get(`new:${name}`));
    if (moved !== undefined) return `CHANGED: ${moved} has another type`;
    const { defs, forth, back } = getBridge(nodes, classes, programs, { old: { root: ids.old, term: old.term }, new: { root: ids.new, term: now.term } });
    const leak = getLeak(defs, programs);
    if (leak !== undefined) return `CHANGED: the opaque def ${leak} rests on a program`;
    if (!isFound(solver, defs, names, forth)) {
      const known = new Set([...nodes.values()].filter(({ side }) => side === "old").map(({ id }) => classes.get(id)));
      const own = [...nodes.values()].filter(({ id, side }) => side === "new" && !known.has(classes.get(id))).map(({ def }) => def.name);
      return `CHANGED: no proof that the new law gives the old one. New or other than before: ${own.join(" ")}`;
    }
    return isFound(solver, defs, names, back) ? "equal" : "stronger";
  };
  const from = performance.now();
  const verdict = getVerdict();
  console.log(`[${((performance.now() - from) / 1000).toFixed(1)} s] ${law}: ${verdict}`);
  return verdict;
});
if (verdicts.some((verdict) => verdict.startsWith("CHANGED"))) {
  console.log("LAWS: the owner has to look");
  process.exit(1);
}
console.log("LAWS: each law means at least what it meant");
