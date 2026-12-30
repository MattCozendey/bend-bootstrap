// bun src/Targets/Spirv/tests/edits.ts WORK
// Kind b. Run the actual server's pieces and the independent fresh program on both drivers.
// Measure the bytes and work of a move with either a fixed or a growing set of callers.

// imports

import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, relative, resolve } from "node:path";
import { FRONT, getResult } from "../../../Front/host.ts";
import { getSources } from "../../../Front/sources.ts";
import { getLongBook } from "../../../Front/short.ts";
import { getMachine } from "../../../Compiler/bench/programs.ts";
import { compile, getMade, getModule, getPieces, getSession, getTurn, type Pieces, type Session } from "../../../Session/host.ts";
import { getArgs, getPosixPath, REPO, run, SEED } from "../../../Shared/shared.ts";
import { getBookBytes, readBook, type Def, type Term } from "../../../Solver/scripts/protocol.ts";

// types

type Bytes = Uint8Array<ArrayBuffer>;
type Leaf = { readonly name: string; readonly n: number };
type Program = { readonly leaves: readonly Leaf[]; readonly callers: number; readonly width: number };
type Revision = { readonly program: Program; readonly defs: readonly Def[]; readonly commands: readonly Bytes[] };
type Run = {
  readonly index: number;
  readonly editMs: number;
  readonly joinMs: number;
  readonly bytes: number;
  readonly made: ReturnType<typeof getMade>;
  readonly memory: number;
  readonly gap: number;
  readonly packed: boolean;
  readonly reused: number;
};
type Result = { readonly file: string; readonly fresh: string; readonly expected: Bytes };
type Ref = { readonly file: string; readonly words: number; readonly selected: readonly Selected[] };
type Fan = { readonly callers: number; readonly sites: number; readonly words: number; readonly otherBytes: number; readonly work: number };
type Selected = {
  readonly at: number;
  readonly size: number;
  readonly mix: boolean;
  readonly sites: readonly number[];
  readonly refs: readonly number[];
};
type Sequence = { readonly runs: readonly Run[]; readonly saved: readonly Result[]; readonly fan: Fan };
type SamplePair = { readonly edited: Sequence; readonly fresh: Sequence };
type Sample = { readonly edited: number; readonly fresh: number };

// constants

const [WORK_ARG] = getArgs("WORK");
const WORK = resolve(WORK_ARG);
const SRC = getPosixPath(relative(WORK, join(REPO, "src")));
const HOST_DIR = join(REPO, "src/Targets/Spirv/Model/host");
const HOST = process.env.SPVHOST ?? join(HOST_DIR, "target/release", process.platform === "win32" ? "spvhost.exe" : "spvhost");
const WIDTH = 16;
const EDITS = 200;
const INPUT = Uint8Array.from({ length: 256 }, (_, i) => i);
const DEVICES = ["Intel", "NVIDIA"];
const LIMIT = 1.02;
const REPEATS = 5;
const FRONT_END = new WebAssembly.Module(readFileSync(FRONT));
const SEED_MODULE = new WebAssembly.Module(readFileSync(SEED));
const SERVER = `import Base
import ${SRC}/Compiler/Build/impl.bend as Bd
import ${SRC}/Targets/Spirv/impl.bend as C
import ${SRC}/Targets/Spirv/Link/impl.bend as Lk
import ${SRC}/Session/Server/spirv.bend as Sv

type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

def main(i: List<&2, Word(8n)>) -> Live:
  Sv.Server.session(~Live, ~(r => k => Do{r, k}), ~End{}, U32.to_nat(4294967295),
    Sv.Server.open(Lk.Box{}, Bd.Own{}, C.Compiler.fuel()), i)
`;

// Record the sizes and symbolic references in fresh order, before relocation.
const SHAPE = `import Base
import ${SRC}/Shared/wire.bend as Wi
import ${SRC}/Book/impl.bend as Bk
import ${SRC}/Compiler/Build/impl.bend as Bd
import ${SRC}/Targets/Spirv/impl.bend as C
import ${SRC}/Targets/Spirv/tuning.bend as Tune
import ${SRC}/Targets/Spirv/Build/impl.bend as B
import ${SRC}/Targets/Spirv/Code/impl.bend as Cd
import ${SRC}/Targets/Spirv/Link/impl.bend as Lk

def Calls(ws: List<&2, Cd.Word32>, +i: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ws:
    case Nil{}:
      Wi.Put.u32(0, r)
    case Con{Cd.Word32.fn{f}, rest}:
      Wi.Put.lp(Lk.Fn.key(f), Wi.Put.u32(i, Calls(rest, U32.inc(i), r)))
    case Con{_, rest}:
      Calls(rest, U32.inc(i), r)

def Shapes(bs: List<&2, Cd.Body>) -> List<&2, Word(8n)>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{Cd.Body{f, _, n, ws}, rest}:
      Wi.Put.lp(Lk.Fn.key(f), Wi.Put.u32(n, Calls(ws, 0, Shapes(rest))))

def Read(book: Maybe<List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  match book:
    case None{}:
      Nil{}
    case Some{+ds}:
      +bs = B.Book.bodies.of(Bd.Own.funs(~Tune.layout(), Bd.Own{}), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), C.Compiler.fuel(), ds))
      +pages = Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(bs, 8n)))
      +boot = Cd.Out.body(Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), pages), Lk.Fn.boot(), 0n)
      +turn = Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)
      Shapes(Con{boot, Con{turn, bs}})

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Read(Bk.Book.read(i))
`;

// functions

const getFile = (name: string): string => join(WORK, name);

const getSource = (name: string, text: string): string => {
  const file = getFile(`${name}.bend`);
  writeFileSync(file, text);
  return file;
};

// The full-link build gets the same input files in memory, with only Size.pack
// returning True. Keep the source frame size so all paths and imports stay identical.
const getBook = (file: string, reach = false, full = false): Bytes => {
  const source = getSources(reach ? "R" : "U", file);
  const input = (() => {
    if (!full) return source;
    const body = /def Size\.pack\(s: Size, b: Lk\.Box, count: Nat\) -> Bool:\r?\n([\s\S]*?)\r?\n\r?\ndef Size\.top\(/.exec(source.toString("latin1"))?.[1];
    if (!body) throw Error("missing pack choice");
    return Buffer.from(source.toString("latin1").replace(body, "  True{}".padEnd(body.length)), "latin1");
  })();
  const outcome = getResult(FRONT_END, input);
  if ("refused" in outcome) throw Error(outcome.refused);
  if (Buffer.from(outcome.bytes.slice(0, 7)).toString() === "Error: ") throw Error(Buffer.from(outcome.bytes).toString());
  return new Uint8Array(getLongBook(outcome.bytes));
};

const getCompiled = (file: string, full = false): Bytes => {
  const book = getBook(file, true, full);
  Bun.gc(true);
  const module = getTurn(getSession(SEED_MODULE), book);
  console.log(full ? "Pack all" : "Release", file, book.length, "book bytes", module.length, "module bytes");
  return module;
};

const getBytes = (defs: readonly Def[]): Bytes => Buffer.from(getBookBytes(defs), "latin1");

const getMix = (name: string, width: number): string =>
  `def ${name}(n: Nat, x: Word(8n)) -> Word(8n):
  step(n, ${"Word.inc(8n, ".repeat(width)}x${")".repeat(width)})
`;

const getWidth = (round: number): number => WIDTH + 8 * (round + 1);

const getNode = (depth: number, i: number): string => `node${depth}at${i}`;

const getTree = (n: number, depth = 0, i = 0): string => {
  const stride = 2 ** depth;
  const isLast = stride * 2 === n;
  const getCall = (j: number) => isLast
    ? `Maybe.default(&2, Word(8n), List.head(&2, Word(8n), leaf${j}([x])), x)`
    : `${getNode(depth + 1, j)}(x, t)`;
  const children = isLast ? "" : getTree(n, depth + 1, i) + getTree(n, depth + 1, i + stride);
  return `${children}
def ${getNode(depth, i)}(+x: Word(8n), bits: Word(${8 - depth}n)) -> Word(8n):
  match bits:
    case WCon{False{}, t}:
      ${getCall(i)}
    case WCon{True{}, t}:
      ${getCall(i + stride)}
`;
};

const getTemplate = (n: number, callers: number): string =>
  `import Base

def step(n: Nat, x: Word(8n)) -> Word(8n):
  match n:
    case 0n:
      x
    case 1n+p:
      step(p, Word.inc(8n, x))

${getMix("mix", WIDTH)}
${getMix("hold", WIDTH)}
${getMix("tiny2", 2)}
${getMix("tiny3", 3)}
${Array.from({ length: EDITS / 4 }, (_, i) => getMix(`wide${i}`, getWidth(i))).join("\n")}
${Array.from({ length: n }, (_, i) => ["leaf", "variant"].map((prefix, extra) =>
    `def ${prefix}${i}(xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{${i < callers ? "mix" : "hold"}(${1 + i % 7 + extra}n, x), ${prefix}${i}(rest)}
`).join("\n")).join("\n")}
${getTree(n)}

def main(xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, rest}:
      Con{${getNode(0, 0)}(x, x), main(rest)}
`;

// Rename a single reference in a template or in its immediate parent.
const getRenamed = (def: Def, from: string, to: string): Def => {
  const getTerm = (t: Term): Term => {
    if (t[0] === "Ref" && t[1] === from) return ["Ref", to];
    if (t[0] === "Enu") return t;
    return t.map((part) => Array.isArray(part) ? getTerm(part as unknown as Term) : part) as unknown as Term;
  };
  return { ...def, name: def.name === from ? to : def.name, body: getTerm(def.body) };
};

const getRevision = (all: ReadonlyMap<string, Def>, prev: Revision, index: number): Revision => {
  const { program, defs } = prev;
  const { leaves } = program;
  const n = leaves.length;
  const round = Math.floor(index / 4);
  const slot = round % n;
  const leaf = leaves[slot]!;
  const getDef = (name: string) => all.get(name) ?? (() => { throw Error(`absent template ${name}`); })();
  const getNext = (next: Program, changed: readonly Def[], remove?: string): Revision => {
    const updates = new Map(changed.map((d) => [d.name, d]));
    const before = new Set(defs.map((d) => d.name));
    const keep = defs.filter((d) => d.name !== remove).map((d) => updates.get(d.name) ?? d);
    const added = changed.filter((d) => !before.has(d.name));
    const drop = remove === undefined ? [] : [Buffer.from(`R${remove}`)];
    return { program: next, defs: [...keep, ...added], commands: [...drop, Buffer.concat([Buffer.from("U"), getBytes(changed)])] };
  };
  if (index % 4 === 0) {
    const name = `wide${round}`;
    return getNext({ ...program, width: getWidth(round) }, [getRenamed(getDef(name), name, "mix")]);
  }
  if (index % 4 === 2) return getNext({ ...program, width: WIDTH }, [getDef("mix")]);
  if (index % 4 === 1) {
    const name = `variant${slot}`;
    return getNext({ ...program, leaves: leaves.with(slot, { ...leaf, n: 2 + slot % 7 }) }, [getRenamed(getDef(name), name, leaf.name)]);
  }
  const name = `newleaf${round}`;
  const parent = getNode(Math.log2(n) - 1, slot % (n / 2));
  const branch = defs.find((d) => d.name === parent)!;
  const added = getRenamed(getDef(`leaf${slot}`), `leaf${slot}`, name);
  return getNext({ ...program, leaves: leaves.with(slot, { name, n: 1 + slot % 7 }) },
    [added, getRenamed(branch, leaf.name, name)], leaf.name);
};

const getExpected = ({ leaves, callers, width }: Program): Bytes =>
  INPUT.map((x) => x + leaves[x % leaves.length]!.n + (x % leaves.length < callers ? width : WIDTH));

const getCode = (bytes: Bytes): Buffer => {
  const buf = Buffer.from(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  return buf.subarray(8 + 4 * buf.readUInt32LE(4));
};

const getBlocks = (pieces: Pieces): readonly Bytes[] => {
  const row = pieces.get("F")!;
  return [...row.blocks].toSorted(([i], [j]) => i - j).flatMap(([, b]) => b.pieces).slice(0, row.count);
};

const getQuantile = (values: readonly number[], ratio = 0.5): number =>
  values.toSorted((a, b) => a - b)[Math.ceil(ratio * values.length) - 1]!;

const getStats = (values: readonly number[]) => ({
  median: getQuantile(values),
  mean: values.reduce((sum, x) => sum + x, 0) / values.length,
  p95: getQuantile(values, 0.95),
  worst: Math.max(...values),
});

const getDelta = (edited: number, fresh: number) => ({
  edited, fresh, delta: edited - fresh, percent: 100 * (edited / fresh - 1),
});

const getShape = (raw: Buffer, at = 0, end = raw.length, pc = 5): readonly [readonly Selected[], number, number] => {
  if (at >= end) return [[], at, pc];
  // A record has at least four words. Split at a byte in the middle and
  // read whole records up to it to bound the stack when the tree grows.
  if (end - at > 16) {
    const [first, next, word] = getShape(raw, at, Math.floor((at + end) / 2), pc);
    const [second, last, limit] = getShape(raw, next, end, word);
    return [[...first, ...second], last, limit];
  }
  const getField = (from: number) => {
    const end = from + 4 + raw.readUInt32LE(from);
    return { name: raw.toString("latin1", from + 8, end), entry: raw.readUInt32LE(from + 4) === 0,
      value: raw.readUInt32LE(end), next: end + 4 };
  };
  const getSites = (i: number, sites: readonly number[], refs: readonly number[]):
    { readonly sites: readonly number[]; readonly refs: readonly number[]; readonly next: number } => {
    if (raw.readUInt32LE(i) === 0) return { sites, refs, next: i + 4 };
    const { name, entry, value, next } = getField(i);
    return getSites(next, entry && name === "mix" ? [...sites, value] : sites, [...refs, value]);
  };
  const { name, entry, value: size, next } = getField(at);
  const calls = getSites(next, [], []);
  const mix = entry && name === "mix";
  return [[{ at: pc, size, mix, sites: name === "mix" ? [] : calls.sites, refs: calls.refs }], calls.next, pc + size];
};

// Compare the literal runs of a selected body. Its reference positions come
// from the selector, so a literal with the same value as a PC stays literal.
const isBody = ({ at, size, refs }: Selected, source: Buffer, code: Buffer, start: number): boolean =>
  start >= 5 && 4 * (start + size) <= code.length && [0, ...refs.map((i) => i + 1)].every((lo, index) => {
    const hi = refs[index] ?? size;
    return source.subarray((at + lo) * 4, (at + hi) * 4).equals(code.subarray((start + lo) * 4, (start + hi) * 4));
  });

const getInitial = (): Pieces => {
  const rows = getPieces();
  return new Map(["M", "H", "F"].map((kind) => [kind, rows.get(kind)!]));
};

const getEdit = (session: Session, before: Pieces, commands: readonly Bytes[], label: string) => {
  const start = performance.now();
  commands.forEach((q) => {
    if (getTurn(session, q)[0] !== 65) throw Error(`${label} rejected`);
  });
  const { pieces, size: bytes } = compile(session, before);
  const editMs = performance.now() - start;
  const join = performance.now();
  const module = getModule(pieces);
  const joinMs = performance.now() - join;
  return { pieces, bytes, editMs, module, joinMs, made: getMade(session) };
};

const getSequence = (
  server: WebAssembly.Module, label: string, revisions: readonly Revision[], refs: readonly Ref[],
  forced: boolean, round: number,
): Sequence => {
  const session = getSession(server);
  const initial = getInitial();
  type State = {
    readonly pieces: Pieces;
    readonly runs: readonly Run[];
    readonly saved: readonly Result[];
    readonly mixPc: number;
    readonly fan?: Fan;
  };
  const state = revisions.reduce<State>(({ pieces: before, runs, saved, mixPc, fan }, { commands, program }, index) => {
    const { pieces, bytes, editMs, module, joinMs, made } = getEdit(session, before, commands, `${label} edit ${index}`);
    const memory = session.memory.buffer.byteLength + session.flat.buffer.byteLength;
    const old = getBlocks(before);
    const now = getBlocks(pieces);
    const sent = now.filter((b, i) => b !== old[i]);
    const packed = index > 0 && sent.length === now.length;
    const reused = packed ? 0 : now.filter((b, i) =>
      b !== old[i] && old[i]?.length && !old[i]!.some(Boolean) && b.some(Boolean)).length;
    const ref = refs[index]!;
    const code = getCode(module);
    const gap = code.length / 4 - 5 - ref.words;
    if (gap < 0 || 2 * gap > ref.words) throw Error(`${label} edit ${index}: ${gap} free vs ${ref.words} live words`);
    const mix = ref.selected.find((b) => b.mix);
    const ordered = packed || forced || index === 0;
    if (ordered) {
      // The only reservation in a fresh pack follows boot.
      const source = getCode(readFileSync(ref.file));
      const turn = 5 + ref.selected[0]!.size;
      const same = ref.selected.every((b) => {
        const start = b.at === 5 ? 5 : b.at + gap;
        return isBody(b, source, code, start) && b.refs.every((i) => {
          const pc = source.readUInt32LE((b.at + i) * 4);
          return code.readUInt32LE((start + i) * 4) === (pc >= turn ? pc + gap : pc);
        });
      });
      const last = ref.selected.at(-1)!;
      if (!same || (last.at + last.size) * 4 !== source.length || code.subarray(turn * 4, (turn + gap) * 4).some(Boolean)) {
        throw Error(`${label} packed edit ${index} differs from fresh order`);
      }
    }
    const run = { index, editMs, joinMs, bytes, made, memory, gap, packed, reused };
    const save = [0, 1, EDITS - 1, EDITS].includes(index);
    const stem = `${label}-${forced ? "packed" : "edited"}-${index}`;
    const first = getFile(`${stem}.spirv`);
    const file = save && round > 0 && !readFileSync(first).equals(module) ? getFile(`${stem}-run${round}.spirv`) : first;
    if (save && (round === 0 || file !== first)) writeFileSync(file, module);
    const next = {
      pieces, runs: [...runs, run], fan, mixPc: ordered && mix ? mix.at + gap : mixPc,
      saved: save ? [...saved, { file, fresh: ref.file, expected: getExpected(program) }] : saved,
    };
    if (ordered || fan || !mix || index % 4 !== 1) return next;
    const prior = getCode(getModule(before));
    const oldRef = refs[index - 1]!;
    const was = oldRef.selected.find((b) => b.mix);
    if (!was) return next;
    const oldSource = getCode(readFileSync(oldRef.file));
    const source = getCode(readFileSync(ref.file));
    const callers = oldRef.selected.filter((b) => b.sites.length);
    const sites = callers.reduce((n, b) => n + b.sites.length, 0);
    // A prior growth may have fit in place. Locate the referring words
    // independently of piece boundaries and of the order of previous edits.
    const words = Array.from({ length: prior.length / 4 }, (_, i) => i).filter((i) => {
      if (prior.readUInt32LE(i * 4) !== mixPc || (i >= mixPc && i < mixPc + was.size)) return false;
      const pc = code.readUInt32LE(i * 4);
      return pc !== mixPc && isBody(mix, source, code, pc) &&
        callers.some((b) => b.sites.some((j) => isBody(b, oldSource, prior, i - j)));
    }).length;
    if (words === 0) return next;
    const countPiece = Number(now.length !== old.length);
    const fixedPieces = ["M", "H"].filter((k) => pieces.get(k)!.blocks !== before.get(k)!.blocks);
    const headers = 9 * (sent.length + countPiece + fixedPieces.length);
    const otherBytes = bytes - words * 4;
    const measured = { sites, callers: callers.length, words, otherBytes, work: made.length };
    console.log(label, { round, index, ...measured, bytes, headers, pieces: sent.length, fixedPieces, made });
    if (callers.length < program.callers) throw Error(`${label}: only ${callers.length} distinct callers selected`);
    return { ...next, fan: measured };
  }, { pieces: initial, runs: [], saved: [], mixPc: 0 });
  if (!forced && !state.fan) throw Error(`${label} had no local move`);
  writeFileSync(getFile(`${label}-${round}-${forced ? "packed" : "edited"}.json`), JSON.stringify(state.runs));
  return { runs: state.runs, saved: state.saved, fan: state.fan ?? { callers: 0, words: 0, sites: 0, otherBytes: 0, work: 0 } };
};

const getHostPath = (file: string): string =>
  process.platform !== "win32" && HOST.toLowerCase().endsWith(".exe")
    ? Bun.spawnSync(["wslpath", "-w", file]).stdout.toString().trim()
    : file;

const getTime = (device: string, module: string, result: Bytes, copies: number): number => {
  const input = getFile(`input-${copies}`);
  if (!existsSync(input)) writeFileSync(input, Buffer.concat(Array.from({ length: copies }, () => INPUT)));
  const expected = Buffer.concat(Array.from({ length: copies }, () => result));
  const proc = Bun.spawnSync([HOST, "--stats", "--device", device, getHostPath(module), getHostPath(input)], {
    stdout: "pipe", stderr: "pipe",
  });
  const stats = proc.stderr.toString();
  const line = stats.trimEnd().split("\n").at(-1)?.trimStart();
  const json = line?.startsWith("{") ? JSON.parse(line) : undefined;
  const ms = json?.ms ?? json?.runMs ?? Number(/run ([\d.]+) ms/.exec(stats)?.[1]);
  if (!proc.success || !proc.stdout.equals(expected) || !Number.isFinite(ms)) throw Error(`${device} ${module} ${stats} wrong or missing result`);
  return ms;
};

const getPair = (device: string, { file, fresh, expected }: Result, copies: number, reverse: boolean): Sample =>
  reverse
    ? { fresh: getTime(device, fresh, expected, copies), edited: getTime(device, file, expected, copies) }
    : { edited: getTime(device, file, expected, copies), fresh: getTime(device, fresh, expected, copies) };

const getCopies = (device: string, r: Result, n: number): number => {
  const probe = getPair(device, r, n, false);
  return Math.min(probe.edited, probe.fresh) >= 100 ? n : getCopies(device, r, 2 * n);
};

const getTiming = (device: string, result: Result, copies: number, samples: readonly Sample[] = []): boolean => {
  const all = [...samples, ...Array.from({ length: 11 }, (_, i) => getPair(device, result, copies, (samples.length + i) % 2 === 1))];
  const { edited, fresh, percent } = getDelta(getQuantile(all.map((p) => p.edited)), getQuantile(all.map((p) => p.fresh)));
  console.log(device, result.file, { samples: all.length, copies, ...getDelta(edited, fresh) });
  return samples.length === 0 && Math.abs(percent - 2) <= 1 ? getTiming(device, result, copies, all) : edited <= LIMIT * fresh;
};

// side effects

mkdirSync(WORK, { recursive: true });
console.log(getMachine(), "The current shared host copies changed row block maps during patch application.");
if (!existsSync(HOST)) run({ cmd: ["cargo", "build", "--manifest-path", join(HOST_DIR, "Cargo.toml"), "--release", "--locked"] });
const file = getSource("spirv-server", SERVER);
const release = getCompiled(file);
const packed = new WebAssembly.Module(getCompiled(file, true));
if (!Buffer.from(release).equals(getCompiled(file))) throw Error("the forced build changed the release server");
console.log("Release server bytes agree before and after the full packing build", release.length);
const edited = new WebAssembly.Module(release);
const fresh = new WebAssembly.Module(getCompiled(join(import.meta.dir, "compile.bend")));
const shapes = new WebAssembly.Module(getCompiled(getSource("selected", SHAPE)));

const cases = [[32, 32], [256, 256], [256, 32]] as const;
const results = cases.map(([count, callers]) => {
  const label = `fan${count}-${callers}`;
  const defs = readBook(getBook(getSource(label, getTemplate(count, callers))));
  const templates = new Map(defs.map((d) => [d.name, d]));
  const used = defs.filter((d) => !/^(variant|wide|tiny)\d+$/.test(d.name));
  const initial: Revision = {
    program: { leaves: Array.from({ length: count }, (_, i) => ({ name: `leaf${i}`, n: 1 + i % 7 })), callers, width: WIDTH },
    defs: used, commands: [Buffer.concat([Buffer.from("L"), getBytes(used)])],
  };
  if (count === 256 && callers === count) {
    const [before, after] = [2, 3].map((width) => {
      const name = `tiny${width}`;
      const def = getRenamed(templates.get(name)!, name, "mix");
      const book = getBytes(used.map((d) => d.name === "mix" ? def : d));
      const [selected] = getShape(Buffer.from(getTurn(getSession(shapes), book)));
      return { def, book, words: selected.find((b) => b.mix)?.size };
    });
    const open = Buffer.concat([Buffer.from("L"), before!.book]);
    const edit = Buffer.concat([Buffer.from("U"), getBytes([after!.def])]);
    const getSmall = (server: WebAssembly.Module) => {
      const session = getSession(server);
      const first = getEdit(session, getInitial(), [open], "small load");
      const { module, editMs, joinMs, bytes, made } = getEdit(session, first.pieces, [edit], "small edit");
      return { module, editMs, joinMs, bytes, made };
    };
    const samples = Array.from({ length: REPEATS }, (_, i) =>
      i % 2 === 0 ? { a: getSmall(edited), b: getSmall(packed) } : { b: getSmall(packed), a: getSmall(edited) });
    const file = getFile("small.spirv");
    const reference = getFile("small-fresh.spirv");
    writeFileSync(reference, getTurn(getSession(fresh), after!.book));
    const expected = getExpected({ ...initial.program, width: 3 });
    samples.forEach(({ a, b }) => [a, b].forEach(({ module }) => {
      writeFileSync(file, module);
      DEVICES.forEach((device) => getPair(device, { file, fresh: reference, expected }, 1, false));
    }));
    console.log("Small function edit", {
      count, callers, before: before!.words, after: after!.words, bytes: samples[0]!.a.bytes, made: samples[0]!.a.made,
      joinMs: getQuantile(samples.map(({ a }) => a.joinMs)),
      ...getDelta(getQuantile(samples.map(({ a }) => a.editMs)), getQuantile(samples.map(({ b }) => b.editMs))),
    });
  }
  const revisions = Array.from({ length: EDITS }).reduce<readonly Revision[]>(
    (rs, _, index) => [...rs, getRevision(templates, rs.at(-1)!, index)], [initial]);
  const refs = revisions.map((rev, index) => {
    const book = getBytes(rev.defs);
    const module = getTurn(getSession(fresh), book);
    const [selected] = getShape(Buffer.from(getTurn(getSession(shapes), book)));
    const file = getFile(`${label}-fresh-${index}.spirv`);
    writeFileSync(file, module);
    return { file, words: getCode(module).length / 4 - 5, selected };
  });
  const rounds = Array.from({ length: REPEATS }, (_, round): SamplePair => {
    const getRound = (full: boolean) => {
      Bun.gc(true);
      return getSequence(full ? packed : edited, label, revisions, refs, full, round);
    };
    return round % 2 === 0 ? { edited: getRound(false), fresh: getRound(true) } : { fresh: getRound(true), edited: getRound(false) };
  });
  const first = rounds[0]!;
  const report = first.edited.runs.map(({ index, packed, gap, reused, made, bytes }) => ({
    index, packed, gap, reused, made, bytes,
    memory: Math.max(...rounds.map((r) => r.edited.runs[index]!.memory)),
    joinMs: getQuantile(rounds.map((r) => r.edited.runs[index]!.joinMs)),
    ...getDelta(getQuantile(rounds.map((r) => r.edited.runs[index]!.editMs)), getQuantile(rounds.map((r) => r.fresh.runs[index]!.editMs))),
  }));
  writeFileSync(getFile(`${label}-medians.json`), JSON.stringify(report));
  const edits = report.slice(1);
  const slow = edits.toSorted((a, b) => b.edited - a.edited);
  const packs = slow.filter((r) => r.packed);
  const failures = edits.filter((r) => r.edited > LIMIT * r.fresh);
  const reused = edits.reduce((sum, r) => sum + r.reused, 0);
  const last = first.edited.saved.at(-1)!;
  const size = getDelta(readFileSync(last.file).length, readFileSync(last.fresh).length);
  console.log(label, {
    initial: report[0], editMs: getStats(edits.map((r) => r.edited)), joinMs: getStats(edits.map((r) => r.joinMs)),
    wireBytes: getStats(edits.map((r) => r.bytes)), made: getStats(edits.map((r) => r.made.length)),
    peakBytes: Math.max(...report.map((r) => r.memory)), packs: packs.length, reused,
    moduleBytes: size, liveWords: refs.at(-1)!.words, finalGap: edits.at(-1)!.gap,
    codeWords: getDelta(refs.at(-1)!.words + edits.at(-1)!.gap, refs.at(-1)!.words),
    slowest: slow[0], slowestPack: packs[0], failures,
  });
  const gpu = DEVICES.map((device) => {
    const timings = (["edited", "fresh"] as const).map((kind) => {
      const saved = new Map(rounds.flatMap((r) => r[kind].saved.map((s) => [s.file, s] as const)));
      saved.forEach((r) => getPair(device, r, 1, false));
      const result = first[kind].saved.at(-1)!;
      const copies = getCopies(device, result, 1);
      getPair(device, result, copies, false);
      return getTiming(device, result, copies);
    });
    return timings.every(Boolean);
  });
  return { ...first.edited.fan, ok: failures.length === 0 && packs.length > 0 && reused > 0 && gpu.every(Boolean) };
});

const [small, large, fixed] = results;
console.log("Fixed caller count", small, fixed, "All callers", large);
if (results.some((r) => !r.ok) || small!.sites !== fixed!.sites || small!.callers !== fixed!.callers ||
    fixed!.otherBytes > small!.otherBytes || fixed!.work > small!.work) {
  throw Error("edited SPIR-V gate failed");
}
