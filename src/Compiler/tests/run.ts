// run.ts WORK: tests of kind c of the compiler of README 2.5, which the laws of
// src/Compiler/Wasm/spec.bend (no_wrong_result, no_other_failure, enough_memory) replace once they are
// proven. Each program of progs/ is compiled, and its module runs on each input in a real engine,
// bun's JavaScriptCore, as the host of Wasm.run_session does. It must give the result that the Lean
// interpreter gives (src/Interpreter/scripts/Run.lean, which gives what Eval gives), or no result
// when it gives none. The compiler is bin/seed.wasm, in the same engine. bun is pinned: the script
// refuses any other. WORK is a folder for what the tests write.
//
// The interpreter runs all its jobs in one process. Its answers are cached in .cache/interp/, by
// a hash of what decides them: the interpreter's code (each Lean file of src/, the kernel, the
// Lean project's config), the book, the input and the fuel. FRESH=1 runs each job again (the
// cache is for development only).
//
//   [FRESH=1] [FUEL=n] bun run.ts WORK

// imports

import {
  copyFileSync,
  existsSync,
  mkdirSync,
  readdirSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { basename, join, resolve } from "node:path";
import { getArgs, getLake, getOutcome, REPO, runModule, SEED } from "../../Shared/shared.ts";
import { writeBooks } from "../bench/books.ts";

// types

// an input of the programs: a text, or the bytes of a file
type Input = string | { readonly file: string; readonly bytes: Uint8Array };

// what the interpreter says of a program and an input: a result; no result (stuck, or a value that
// is not a list of bytes); or no answer (a crash, or no result within its fuel), with why
type Answer =
  | { readonly kind: "result"; readonly bytes: Buffer }
  | { readonly kind: "none" | "unknown"; readonly why: string };

// constants

const BUN = "1.5.0";
const HERE = import.meta.dir;
const RUN = "src/Interpreter/scripts/Run.lean";
const CACHE = join(REPO, ".cache", "interp");

// the hash of the interpreter's code: each Lean file of src/, the kernel, the Lean project's config
const CODE_HASH = [
  ...new Bun.Glob("src/**/*.lean").scanSync({ cwd: REPO }),
  "bend/bend2/bendtt.lean",
  "lakefile.lean",
  "lake-manifest.json",
  "lean-toolchain",
]
  .toSorted()
  .reduce(
    (hasher, file) => hasher.update(`${file}\0`).update(readFileSync(join(REPO, file))),
    new Bun.CryptoHasher("sha256"),
  )
  .digest("hex");

const EVERY: Input = { file: "every", bytes: Uint8Array.from({ length: 256 }, (_, b) => b) };
// the states of a fixed LCG, in doubles (whose products lose bits)
const LCG = Array.from({ length: 500 }).reduce<readonly number[]>(
  (xs) => [...xs, ((xs.at(-1) ?? 7) * 1103515245 + 12345) % 2147483648],
  [],
);
const RANDOM_500: Input = {
  file: "random500",
  bytes: Uint8Array.from(LCG, (x) => Math.floor(x / 65536) % 256),
};
const X_20000: Input = { file: "x20000", bytes: Buffer.from("x".repeat(20000)) };

const INPUTS: Record<string, readonly Input[]> = {
  echo: ["hello, world", "", EVERY],
  rev: ["hello", "", EVERY],
  inc: ["az", EVERY],
  sort: ["hello", "zyxwv", RANDOM_500],
  count: ["", "hello", RANDOM_500],
  adder: ["abc", ""],
  partial: ["abc"],
  quant: ["abc"],
  deep: ["hello", X_20000],
  big: ["x"],
  rwt: ["hello", ""],
};

// functions

// the answer that Run.lean left at output: a result there, or why there is none in output.none
const tryAnswer = (output: string): Answer | undefined => {
  if (existsSync(output)) return { kind: "result", bytes: readFileSync(output) };
  if (!existsSync(`${output}.none`)) return undefined;
  const why = readFileSync(`${output}.none`, "utf8");
  return { kind: why.startsWith("no result: ") ? "none" : "unknown", why };
};

// side effects

const [workArg] = getArgs("WORK");
if (Bun.version !== BUN) {
  console.error(`run.ts needs bun ${BUN}, not ${Bun.version}`);
  process.exit(1);
}
const work = resolve(workArg);
const at = (file: string) => join(work, file);
mkdirSync(work, { recursive: true });

const progs = readdirSync(join(HERE, "progs"))
  .filter((file) => file.endsWith(".bend"))
  .toSorted()
  .map((file) => basename(file, ".bend"));
writeBooks(
  progs.map((n) => join(HERE, "progs", `${n}.bend`)),
  work,
);
progs.forEach((n) => runModule(SEED, at(`${n}.book`), at(`${n}.wasm`)));

// each program on each of its inputs, and where the interpreter's answer goes and is cached
const fuel = process.env.FUEL ?? "";
mkdirSync(CACHE, { recursive: true });
const cases = progs.flatMap((n) =>
  (INPUTS[n] ?? []).map((given, k) => {
    const [name, bytes] =
      typeof given === "string"
        ? [`text:${given}`, Buffer.from(given)]
        : [`file:${given.file}`, given.bytes];
    const input = at(`${n}.${k}.in`);
    const output = at(`${n}.${k}.want`);
    writeFileSync(input, bytes);
    const book = readFileSync(at(`${n}.bendtt`));
    const key = new Bun.CryptoHasher("sha256")
      .update(CODE_HASH)
      .update(`${book.length}:`)
      .update(book)
      .update(`${bytes.length}:`)
      .update(bytes)
      .update(fuel)
      .digest("hex");
    const cache = join(CACHE, key);
    const isCached = !process.env.FRESH && tryAnswer(cache) !== undefined;
    [output, `${output}.none`, `${output}.bun`].forEach((file) => rmSync(file, { force: true }));
    if (isCached && existsSync(cache)) copyFileSync(cache, output);
    if (isCached && !existsSync(cache)) copyFileSync(`${cache}.none`, `${output}.none`);
    return { n, name, input, output, cache, isCached };
  }),
);

// one run of the interpreter gives the answers that are not in the cache
const todo = cases.filter(({ isCached }) => !isCached);
writeFileSync(
  at("run.jobs"),
  todo.map(({ n, input, output }) => `${at(`${n}.bendtt`)}\t${input}\t${output}\n`).join(""),
);
const lake =
  todo.length === 0
    ? undefined
    : Bun.spawnSync({
        ...getLake(["lean", RUN], { JOBS: at("run.jobs"), FUEL: fuel }),
        stdout: "pipe",
        stderr: "pipe",
      });
// lake lean prints a script's error on stdout
const crash =
  lake?.success === false ? `${lake.stdout}${lake.stderr}`.trim().split("\n").at(-1) : undefined;

const fails = cases.filter(({ n, name, input, output, cache, isCached }) => {
  const answer = tryAnswer(output) ?? {
    kind: "unknown" as const,
    why: crash ?? "the interpreter left no answer",
  };
  if (!isCached && answer.kind === "result") copyFileSync(output, cache);
  if (!isCached && answer.kind === "none") copyFileSync(`${output}.none`, `${cache}.none`);
  const says = getOutcome(at(`${n}.wasm`), input, `${output}.bun`);
  const want = answer.kind === "result" ? answer.bytes : undefined;
  const got = says === "result" ? readFileSync(`${output}.bun`) : undefined;
  const isSame = want === undefined ? got === undefined : got !== undefined && want.equals(got);
  const ok = answer.kind !== "unknown" && isSame;
  const text =
    answer.kind === "unknown"
      ? `the interpreter gives no answer: ${answer.why}`
      : !isSame
        ? `bun ${says}, the interpreter ${want ? "a" : "no"} result`
        : want
          ? `the same ${want.length} bytes`
          : `no result (bun ${says})`;
  console.log(`${ok ? "ok  " : "FAIL"} ${n} ${name}: ${text}`);
  return !ok;
}).length;
console.log(`${fails} failed`);
process.exit(fails === 0 ? 0 : 1);
