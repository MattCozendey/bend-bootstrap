// verdict.ts WORK: judges src/main.bend, fast and in view. It makes a book of it in WORK, stops if a def is out of the
// kernel's scope, and gives the book to its judges:
//
//   [THREADS=n] [FRESH=1] [BEND=1] bun tools/verdict.ts WORK                      our own solver (README 5.4)
//   KERNEL=1 [FIRST=1] [THREADS=n] [FRESH=1] [BEND=1] bun tools/verdict.ts WORK             the kernel (README 1.5)
//   KERNEL=1 SOLVER=1 [FIRST=1] [THREADS=n] [FRESH=1] [BEND=1] bun tools/verdict.ts WORK    both, and both have to accept it
//
// BEND=1 (src/Front/lower.ts): `bend -o` makes the book, WORK/main.bendtt, and WORK/bend2.log has each line that it says. Without it, our own parser
// does (tools/compile.ts, README 5.1), WORK/main.front.bendtt. It checks no def, since the judge checks each of them.
//
// THREADS: the threads of the judge (default: one per core). Without FRESH=1, a yes is a forecast: the run keeps the book
// of an earlier run when what it was made from is the same, by the hash in the file with .sha256 after its name. `bend -o` then
// lowers by src/Shared/progress.ts, so that its status line names the def that bend2 checks, and the slowest so far.
//
// The solver is the compiled one of an accepted book (src/Solver/scripts/judge.ts, which says what its word rests on). It is
// asked for every def, with no cache of them. A book that is accepted with FRESH=1 becomes an accepted book
// (src/Solver/scripts/accepted.ts), whose solver can judge the next one.
//
// For the kernel, src/Shared/scripts/Verdict.lean runs its Book.check, each def on the next free thread
// (Book.checkAll, and checkAll_shards for its one shard). Each failure shows as soon as its def ends, and a status line
// every STATUS_MS says how far it is and which defs run, longest first. WORK/verdict.log has each event with its time.
// FIRST=1 stops the kernel at the first failure; without it, each failure shows, which can take hours.
// Without FRESH=1, it skips each def that the cache .cache/verdict/keys says checked. With it, it skips none, and accepts
// only when the shard prints its acceptance line and the book is unchanged: with BEND=1, it is `bend src/main.bend --verdict`.
//
// --verdict also refuses a def that relies on @unsafe or foreign code. `bend -o` checks what `bend --check-only`
// checks, and puts each def that relies on @unsafe out of scope, which stops the run, as our parser refuses it; a foreign def
// goes out with a model for its body, so a source that has one is refused (FOREIGN), but for a forecast of the kernel.

// imports

import { createWriteStream, globSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { join, resolve } from "node:path";
import { createInterface } from "node:readline";
import { Readable } from "node:stream";
import {
  getArgs,
  getBend,
  getFileHash,
  getInputsHash,
  getLake,
  getStamp,
  isKept,
  REPO,
  run,
} from "../src/Shared/shared.ts";
import { getFront, getMain, isBend } from "../src/Front/lower.ts";
import { getJudge, getWatch, tryAcceptBook } from "../src/Solver/scripts/accepted.ts";
import { getOwnBook, judgeBook } from "../src/Solver/scripts/judge.ts";

// types

// a line of Verdict.lean's stream, as the log keeps it: when it came, and its words
type Event = { readonly at: number; readonly words: readonly string[] };

// constants

// bend -o's line before the defs that it leaves out of the book
const OUT_OF_SCOPE = "BendTT: out of scope";
const STATUS_MS = 30_000;
// the running defs that a status line names
const SHOWN = 5;
const FRESH = process.env.FRESH === "1";
const BEND = isBend();
const KERNEL = process.env.KERNEL === "1";
const FIRST = process.env.FIRST === "1";
const SOLVER = !KERNEL || process.env.SOLVER === "1";
const THREADS = Math.max(1, Math.trunc(Number(process.env.THREADS)) || availableParallelism());
// the body of a foreign def, comments between its words included
const FOREIGN = /\bimport(?:\s|#.*\n)*"/;

// functions

const getClock = (ms: number): string => {
  const s = Math.floor(ms / 1000);
  const hms = [Math.floor(s / 3600), Math.floor(s / 60) % 60, s % 60];
  return hms.map((n) => String(n).padStart(2, "0")).join(":");
};

const getEvents = (log: string): Event[] =>
  log
    .split("\n")
    .filter((line) => line !== "")
    .map((line) => {
      const [at = "0", ...words] = line.split(" ");
      return { at: Number(at), words };
    });

// how far the check is, from the log: done of planned, failures, and the defs that run
const getStatus = (log: string, now: number, since: number): string => {
  const events = getEvents(log);
  const planned = events
    .filter(({ words }) => words[0] === "plan")
    .reduce((sum, { words }) => sum + Number(words[2]), 0);
  const ended = new Set(
    events.filter(({ words }) => words[0] === "ok" || words[0] === "fail").map(({ words }) => words[1]),
  );
  const failed = events.filter(({ words }) => words[0] === "fail").length;
  const running = events
    .filter(({ words }) => words[0] === "start" && !ended.has(words[1]))
    .sort((a, b) => a.at - b.at);
  const shown = running
    .slice(0, SHOWN)
    .map(({ at, words }) => `${words[3]} ${getClock(now - at)}`)
    .join(", ");
  return (
    `[${getClock(now - since)}] ${ended.size}/${planned} defs done, ${failed} failed; ` +
    `${running.length} running${shown === "" ? "" : `: ${shown}`}`
  );
};

// a log written through a buffer: a write per line to a Windows file takes ~5 ms, and while it
// runs, the pipe fills, so bend2 and the kernel wait for the logger (measured: it set a floor of
// ~6 ms per def)
const openLog = (file: string) => createWriteStream(file, { flags: "a" });

const closeLog = (log: ReturnType<typeof openLog>) =>
  new Promise<void>((done) => log.end(() => done()));

// how far bend -o is, from its log: what bend2 does now and for how long, and the slowest defs
const getLowerStatus = (log: string, now: number, since: number): string => {
  const events = getEvents(log).filter(({ words }) => words[0] === "bend2");
  const defs = events.filter(({ words }) => words[1] === "def");
  const last = events.at(-1);
  const slowest = defs
    .slice(0, -1)
    .map(({ at, words }, j) => ({ name: words[4], ms: (defs[j + 1]?.at ?? at) - at }))
    .sort((a, b) => b.ms - a.ms)
    .slice(0, SHOWN)
    .map(({ name, ms }) => `${name} ${getClock(ms)}`)
    .join(", ");
  const passes = events.filter(({ words }) => words[1] === "pass");
  const out = events.filter(
    ({ at, words }) => words[1] === "tt" && at >= (passes.at(-1)?.at ?? Infinity),
  ).length;
  const doing =
    last === undefined
      ? "runs (it says nothing on its own)"
      : last.words[1] === "load"
        ? `loads file ${events.length}, ${last.words[2]?.replace(/^.*[\\/]/, "")}`
        : last.words[1] === "def"
          ? `checks ${Number(last.words[2]) + 1}/${last.words[3]} ${last.words[4]} for ` +
            getClock(now - last.at)
          : `translates to BendTT, pass ${passes.length}: ${out}/${defs.at(-1)?.words[3] ?? "?"} ` +
            `defs out, the last ${last.words[2] ?? "(none yet)"} ${getClock(now - last.at)} ago`;
  return `[${getClock(now - since)}] bend2 ${doing}${slowest === "" ? "" : `; slowest: ${slowest}`}`;
};

// the lines of a child's stream, as they come
const getLines = (stream: ReadableStream<Uint8Array>) =>
  createInterface({ input: Readable.fromWeb(stream as never), crlfDelay: Infinity });

// runs `bend -o` (by src/Shared/progress.ts for a forecast): each line of its stderr goes to the
// log, the ones that progress.ts adds aside also to the screen, and a status line every STATUS_MS;
// gives whether it lowered the whole book
const lowerBook = async (book: string, log: string): Promise<boolean> => {
  const since = Date.now();
  writeFileSync(log, "");
  const cli = FRESH ? undefined : join(REPO, "src/Shared/progress.ts");
  const { cmd, ...options } = getBend(join(REPO, "src/main.bend"), book, cli);
  const child = Bun.spawn(cmd, { ...options, stderr: "pipe" });
  const timer = setInterval(
    () => console.log(getLowerStatus(readFileSync(log, "utf8"), Date.now(), since)),
    STATUS_MS,
  );
  const out = openLog(log);
  for await (const line of getLines(child.stderr)) {
    // progress.ts stamps its own lines in bend2's process, so their times are bend2's
    const own = /^\d+ bend2 /.test(line);
    out.write(own ? `${line}\n` : `${Date.now()} ${line}\n`);
    if (!own) console.error(line);
  }
  const code = await child.exited;
  await closeLog(out);
  clearInterval(timer);
  console.log(getLowerStatus(readFileSync(log, "utf8"), Date.now(), since));
  console.log(`[${getClock(Date.now() - since)}] bend -o ended (${code})`);
  return code === 0 && !readFileSync(log, "utf8").includes(OUT_OF_SCOPE);
};

// the same with our own parser
const parseBook = async (book: string): Promise<boolean> => {
  const since = Date.now();
  const timer = setInterval(() => console.log(`[${getClock(Date.now() - since)}] our parser runs`), STATUS_MS);
  const { cmd, ...options } = getFront(join(REPO, "src/main.bend"), book);
  const code = await Bun.spawn(cmd, { ...options, stderr: "inherit" }).exited;
  clearInterval(timer);
  console.log(`[${getClock(Date.now() - since)}] our parser ended (${code})`);
  return code === 0;
};

// stops the process, which was started detached, and all that it started: lake would leave its lean running
const stopAll = (pid: number): void => {
  if (process.platform === "win32") Bun.spawnSync(["taskkill", "/pid", `${pid}`, "/t", "/f"]);
  else process.kill(-pid, "SIGKILL");
};

// runs Verdict.lean on the book: its events go to the log (and an ok def's key to the cache) as
// they come, a failure also to the screen at once, and a status line every STATUS_MS; gives
// the hash of the book, when it accepted it
const checkBook = async (book: string, log: string, keys: string): Promise<string | undefined> => {
  const since = Date.now();
  writeFileSync(log, "");
  const bytes = getFileHash(book);
  const timer = setInterval(
    () => console.log(getStatus(readFileSync(log, "utf8"), Date.now(), since)),
    STATUS_MS,
  );
  // the whole library, so that its theorems and the guard on their axioms (src/Bootstrap.lean) check
  run(getLake(["build"]));
  const out = openLog(log);
  const passed = openLog(keys);
  // every variable set here, so that none comes from the caller's environment
  const { cmd, ...options } = getLake(
    ["lean", "src/Shared/scripts/Verdict.lean", "--", "-j", `${THREADS}`, "--tstack=4194304"],
    { BOOK: book, FRESH: FRESH ? "1" : "", CACHE: FRESH ? "" : keys, SHARD: "0/1" },
  );
  const child = Bun.spawn(cmd, { ...options, stdout: "pipe", stderr: "pipe", detached: FIRST });
  const said = new Response(child.stdout).text();
  for await (const line of getLines(child.stderr)) {
    const [kind, , key, name, ...why] = line.split(" ");
    if (["plan", "start", "ok", "fail"].includes(kind ?? "")) {
      out.write(`${Date.now()} ${line}\n`);
    } else {
      console.error(line);
    }
    if (kind === "ok") passed.write(`${key}\n`);
    if (kind === "fail") {
      console.log(`FAIL ${name}:\n${why.join(" ").replaceAll("\\n", "\n")}\n`);
      if (FIRST) {
        console.log("FIRST=1: the kernel stops here, and the other defs are not checked");
        stopAll(child.pid);
        break;
      }
    }
  }
  const code = await child.exited;
  const text = await said;
  process.stdout.write(text);
  await closeLog(out);
  await closeLog(passed);
  clearInterval(timer);
  console.log(getStatus(readFileSync(log, "utf8"), Date.now(), since));
  if (code !== 0) return undefined;
  // checkAll_shards with n = 1, on the book as it was written
  const isAccepted = /^SHARD 0\/1 BOOK \d+: ALL DEFS OF THE SHARD CHECK$/m.test(text) && getFileHash(book) === bytes;
  return !FRESH || isAccepted ? bytes : undefined;
};

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
mkdirSync(work, { recursive: true });
mkdirSync(join(REPO, ".cache", "verdict"), { recursive: true });

const inputs = getInputsHash();
const { book, origin } = getMain(work);
const foreign = FRESH || SOLVER
  ? globSync("src/**/*.bend", { cwd: REPO }).filter((file) => FOREIGN.test(readFileSync(join(REPO, file), "utf8")))
  : [];
if (foreign.length > 0) {
  console.log(`foreign defs, so no verdict: ${foreign.join(", ")}`);
  process.exit(1);
}
const judge = SOLVER ? getJudge() : undefined;
const kept = !FRESH && isKept(book, origin);
if (kept) console.log(`kept ${book}, whose inputs are the same`);
if (!kept) rmSync(getStamp(book), { force: true });
if (!kept && !(await (BEND ? lowerBook(book, join(work, "bend2.log")) : parseBook(book)))) process.exit(1);
if (!kept) writeFileSync(getStamp(book), origin);
const keys = join(REPO, ".cache", "verdict", "keys");
// what is judged is what joins the accepted books, also when another run writes WORK's book in the meantime
const own = FRESH || SOLVER ? getOwnBook(book, work) : book;
const watch = getWatch();
const found = judge && (await judgeBook(own, work, judge));
const checked = KERNEL ? await checkBook(own, join(work, "verdict.log"), keys) : undefined;
const judged = KERNEL ? checked : found?.hash;
if (judged === undefined || (SOLVER && found?.hash !== judged)) {
  if (found) console.log("the solver accepts the book, and the kernel does not");
  if (checked !== undefined) console.log("the kernel accepts the book, and the solver does not");
  process.exit(1);
}
if ((FRESH || SOLVER) && (getInputsHash() !== inputs || getWatch() !== watch)) {
  console.log("the source changed during the run: no verdict");
  process.exit(1);
}
// tools/selfhost.ts goes on with this file
if ((FRESH || SOLVER) && getFileHash(book) !== judged) {
  console.log(`${book} changed during the run: no verdict`);
  process.exit(1);
}
if (found) console.log(found.lines);
if (SOLVER) console.log(FRESH ? "SOLVER: ALL DEFS ARE FOUND" : "SOLVER FORECAST: all defs are found");
if (KERNEL) console.log(FRESH ? "VERDICT: ALL PROOFS CHECK" : "FORECAST: all defs check (some by the cache)");
if (FRESH) {
  // the word of the kernel stands above that of the solver
  const why = tryAcceptBook(own, judged, BEND ? getBend : getFront, KERNEL ? undefined : judge);
  console.log(why === undefined ? "Its solver can judge the next book now (src/Solver/scripts/accepted.ts)" : `Its solver can not judge the next book: ${why}`);
}
