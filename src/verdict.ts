// verdict.ts WORK: `bend src/main.bend --verdict`, fast and in view. It lowers src/main.bend with
// `bend -o` into WORK, stops if a def is out of the kernel's scope, and runs
// src/Shared/scripts/Verdict.lean on that book in SHARDS processes, one Book.shard each: the
// kernel's Book.check, split (Book.checkAll, checkAll_shards). Each failure shows as soon as its def ends, and a status line every
// STATUS_MS says how far it is and which defs run, longest first. WORK/verdict.log has each event
// with its time, and WORK/bend2.log each line of bend -o.
//
// A run without FRESH=1 keeps WORK/main.bendtt from an earlier run when what `bend -o` reads
// (src's .bend files and bend2's) is the same, by WORK/main.bendtt.sha256. Else it lowers by
// src/Shared/progress.ts, so that its status line names the def that bend2 checks, and the
// slowest so far; with CENSUS=1 it also logs which defs bend2 unfolds most, summed over the run.
//
//   [SHARDS=n] [FRESH=1] [CENSUS=1] bun src/verdict.ts WORK
//
// SHARDS: the kernel's processes (default 8). Without FRESH=1, it skips each def that the cache
// .cache/verdict/keys says checked (AGENTS.md 3.10.2). With it, it skips none, accepts only when
// each shard 0..n-1 prints its acceptance line for the same book, and also runs `bend
// --check-only`, whose verdict holds what --verdict adds to bend2's check (the defs that rely on
// @unsafe or foreign code): it is --verdict (AGENTS.md 3.2.5).

// imports

import { createHash } from "node:crypto";
import {
  createWriteStream,
  existsSync,
  globSync,
  mkdirSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { join, resolve } from "node:path";
import { createInterface } from "node:readline";
import { Readable } from "node:stream";
import { getArgs, getBend, getBendCheck, getLake, REPO, run } from "./Shared/shared.ts";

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
// the kernel's processes, one thread each (measured: ~30 times faster per def than 20 threads
// sharing one book); at least 1
const SHARDS = Math.max(1, Math.trunc(Number(process.env.SHARDS ?? "8")) || 1);
// what `bend -o` reads: bend2, and the source that src/main.bend can import
const INPUTS = ["bend/bend2/*.{bend,ts}", "src/**/*.bend"];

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

// a hash of a file's bytes
const getFileHash = (file: string): string =>
  createHash("sha256").update(readFileSync(file)).digest("hex");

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

// a hash of the files that `bend -o` reads, with their paths
const getInputsHash = (): string =>
  INPUTS.flatMap((pattern) => globSync(pattern, { cwd: REPO }))
    .map((file) => file.replaceAll("\\", "/"))
    .sort()
    .reduce(
      (hash, file) => hash.update(`${file}\0`).update(readFileSync(join(REPO, file))),
      createHash("sha256"),
    )
    .digest("hex");

// runs `bend -o` (by src/Shared/progress.ts for a forecast): each line of its stderr goes to the
// log, the ones that progress.ts adds aside also to the screen, and a status line every STATUS_MS;
// gives whether it lowered the whole book
const lowerBook = async (book: string, log: string): Promise<boolean> => {
  const since = Date.now();
  writeFileSync(log, "");
  const cli = FRESH ? undefined : join(REPO, "src/Shared/progress.ts");
  const { cmd, ...options } = getBend(join(REPO, "src/main.bend"), book, cli);
  // CENSUS reaches progress.ts inside WSL only through WSLENV
  const env = { ...options.env, CENSUS: process.env.CENSUS ?? "", WSLENV: "CENSUS" };
  const child = Bun.spawn(cmd, { ...options, env, stderr: "pipe" });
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

// runs Verdict.lean on the book: its events go to the log (and an ok def's key to the cache) as
// they come, a failure also to the screen at once, and a status line every STATUS_MS; gives
// whether it accepted the book
const checkBook = async (book: string, log: string, keys: string): Promise<boolean> => {
  const since = Date.now();
  writeFileSync(log, "");
  const bytes = getFileHash(book);
  const timer = setInterval(
    () => console.log(getStatus(readFileSync(log, "utf8"), Date.now(), since)),
    STATUS_MS,
  );
  // built once first: shards that start together would each build the library, and collide
  run(getLake(["build"]));
  const out = openLog(log);
  const passed = openLog(keys);
  const shards = await Promise.all(
    [...Array(SHARDS).keys()].map(async (k) => {
      // every variable set here, so that none comes from the caller's environment
      const { cmd, ...options } = getLake(
        ["lean", "src/Shared/scripts/Verdict.lean", "--", "-j", "1", "--tstack=4194304"],
        { BOOK: book, FRESH: FRESH ? "1" : "", CACHE: FRESH ? "" : keys, SHARD: `${k}/${SHARDS}` },
      );
      const child = Bun.spawn(cmd, { ...options, stdout: "pipe", stderr: "pipe" });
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
        }
      }
      const code = await child.exited;
      const text = await said;
      process.stdout.write(text);
      return { k, code, signal: child.signalCode, text };
    }),
  );
  await closeLog(out);
  await closeLog(passed);
  clearInterval(timer);
  console.log(getStatus(readFileSync(log, "utf8"), Date.now(), since));
  const ran = shards.every(({ code, signal }) => code === 0 && signal === null);
  if (!FRESH || !ran) return ran;
  // checkAll_shards: each shard k of the same n accepts, all on the same book text (one hash h,
  // and the file unchanged since its translation)
  const hashes = shards.map(({ k, text }) =>
    text.match(new RegExp(`^SHARD ${k}/${SHARDS} BOOK (\\d+): ALL DEFS OF THE SHARD CHECK$`, "m"))?.[1],
  );
  return hashes.every((h) => h !== undefined && h === hashes[0]) && getFileHash(book) === bytes;
};

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
const book = join(work, "main.bendtt");
mkdirSync(work, { recursive: true });
mkdirSync(join(REPO, ".cache", "verdict"), { recursive: true });

const inputs = getInputsHash();
const stamp = `${book}.sha256`;
const kept = !FRESH && existsSync(stamp) && readFileSync(stamp, "utf8") === inputs;
if (kept) console.log(`bend -o: kept ${book}, whose inputs are the same`);
if (!kept) rmSync(stamp, { force: true });
if (!kept && !(await lowerBook(book, join(work, "bend2.log")))) process.exit(1);
if (!kept) writeFileSync(stamp, inputs);
const { cmd: checkCmd, ...checkOptions } = getBendCheck(join(REPO, "src/main.bend"));
const bend2 = FRESH
  ? Bun.spawn(checkCmd, { ...checkOptions, stdout: "inherit", stderr: "inherit" })
  : undefined;
const keys = join(REPO, ".cache", "verdict", "keys");
const kernel = await checkBook(book, join(work, "verdict.log"), keys);
const checked = bend2 === undefined || (await bend2.exited) === 0;
if (!kernel || !checked) process.exit(1);
// --verdict reads the source once; here bend -o and bend --check-only each read it
if (FRESH && getInputsHash() !== inputs) {
  console.log("the source changed during the run: no verdict");
  process.exit(1);
}
console.log(FRESH ? "VERDICT: ALL PROOFS CHECK" : "FORECAST: all defs check (some by the cache)");
