// verdict.ts WORK: `bend src/main.bend --verdict`, fast and in view. It lowers src/main.bend with
// `bend -o` into WORK, stops if a def is out of the kernel's scope, and runs
// src/Shared/scripts/Verdict.lean on that book: the kernel's Book.check, with all defs checked at
// once (Book.checkAll). Each failure shows as soon as its def ends, and a status line every
// STATUS_MS says how far it is and which defs run, longest first. WORK/verdict.log has each event
// with its time.
//
// A run without FRESH=1 keeps WORK/main.bendtt from an earlier run when what `bend -o` reads
// (src's .bend files and bend2's) is the same, by WORK/main.bendtt.sha256.
//
//   [THREADS=n] [FRESH=1] bun src/verdict.ts WORK
//
// THREADS: the threads (default: one per core). Without FRESH=1, it skips each def that the
// cache .cache/verdict/keys says checked (AGENTS.md 3.10.2). With it, it skips none and also runs
// `bend --check-only`, whose verdict holds what --verdict adds to bend2's check (the defs that
// rely on @unsafe or foreign code): it is --verdict (AGENTS.md 3.2.5).

// imports

import { createHash } from "node:crypto";
import {
  appendFileSync,
  existsSync,
  globSync,
  mkdirSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { availableParallelism } from "node:os";
import { join, resolve } from "node:path";
import { createInterface } from "node:readline";
import { Readable } from "node:stream";
import { getArgs, getBend, getBendCheck, getLake, REPO } from "./Shared/shared.ts";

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
const THREADS = process.env.THREADS ?? String(availableParallelism());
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
  const planned = events.find(({ words }) => words[0] === "plan")?.words[2] ?? "?";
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

// runs `bend -o`, saying every STATUS_MS that it still runs (it says nothing on its own); gives
// whether it lowered the whole book
const lowerBook = async (book: string): Promise<boolean> => {
  const since = Date.now();
  const { cmd, ...options } = getBend(join(REPO, "src/main.bend"), book);
  const child = Bun.spawn(cmd, { ...options, stderr: "pipe" });
  const timer = setInterval(
    () => console.log(`[${getClock(Date.now() - since)}] bend -o still runs (bend2's check)`),
    STATUS_MS,
  );
  const said = await new Response(child.stderr).text();
  const code = await child.exited;
  clearInterval(timer);
  process.stderr.write(said);
  console.log(`[${getClock(Date.now() - since)}] bend -o ended (${code})`);
  return code === 0 && !said.includes(OUT_OF_SCOPE);
};

// runs Verdict.lean on the book: its events go to the log (and an ok def's key to the cache) as
// they come, a failure also to the screen at once, and a status line every STATUS_MS; gives
// whether it accepted the book
const checkBook = async (book: string, log: string, keys: string): Promise<boolean> => {
  const since = Date.now();
  writeFileSync(log, "");
  const { cmd, ...options } = getLake(
    ["lean", "src/Shared/scripts/Verdict.lean", "--", "-j", THREADS, "--tstack=4194304"],
    { BOOK: book, ...(FRESH ? {} : { CACHE: keys }) },
  );
  const child = Bun.spawn(cmd, { ...options, stdout: "inherit", stderr: "pipe" });
  const timer = setInterval(
    () => console.log(getStatus(readFileSync(log, "utf8"), Date.now(), since)),
    STATUS_MS,
  );
  for await (const line of getLines(child.stderr)) {
    const [kind, , key, name, ...why] = line.split(" ");
    if (["plan", "start", "ok", "fail"].includes(kind ?? "")) {
      appendFileSync(log, `${Date.now()} ${line}\n`);
    } else {
      console.error(line);
    }
    if (kind === "ok") appendFileSync(keys, `${key}\n`);
    if (kind === "fail") console.log(`FAIL ${name}:\n${why.join(" ").replaceAll("\\n", "\n")}\n`);
  }
  const code = await child.exited;
  clearInterval(timer);
  console.log(getStatus(readFileSync(log, "utf8"), Date.now(), since));
  return code === 0;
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
if (!kept && !(await lowerBook(book))) process.exit(1);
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
