// Judges the book of a .bendtt file with the compiled solver of an accepted book (accepted.ts), beside the kernel.
// `SOLVER=1 bun src/verdict.ts WORK` runs it on src/main.bend; alone, it judges any book:
//
//   [THREADS=n] [STRICT=1] [FRESH=1] [ACCEPTED=folder] bun src/Solver/scripts/judge.ts BOOK.bendtt WORK
//
// Judge.lean says yes or no, and the acceptance line is its line: any other end is no acceptance. The sessions of the
// solver (host.ts) begin at once, beside it. Without FRESH=1, a yes is only a forecast. Nothing of the judge comes from
// the source of today.
//
// Nothing here is the kernel's word: only src/verdict.ts without SOLVER says that. What the solver's word
// rests on besides the theorem (chain, src/Solver/Chain.lean):
// - what accepted.ts says of the accepted book;
// - all that read the book read one copy, in a folder that this run makes for its user alone (getOwnBook). Who can
//   write in that folder during the run is trusted;
// - no other build writes in .lake while this run loads the Lean library (getWatch sees the sources only);
// - the kernel's own parser makes the book of the text;
// - host.ts sent what its log says, and got the replies that it says. Without STRICT=1, the threads go on from
//   a snapshot of one session that read the book, as if each had read it: nobody has proven that this is the
//   same, and such a run lets no book join the accepted ones.

// imports

import { copyFileSync, existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { getArgs, getFileHash, getLake, run } from "../../Shared/shared.ts";
import { type Accepted, getChanged, getJudge, getWatch } from "./accepted.ts";

// constants

const FRESH = process.env.FRESH === "1";
const HOST = join(import.meta.dirname, "host.ts");
// what a yes rests on besides the theorem; the comment above and that of accepted.ts say more
const TRUSTED = `SOLVER: this trusts, with no test:
  that the first src/main.wasm of the chain is what the interpreter writes for its book: nothing ran it on that book
  the folder of the accepted book: its hashes find a changed file, not a false record, so CI, or an owner who takes
    care, starts from a kernel run of their own
  the kernel's parser, Lean, the engine, and the host's log of what it sent and got`;

// functions

// a copy of the book that only this run reads and writes, in a folder of its own in work, which goes at the end of the
// script: a file that others may write can be another book when it is judged than when it is hashed
export const getOwnBook = (book: string, work: string): string => {
  const folder = mkdtempSync(join(work, "run-"));
  process.on("exit", () => {
    try {
      rmSync(folder, { recursive: true, force: true });
    } catch (error) {
      // a verdict that was printed stays one
      console.error(`${folder} stays: ${error}`);
    }
  });
  const copy = join(folder, "main.bendtt");
  copyFileSync(book, copy);
  return copy;
};

// the hash of the book (getOwnBook) and the lines that accept it, when the solver of the accepted book finds each of
// its defs; else undefined. Each def that it does not find shows. The caller prints the lines, after its own last test:
// no acceptance shows before all tests have passed. The log of the sessions stays in work
export const judgeBook = async (book: string, work: string, judge: Accepted): Promise<{ readonly hash: string; readonly lines: string } | undefined> => {
  const refuse = (why: string): undefined => {
    console.log(`SOLVER: NOT ACCEPTED: ${why}`);
  };
  const folder = dirname(book);
  const at = (file: string): string => join(folder, file);
  const [bytes, log, end] = [at("solver.bytes"), at("solver.log"), at("solver.end")];
  const host = Bun.spawn([process.execPath, HOST, join(judge.folder, "serve.wasm"), book, bytes, log], {
    // bun gives a fast memory to 8 memories, and a session has two. A session without them takes 1.5 times as long
    env: { ...process.env, BUN_JSC_maxNumWasmFastMemories: "1024" },
    stdout: "ignore",
    stderr: "inherit",
  });
  process.on("exit", () => host.kill());
  const hash = getFileHash(book);
  // the library, so that the theorems and the guard on their axioms check
  run(getLake(["build"]));
  // Lean's #eval keeps what it prints until its end; what the host says comes at once
  const lean = Bun.spawn({
    ...getLake(["lean", "src/Solver/scripts/Judge.lean"], {
      BOOK: book,
      BYTES: bytes,
      LOG: log,
      END: end,
      PARENT: `${process.pid}`,
      HASH: hash,
      JUDGE: judge.book,
      FIRST: judge.first,
      FRESH: FRESH ? "1" : "",
    }),
    stdout: "pipe",
    stderr: "inherit",
  });
  process.on("exit", () => lean.kill());
  // Judge.lean waits for this file, unless it ends before
  const ended = host.exited.then((code) => {
    writeFileSync(end, `${code}`);
    return code;
  });
  const text = await new Response(lean.stdout).text();
  const isDone = (await lean.exited) === 0 && /^SOLVER/m.test(text);
  const code = isDone ? await ended : undefined;
  if (existsSync(log)) copyFileSync(log, join(work, "solver.log"));
  if (!isDone) {
    console.error(text);
    return refuse("the run stopped, so this is no verdict");
  }
  if (!(FRESH ? /^SOLVER BOOK \w+: ALL \d+ DEFS ARE FOUND/m : /^SOLVER FORECAST: all \d+ defs are found/m).test(text)) {
    process.stdout.write(text);
    return undefined;
  }
  if (code !== 0) return refuse("its host stopped, so this is no verdict");
  if (getFileHash(book) !== hash) return refuse("the run's own copy of the book changed");
  if (getWatch() !== judge.watch) return refuse("the Lean library changed during the run");
  const changed = getChanged(judge.folder);
  if (changed.length > 0) return refuse(`the accepted book ${judge.folder} changed during the run: ${changed.join(", ")}`);
  return { hash, lines: FRESH ? `${text}${TRUSTED}` : text.trimEnd() };
};

// side effects

if (import.meta.main) {
  const [book, workArg] = getArgs("BOOK.bendtt", "WORK");
  const work = resolve(workArg);
  mkdirSync(work, { recursive: true });
  const judged = await judgeBook(getOwnBook(resolve(book), work), work, getJudge());
  if (judged === undefined) process.exit(1);
  console.log(judged.lines);
}
