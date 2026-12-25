// Judges the book of a .bendtt file with the compiled solver of an accepted book (accepted.ts), beside the kernel.
// `SOLVER=1 bun src/verdict.ts WORK` runs it on src/main.bend; alone, it judges any book:
//
//   [THREADS=n] [STRICT=1] [FRESH=1] [ACCEPTED=folder] bun src/Solver/scripts/judge.ts BOOK.bendtt WORK
//
// Judge.lean does the work, and the acceptance line is its line: any other end is no acceptance. Without FRESH=1, a
// yes is only a forecast. Nothing of the judge comes from the source of today.
//
// Nothing here is the kernel's word: only src/verdict.ts without SOLVER says that. What the solver's word
// rests on besides the theorem (chain, src/Solver/Chain.lean):
// - what accepted.ts says of the accepted book;
// - the kernel's own parser makes the book of the text;
// - host.ts sent what its log says, and got the replies that it says. Without STRICT=1, the threads go on from
//   a snapshot of one session that read the book, as if each had read it: nobody has proven that this is the
//   same, and such a run lets no book join the accepted ones.

// imports

import { copyFileSync, existsSync, mkdirSync, mkdtempSync, rmSync } from "node:fs";
import { join, resolve } from "node:path";
import { getArgs, getFileHash, getLake, run } from "../../Shared/shared.ts";
import { type Accepted, getChanged, getJudge } from "./accepted.ts";

// constants

const FRESH = process.env.FRESH === "1";
// what a yes rests on besides the theorem; the comment above and that of accepted.ts say more
const TRUSTED = `SOLVER: this trusts, with no test:
  that the first src/main.wasm of the chain is what the interpreter writes for its book: nothing ran it on that book
  the folder of the accepted book: its hashes find a changed file, not a false record, so CI, or an owner who takes
    care, starts from a kernel run of their own
  the kernel's parser, Lean, the engine, and the host's log of what it sent and got`;

// functions

// the hash of the book of the .bendtt file, when the solver of the accepted book finds each of its defs, and it stays
// the same meanwhile; else undefined. Each def that it does not find shows. The run has a folder of its own in work, which goes at the
// end, but for its log
export const judgeBook = (book: string, work: string, judge: Accepted): string | undefined => {
  // the library, so that the theorems and the guard on their axioms check
  run(getLake(["build"]));
  const hash = getFileHash(book);
  const folder = mkdtempSync(join(work, "solver-"));
  // Lean's #eval keeps what it prints until its end; what the host says comes at once
  const { stdout, success } = Bun.spawnSync({
    ...getLake(["lean", "src/Solver/scripts/Judge.lean"], {
      BOOK: book,
      WASM: join(judge.folder, "serve.wasm"),
      HASH: hash,
      JUDGE: judge.book,
      FIRST: judge.first,
      WORK: folder,
      BUN: process.execPath,
      FRESH: FRESH ? "1" : "",
    }),
    stdout: "pipe",
    stderr: "inherit",
  });
  const text = `${stdout}`;
  process.stdout.write(text);
  const log = join(folder, "solver.log");
  if (existsSync(log)) copyFileSync(log, join(work, "solver.log"));
  rmSync(folder, { recursive: true });
  if (!success || !/^SOLVER/m.test(text)) {
    console.log("SOLVER: NOT ACCEPTED: the run stopped, so this is no verdict");
    return undefined;
  }
  // the judge read its files in the meantime too
  if (getFileHash(book) !== hash || getChanged(judge.folder).length > 0) {
    console.log("SOLVER: NOT ACCEPTED: the book, or the accepted one, changed during the run");
    return undefined;
  }
  const isFound = (FRESH ? /^SOLVER BOOK \w+: ALL \d+ DEFS ARE FOUND/m : /^SOLVER FORECAST: all \d+ defs are found/m).test(text);
  if (isFound && FRESH) console.log(TRUSTED);
  return isFound ? hash : undefined;
};

// side effects

if (import.meta.main) {
  const [book, workArg] = getArgs("BOOK.bendtt", "WORK");
  const work = resolve(workArg);
  mkdirSync(work, { recursive: true });
  if (judgeBook(resolve(book), work, getJudge()) === undefined) process.exit(1);
}
