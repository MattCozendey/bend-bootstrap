// books.ts WORK FILE...: writes the book of each .bend program FILE, the input of the compiler of
// README 2.5, to WORK/<name>.book, and with JS=1 also the JS that `bend -o` writes for it, to
// WORK/<name>.mjs. As a module, it gives writeBooks to the tests.
//
//   [JS=1] bun books.ts WORK FILE...

// imports

import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { cpus } from "node:os";
import { basename, join } from "node:path";
import { getLowering } from "../../Front/lower.ts";
import { getBend, getFileHash, getLake, getStamp, isKept, REPO, run } from "../../Shared/shared.ts";

// constants

const WRITER = "src/Book/scripts/Write.lean";
// what a program with floats imports
const FLOATS = "src/Front/Host/float.bend";
// the bytes, in a book, of what is before the name of a def of src/ in a program of .cache/bench: its letters from the
// last to the first, each after the byte 6
const FROM_BENCH = Array.from("_2e_._2f_.._2f_src_2f_", (letter) => `\x06${letter}`)
  .toReversed()
  .join("");

// functions

// writes the book of each .bend file to work/<name>.book, by way of work/<name>.bendtt
export const writeBooks = (files: readonly string[], work: string): void => {
  const jobs = files.map((file) => {
    const at = join(work, basename(file, ".bend"));
    run(getLowering(file, `${at}.bendtt`));
    return `${at}.bendtt\t${at}.book\n`;
  });
  writeFileSync(join(work, "write.jobs"), jobs.join(""));
  run({
    ...getLake(["lean", WRITER], { JOBS: join(work, "write.jobs") }),
    stdout: "ignore",
  });
};

// the book of a program with floats, from our front end: Prims finds the operations of F32 by the names and the bodies
// that they have in a module, and `bend -o` writes some of these bodies in another way
const writeFloats = (file: string, book: string): void => {
  run({ cmd: ["bun", join(REPO, "tools/compile.ts"), file, book], env: process.env });
  const bytes = readFileSync(book, "latin1").replaceAll(FROM_BENCH, "");
  writeFileSync(book, Buffer.from(bytes, "latin1"));
};

// the same, some at once, and without those that it wrote before from the same .bendtt
export const writeNewBooks = async (files: readonly string[], work: string): Promise<void> => {
  const runAll = async (
    commands: readonly {
      readonly cmd: string[];
      readonly cwd?: string;
      readonly env: NodeJS.ProcessEnv;
    }[],
  ): Promise<void> => {
    const [now, later] = [commands.slice(0, cpus().length), commands.slice(cpus().length)];
    const codes = await Promise.all(
      now.map((command) => Bun.spawn({ stdout: "ignore", stderr: "ignore", ...command }).exited),
    );
    if (codes.some((code) => code !== 0)) throw Error("a book was not written");
    if (later.length > 0) await runAll(later);
  };
  const hasFloats = (file: string): boolean => readFileSync(file, "utf8").includes(FLOATS);
  files
    .filter(hasFloats)
    .forEach((file) => writeFloats(file, join(work, `${basename(file, ".bend")}.book`)));
  const others = files.filter((file) => !hasFloats(file));
  const books = others.map((file) => join(work, basename(file, ".bend")));
  await runAll(others.map((file, k) => getLowering(file, `${books[k]}.bendtt`)));
  const writer = ["src/Shared/DataForm.lean", WRITER].map((file) => getFileHash(join(REPO, file)));
  const jobs = books.flatMap((at) => {
    const hash = [getFileHash(`${at}.bendtt`), ...writer].join(" ");
    return existsSync(`${at}.book`) && isKept(`${at}.book`, hash) ? [] : [{ at, hash }];
  });
  jobs.forEach(({ at }) => writeFileSync(`${at}.jobs`, `${at}.bendtt\t${at}.book\n`));
  await runAll(jobs.map(({ at }) => getLake(["lean", WRITER], { JOBS: `${at}.jobs` })));
  jobs.forEach(({ at, hash }) => writeFileSync(getStamp(`${at}.book`), hash));
};

// side effects

if (import.meta.main) {
  const [work = "", ...files] = process.argv.slice(2);
  writeBooks(files, work);
  if (process.env.JS === "1")
    files.forEach((file) => run(getBend(file, join(work, `${basename(file, ".bend")}.mjs`))));
}
