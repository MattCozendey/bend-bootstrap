// books.ts WORK FILE...: writes the book of each .bend program FILE, the input of the compiler of
// README 2.5, to WORK/<name>.book, and with JS=1 also the JS that `bend -o` writes for it, to
// WORK/<name>.mjs. As a module, it gives writeBooks to the tests.
//
//   [JS=1] bun books.ts WORK FILE...

// imports

import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { cpus } from "node:os";
import { basename, join } from "node:path";
import { getBend, getFileHash, getLake, getStamp, isKept, REPO, run } from "../../Shared/shared.ts";

// constants

const WRITER = "src/Book/scripts/Write.lean";
// what `bend -o` puts before the name of a def of src/ in a program of .cache/bench
const FROM_BENCH = "_2e_._2f_.._2f_src_2f_";

// functions

// writes the book of each .bend file to work/<name>.book, by way of work/<name>.bendtt
export const writeBooks = (files: readonly string[], work: string): void => {
  const jobs = files.map((file) => {
    const at = join(work, basename(file, ".bend"));
    run(getBend(file, `${at}.bendtt`));
    return `${at}.bendtt\t${at}.book\n`;
  });
  writeFileSync(join(work, "write.jobs"), jobs.join(""));
  run({
    ...getLake(["lean", WRITER], { JOBS: join(work, "write.jobs") }),
    stdout: "ignore",
  });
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
  const books = files.map((file) => join(work, basename(file, ".bend")));
  await runAll(files.map((file, k) => getBend(file, `${books[k]}.bendtt`)));
  // the names that they have in a module (src/front.ts), by which Prims finds the operations of F32
  books.forEach((at) => {
    const text = readFileSync(`${at}.bendtt`, "utf8");
    if (text.includes(FROM_BENCH)) writeFileSync(`${at}.bendtt`, text.replaceAll(FROM_BENCH, ""));
  });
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
