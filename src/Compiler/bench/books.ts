// books.ts WORK FILE...: writes the book of each .bend program FILE, the input of the compiler of
// README 2.5, to WORK/<name>.book, and with JS=1 also the JS that `bend -o` writes for it, to
// WORK/<name>.mjs. As a module, it gives writeBooks to the tests of the compiler.
//
//   [JS=1] bun books.ts WORK FILE...

// imports

import { writeFileSync } from "node:fs";
import { basename, join } from "node:path";
import { getBend, getLake, run } from "../../Shared/shared.ts";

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
    ...getLake(["lean", "src/Book/scripts/Write.lean"], { JOBS: join(work, "write.jobs") }),
    stdout: "ignore",
  });
};

// side effects

if (import.meta.main) {
  const [work = "", ...files] = process.argv.slice(2);
  writeBooks(files, work);
  if (process.env.JS === "1")
    files.forEach((file) => run(getBend(file, join(work, `${basename(file, ".bend")}.mjs`))));
}
