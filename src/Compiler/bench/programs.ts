// The programs of bench.ts and edits.ts, by their names: those of progs/; defs_N, for any N, a
// generated program of N small defs; and compile, our own compiler
// (src/Compiler/tests/compile.bend). Their books are in .cache/bench. books.ts, which writes them,
// needs bun, also when node runs the script.

// imports

import { spawnSync } from "node:child_process";
import { existsSync, mkdirSync, writeFileSync } from "node:fs";
import { cpus, loadavg } from "node:os";
import { join } from "node:path";
import { getDefs } from "./defs.ts";
import { IS_BUN } from "./measure.ts";

// constants

const HERE = import.meta.dirname;
const WORK = join(HERE, "../../../.cache/bench");

// functions

// prints why the script cannot go on, and stops it
export const stop = (why: string): never => {
  console.error(why);
  process.exit(1);
};

export const getCount = (text: string): number =>
  /^[1-9]\d*$/.test(text) ? Number(text) : stop(`${text} is not a count`);

export const getLoad = (): string => `load ${loadavg()[0]?.toFixed(2)}`;

// what the script runs on
export const getMachine = (): string =>
  `${IS_BUN ? `bun ${process.versions.bun}` : `node ${process.versions.node}`} on ` +
  `${cpus().length} x ${cpus()[0]?.model}, ${getLoad()}`;

// a file of .cache/bench
export const getWork = (file: string): string => join(WORK, file);

// the .bend file of a program, which is written here when it is generated
export const getProgram = (name: string): string => {
  mkdirSync(WORK, { recursive: true });
  if (name === "compile") return join(HERE, "../tests/compile.bend");
  const defs = /^defs_(.*)$/.exec(name)?.[1];
  if (defs === undefined) {
    const file = join(HERE, "progs", `${name}.bend`);
    return existsSync(file) ? file : stop(`no program ${name}`);
  }
  writeFileSync(getWork(`${name}.bend`), getDefs(getCount(defs)));
  return getWork(`${name}.bend`);
};

// this many bytes, of which byte i is a hash of i, by the finalizer of MurmurHash3
export const getRandom = (size: number): Uint8Array<ArrayBuffer> =>
  Uint8Array.from({ length: size }, (_, i) => {
    const a = Math.imul(i ^ (i >>> 16), 0x85ebca6b);
    const b = Math.imul(a ^ (a >>> 13), 0xc2b2ae35);
    return b ^ (b >>> 16);
  });

// writes the book of each .bend file, and with js also the JS that `bend -o` writes for it
export const writePrograms = (files: readonly string[], js: boolean): void => {
  const { status, stderr } = spawnSync("bun", [join(HERE, "books.ts"), WORK, ...new Set(files)], {
    env: { ...process.env, JS: js ? "1" : "0" },
  });
  if (status !== 0) stop(`books.ts failed:\n${stderr}`);
};
