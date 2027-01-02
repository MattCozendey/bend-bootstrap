// What the scripts of the tests have in common.

// imports

import { createHash } from "node:crypto";
import { existsSync, globSync, readFileSync } from "node:fs";
import { homedir } from "node:os";
import { delimiter, join, resolve, sep } from "node:path";

// types

// a command and how it runs, as Bun.spawnSync takes them
type Command = Bun.SpawnOptions.SpawnSyncOptions<
  "ignore",
  Bun.SpawnOptions.Readable,
  Bun.SpawnOptions.Readable
> & { readonly cmd: string[] };

// constants

export const REPO = resolve(import.meta.dirname, "../..");
// the last trusted binary of our compiler (README 2.5), and the script that runs a compiled module
// on the bytes of a file, in the engine that runs the script
export const SEED = join(REPO, "bin/seed.wasm");
export const HOST = join(REPO, "src/Compiler/tests/host.ts");

// what `bend -o` reads for src/main.bend: bend2, and the source that src/main.bend can import
const INPUTS = ["bend/bend2/*.{bend,ts}", "src/**/*.bend"];

// the env of lake: elan's folder first on PATH (whose key is Path on Windows)
const PATH_KEY = Object.keys(process.env).find((key) => key.toUpperCase() === "PATH") ?? "PATH";
const LAKE_ENV = {
  ...process.env,
  [PATH_KEY]: [join(homedir(), ".elan", "bin"), process.env[PATH_KEY]].join(delimiter),
};

// Bend's checker on the book of src/main.bend recurses deeper than bun's default stack allows, so
// Bend runs in a bun whose JavaScriptCore may use STACK_BYTES of stack. In a POSIX shell, the stack
// limit must allow as much too.
const STACK_BYTES = 2_000_000_000;
const STACK_LIMIT = `ulimit -s ${STACK_BYTES / 1024}`;
const BEND_VARS = {
  BUN_JSC_maxPerThreadStackUsage: String(STACK_BYTES),
  // The RAM that it takes the machine to have. Its collector lets a heap above 0.9 of this grow by 1.24 before the next
  // collection, and a smaller one by 2, which src/main.bend's has no room for
  BUN_JSC_forceRAMSize: "1000000000",
  // A collection that reads only the new values is enough while they have more than this part of the heap. Growth by 1.24 gives
  // them 0.19, so with the default, 0.33, each collection reads the whole book again
  BUN_JSC_minEdenToOldGenerationRatio: "0.15",
};
const BEND_ENV = { ...process.env, ...BEND_VARS };
const BIG_STACK =
  process.platform === "win32" ? [] : ["sh", "-c", `${STACK_LIMIT} && exec "$0" "$@"`];

// the bun that runs Bend: on Windows, WSL's (AGENTS.md 2.4.1), whose shell first turns each
// Windows path (C:\…) into its WSL path, and sets the stack and BEND_VARS, which the Windows env cannot give it
const BEND_BUN =
  process.platform === "win32"
    ? [
        "wsl.exe",
        "-e",
        "bash",
        "-lc",
        `${STACK_LIMIT} && export ${Object.entries(BEND_VARS).map(([name, value]) => `${name}=${value}`).join(" ")} && ` +
          'for a; do case $a in [A-Za-z]:[\\\\/]*) a=$(wslpath -a "$a");; esac; set -- "$@" "$a"; shift; done; exec bun "$@"',
        "bun",
      ]
    : [...BIG_STACK, process.execPath];

// functions

// the path with / between its parts, also on Windows (C:/a/b.bend): so our parser takes paths and gives them back
export const getPosixPath = (path: string): string => path.split(sep).join("/");

// a hash of a file's bytes
export const getFileHash = (file: string): string =>
  createHash("sha256").update(readFileSync(file)).digest("hex");

// a hash of the files that `bend -o` reads for src/main.bend, with their paths
export const getInputsHash = (): string =>
  INPUTS.flatMap((pattern) => globSync(pattern, { cwd: REPO }))
    .map(getPosixPath)
    .sort()
    .reduce(
      (hash, file) => hash.update(`${file}\0`).update(readFileSync(join(REPO, file))),
      createHash("sha256"),
    )
    .digest("hex");

// the file that keeps, for a book of src/main.bend, the hash of what it was lowered from
export const getStamp = (book: string): string => `${book}.sha256`;

// whether this book, of an earlier run, was lowered from the inputs with this hash
export const isKept = (book: string, inputs: string): boolean =>
  existsSync(getStamp(book)) && readFileSync(getStamp(book), "utf8") === inputs;

// `bend file -o out`, with the Bend of the bend submodule, run by its CLI or by another script
// that runs it (src/Shared/progress.ts)
export const getBend = (file: string, out: string, cli = join(REPO, "bend/bend2/main.ts")) => ({
  cmd: [...BEND_BUN, cli, file, "-o", out],
  env: BEND_ENV,
  stdout: "ignore" as const,
});

// `lake <args>` at the root of the Lean project (the repo), with these variables
export const getLake = (args: readonly string[], vars: Record<string, string> = {}) => ({
  cmd: ["lake", ...args],
  cwd: REPO,
  env: { ...LAKE_ENV, ...vars },
});

// the arguments of the script, one for each name; with another number of them, the script stops
// and prints its usage
export const getArgs = <const T extends readonly string[]>(
  ...names: T
): { readonly [K in keyof T]: string } => {
  const args = process.argv.slice(2);
  if (args.length !== names.length) {
    console.error(`usage: bun ${process.argv[1]} ${names.join(" ")}`);
    process.exit(1);
  }
  return args as { readonly [K in keyof T]: string };
};

// runs a command that must succeed, its output to ours unless it says otherwise; on a failure, the
// script stops with the command's exit code
export const run = ({ cmd, ...options }: Command): void => {
  const { success, exitCode } = Bun.spawnSync(cmd, {
    stdout: "inherit",
    stderr: "inherit",
    ...options,
  });
  if (!success) process.exit(exitCode || 1);
};

// what HOST says of a module on the bytes of the file input: result, when it wrote the bytes of one
// to output, or another outcome, or its error
export const getOutcome = (module: string, input: string, output: string): string => {
  const { stdout, stderr } = Bun.spawnSync([process.execPath, HOST, module, input, output]);
  return `${stdout}`.trim() || `${stderr}`.trim();
};

// the same for a module that must give a result: on another outcome, the script stops and says it
export const runModule = (module: string, input: string, output: string): void => {
  const outcome = getOutcome(module, input, output);
  if (outcome !== "result") {
    console.error(`${module} on ${input}: ${outcome}`);
    process.exit(1);
  }
};
