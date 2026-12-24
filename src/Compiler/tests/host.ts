// The native host of X86.run: runs a compiled Linux x86-64 ELF64 binary on the bytes of a file,
// and writes the bytes of its result to a file.
//
//   bun host.ts <module.elf> <input> <output>
//
// Prints result, out_of_memory or no_result, and exits with 0 on a result.

// imports

import { chmodSync, readFileSync, writeFileSync } from "node:fs";
import { getArgs } from "../../Shared/shared.ts";

// constants

// what each exit status of a native binary says
const SAYS: Readonly<Record<number, string>> = {
  0: "result",
  1: "out_of_memory",
  2: "no_result",
};

// side effects

const [elf, input, output] = getArgs("<module.elf>", "<input>", "<output>");
chmodSync(elf, 0o755);
const data = readFileSync(input);
const { exitCode, stdout } = Bun.spawnSync([elf], {
  stdin: data,
  stdout: "pipe",
  stderr: "inherit",
});
if (exitCode === 0) writeFileSync(output, stdout);
console.log(SAYS[exitCode] ?? `status ${exitCode}`);
process.exit(exitCode === 0 ? 0 : 1);
