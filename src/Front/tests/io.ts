// io.ts WORK: a program whose main is an IO, on the path that a user takes: tools/compile.ts makes its module, and
// tools/run.ts runs that. Each program of io/ must write what CASES says, and exit with that code. FRONT=file takes
// another build of bin/front.wasm.
//
//   bun src/Front/tests/io.ts WORK

// imports

import { mkdirSync } from "node:fs";
import { join, resolve } from "node:path";
import { getArgs, REPO } from "../../Shared/shared.ts";

// types

type Said = { readonly stdout: string; readonly stderr: string; readonly code: number };

// constants

// what each program must say; what is not here is "" or 0
const CASES: Readonly<Record<string, Partial<Said>>> = {
  print: { stdout: "first\n\nolá, λ → 世界 🌍\nline 1\nline 2\nline 3\nlast\n" },
  exit: { stdout: "before\n", code: 7 },
  die: { stdout: "before\n", stderr: "it died: não é possível\n", code: 3 },
  // the bits of 0.1 + 0.2 in binary32, the root of 144, and 0.5 < 0.75
  floats: { stdout: "1050253722\n12\nTrue\n" },
  atomic: { stdout: "35\n42\n" },
};

// functions

const getSaid = async (script: string, ...args: readonly string[]): Promise<Said> => {
  const child = Bun.spawn([process.execPath, join(REPO, "tools", script), ...args], { stderr: "pipe" });
  const [stdout, stderr, code] = await Promise.all([child.stdout.text(), child.stderr.text(), child.exited]);
  return { stdout, stderr, code };
};

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
mkdirSync(work, { recursive: true });
const results = await Promise.all(
  Object.entries(CASES).map(async ([name, some]) => {
    const module = join(work, `${name}.wasm`);
    const compiled = await getSaid("compile.ts", join(import.meta.dir, "io", `${name}.bend`), module);
    const said = compiled.code === 0 ? await getSaid("run.ts", module) : compiled;
    const want = { stdout: "", stderr: "", code: 0, ...some };
    const isRight = Bun.deepEquals(said, want);
    console.log(isRight ? `ok   ${name}` : `FAIL ${name}: ${JSON.stringify(said)}, not ${JSON.stringify(want)}`);
    return isRight;
  }),
);
process.exit(results.every((isRight) => isRight) ? 0 : 1);
