// Who makes the book of a source: our own parser (tools/compile.ts, README 5.1), or with BEND=1 in the env, `bend -o`. It is so
// in each script that needs a book. What compares the two or measures bend2 has no choice: src/Front/tests/run.ts, src/Shared/census.ts, and the JS of
// src/Compiler/bench/books.ts.

// imports

import { join } from "node:path";
import { getBend, getFileHash, getInputsHash, REPO } from "../Shared/shared.ts";
import { FRONT } from "./host.ts";

// functions

// whether `bend -o` makes the books
export const isBend = (): boolean => process.env.BEND === "1";

// our parser writes the book of the file to out, as `bend file -o out` does. unchecked: with no answer of our solver, for a judge
// that checks each def. Then the book has the text of `bend -o`'s
export const getFront = (file: string, out: string, unchecked = true) => ({
  cmd: [process.execPath, join(REPO, "tools/compile.ts"), file, out],
  env: { ...process.env, UNCHECKED: unchecked ? "1" : "" },
  stdout: "ignore" as const,
});

// our parser writes the book of only the defs that the main of the file needs. It is for a program that imports laws and not their
// proofs, so it has no way by `bend -o`
export const getReached = (file: string, out: string) => {
  const front = getFront(file, out);
  return { ...front, env: { ...front.env, REACH: "1" } };
};

// the command that makes the book of the file, with its defs checked by who makes it
export const getLowering = (file: string, out: string) => (isBend() ? getBend(file, out) : getFront(file, out, false));

// the command that makes the book of a part of src/main.bend, whose verdict (tools/verdict.ts) is about the same defs
export const getPart = (file: string, out: string) => (isBend() ? getBend(file, out) : getFront(file, out));

// where the book of src/main.bend is in a folder of work, and the hash of what it is made from
export const getMain = (work: string): { readonly book: string; readonly origin: string } =>
  isBend()
    ? { book: join(work, "main.bendtt"), origin: getInputsHash() }
    : { book: join(work, "main.front.bendtt"), origin: `${getInputsHash()} ${getFileHash(FRONT)}` };
