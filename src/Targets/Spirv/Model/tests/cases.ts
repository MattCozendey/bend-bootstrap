// Runs a compiled runner of the model on cases (khronos/cases.hpp), JOBS at a time.

// imports

import { once } from "node:events";
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { isMainThread, parentPort, Worker, workerData } from "node:worker_threads";
import { getSession, getStop } from "../../../../Session/host.ts";
import { JOBS } from "./spec.ts";

// types

// parts: by the end of their names
export type Case = { readonly name: string; readonly parts: Readonly<Record<string, Buffer>> };
// what the runner says of a case: its output, or none when the engine stopped it
export type Said = Case & { readonly out: Uint8Array | undefined };

// constants

// the words of the input of runner.bend that hold the seed of the order of the lanes, and the mode: floats
// as the module asks for them, exact floats, or the validator alone
export const [SEED, MODE] = [3, 4];
export const [AS_ASKED, EXACT, VALIDATE] = [0, 1, 2];

// functions

export const tryRunner = (runner: WebAssembly.Module, input: Uint8Array): Uint8Array | undefined => {
  try {
    return getStop(getSession(runner), input).bytes;
  } catch {
    return undefined;
  }
};

// the parts in a file that a program of khronos/ wrote: the name of each, and its bytes
function* getParts(file: Buffer): Generator<readonly [string, Buffer]> {
  for (let at = 0; at < file.length; ) {
    const named = file.indexOf("\n", at);
    const from = file.indexOf("\n", named + 1) + 1;
    const end = from + Number(file.toString("latin1", named + 1, from - 1));
    yield [file.toString("utf8", at, named), file.subarray(from, end)];
    at = end;
  }
}

// the cases in these files. One that is there more than once has all its parts
export const readCases = (...files: readonly string[]): readonly Case[] => {
  const parts = files.flatMap((file) => [...getParts(readFileSync(file))]);
  const cases = Map.groupBy(parts, ([name]) => name.slice(0, name.lastIndexOf(".")));
  return Array.from(cases, ([name, all]) => ({
    name,
    parts: Object.fromEntries(all.map(([part, bytes]) => [part.slice(name.length + 1), bytes])),
  }));
};

// the cases in a folder where each part is a file
export const readFolder = (folder: string): readonly Case[] =>
  readdirSync(folder)
    .filter((file) => file.endsWith(".in"))
    .sort()
    .map((file) => ({ name: file.slice(0, -".in".length), parts: { in: readFileSync(join(folder, file)) } }));

// writes the parts of a case to files in the folder, to look at, and gives their path without its end
export const writeCase = (folder: string, { name, parts }: Case): string => {
  mkdirSync(folder, { recursive: true });
  Object.entries(parts).forEach(([part, bytes]) => writeFileSync(join(folder, `${name}.${part}`), bytes));
  return join(folder, name);
};

// what the compiled runner says of each case, with these words of its input (by their index) in place of
// its own. Cases differ much in length, so each worker takes the next one when it is done with another
export const runCases = async (
  runner: string,
  cases: readonly Case[],
  words: Readonly<Record<number, number>> = {},
): Promise<readonly Said[]> => {
  const queue = cases.values();
  const said = await Promise.all(
    Array.from({ length: JOBS }, async () => {
      const worker = new Worker(import.meta.filename, { workerData: runner });
      const done = await Array.fromAsync(queue, async (one): Promise<Said> => {
        // a copy, since a message has the whole buffer that a part of a file is in
        worker.postMessage({ input: new Uint8Array(one.parts.in ?? []), words });
        const [out] = await once(worker, "message");
        return { ...one, out };
      });
      await worker.terminate();
      return done;
    }),
  );
  return said.flat();
};

// side effects

if (!isMainThread) {
  const runner = new WebAssembly.Module(readFileSync(workerData));
  parentPort?.on("message", ({ input, words }) => {
    const view = new DataView(input.buffer);
    Object.entries(words).forEach(([index, word]) => view.setUint32(4 * Number(index), Number(word), true));
    parentPort?.postMessage(tryRunner(runner, input));
  });
}
