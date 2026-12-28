// Runs a compiled runner of the model on the cases of a folder (khronos/cases.hpp), JOBS at a time.

// imports

import { once } from "node:events";
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { isMainThread, parentPort, Worker, workerData } from "node:worker_threads";
import { getSession, getStop } from "../../Session/host.ts";
import { JOBS } from "./spec.ts";

// types

// what the runner says of a case: its output, or none when the engine stopped it
export type Said = { readonly path: string; readonly out: Uint8Array | undefined };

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

// what the compiled runner says of each case in the folder, with these words of its input (by their
// index) in place of its own. Cases differ much in length, so each worker takes the next one when it is
// done with another
export const runCases = async (
  runner: string,
  folder: string,
  words: Readonly<Record<number, number>> = {},
): Promise<readonly Said[]> => {
  const paths = readdirSync(folder)
    .filter((name) => name.endsWith(".in"))
    .sort()
    .map((name) => join(folder, name.slice(0, -".in".length)))
    .values();
  const said = await Promise.all(
    Array.from({ length: JOBS }, async () => {
      const worker = new Worker(import.meta.filename, { workerData: runner });
      const done = await Array.fromAsync(paths, async (path): Promise<Said> => {
        worker.postMessage({ path, words });
        const [out] = await once(worker, "message");
        return { path, out };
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
  parentPort?.on("message", ({ path, words }) => {
    const input = readFileSync(`${path}.in`);
    Object.entries(words).forEach(([index, word]) => input.writeUInt32LE(Number(word), 4 * Number(index)));
    parentPort?.postMessage(tryRunner(runner, input));
  });
}
