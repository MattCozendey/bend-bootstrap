// Runs bin/front.wasm, the compiler with its own parser, on a program (src/front.bend says what it gives).

// imports

import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { REPO } from "../Shared/shared.ts";
import { getSources } from "./sources.ts";

// types

type Exports = {
  readonly memory: WebAssembly.Memory;
  readonly alloc: (size: number) => number;
  readonly run: (at: number, size: number) => number;
};

// what the front end gives: the bytes of a module or of a book, or why it refuses the program
export type Outcome = { readonly bytes: Uint8Array } | { readonly refused: string };

// what the front end is asked for (src/front.bend)
export type Command = "M" | "S" | "B" | "U" | "C" | "R";

// constants

// FRONT in the env: another build, which stands in for the one of the repo
export const FRONT = process.env.FRONT ?? join(REPO, "bin/front.wasm");
const NO_ROOM = 0xffffffff;
const REFUSED = "Error: ";

// functions

// a refusal with the line of its place, which the front end gives in bytes. A file that is missing has none
const getRefusal = (text: string): string => {
  const [, file = "", at = "", why = ""] = /^((?:[A-Za-z]:)?\/.*?):(\d+): (.*)$/s.exec(text) ?? [];
  if (file === "" || !existsSync(file)) return text;
  const lines = readFileSync(file).subarray(0, Number(at)).toString().split("\n");
  return `${file}:${lines.length}:${(lines.at(-1)?.length ?? 0) + 1}: ${why}`;
};

// what a compiled module gives for the bytes of an input
export const getResult = (module: WebAssembly.Module, input: Uint8Array): Outcome => {
  const { memory, alloc, run } = new WebAssembly.Instance(module, {}).exports as Exports;
  const at = alloc(input.length) >>> 0;
  if (at === NO_ROOM) return { refused: "out of memory" };
  new Uint8Array(memory.buffer).set(input, at);
  if (run(at, input.length) !== 0) return { refused: "out of memory" };
  const view = new DataView(memory.buffer);
  return { bytes: new Uint8Array(memory.buffer, view.getUint32(0, true), view.getUint32(4, true)).slice() };
};

const getOutcome = (module: WebAssembly.Module, command: Command, file: string, isModule?: boolean): Outcome => {
  const result = getResult(module, getSources(command, file, isModule));
  if ("refused" in result) return result;
  const { bytes } = result;
  const head = Buffer.from(bytes.subarray(0, REFUSED.length)).toString("latin1");
  return head === REFUSED ? { refused: getRefusal(Buffer.from(bytes.subarray(REFUSED.length)).toString()) } : { bytes };
};

// the same, and a file that cannot be read, or an engine that gives up, is a refusal too
export const tryOutcome = (module: WebAssembly.Module, command: Command, file: string, isModule?: boolean): Outcome => {
  try {
    return getOutcome(module, command, file, isModule);
  } catch (error) {
    return { refused: error instanceof Error ? error.message : String(error) };
  }
};
