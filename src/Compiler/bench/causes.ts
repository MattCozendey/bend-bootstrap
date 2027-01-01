// What the instructions of a run were for. Each of them has one cause, so the causes of a run add
// up to all of its instructions:
//
//   saved for DEF   a straight run that saves values in a frame, to go on after a call of DEF. A
//                   def that is put in place of its call needs none.
//   rt NAME         a function of the runtime: Rt.array of arrays, Rt.tidy and most others of the
//                   collector
//   DEF             all else in the code of a def

// imports

import { globSync, readFileSync } from "node:fs";
import { basename, join } from "node:path";
import { REPO } from "../../Shared/shared.ts";
import { type Counted, getCounted, getCounts, type Run, type Target } from "./counters.ts";

// types

type Bytes = Uint8Array<ArrayBuffer>;

// what a module exports to its host (src/Targets/Wasm/Model/impl.bend, Host)
type Exports = {
  readonly memory: WebAssembly.Memory;
  readonly alloc: (size: number) => number;
  readonly run: (address: number, size: number) => number;
};

// a def in a module: how many instructions its code has, and whether it calls itself
export type Def = { readonly name: string; readonly size: number; readonly isLoop: boolean };

// all: the instructions of a run; saved: the words that it saved in frames, and made: those of its
// new records and functions; causes: the instructions of each cause
export type Work = {
  readonly all: number;
  readonly saved: number;
  readonly made: number;
  readonly causes: ReadonlyMap<string, number>;
};

// a run of a module on an input
type Worked = { readonly output: Bytes; readonly work: Work };

// run gives the module of a book
type Compiler = { readonly label: string; readonly run: (book: Bytes) => Bytes };

// constants

const NO_ROOM = 0xffffffff;

// the functions of the runtime, by their numbers in the source of this tree. A module of another
// tree may number them in another way.
const RUNTIME: ReadonlyMap<string, string> = new Map(
  globSync("src/Compiler/*/impl.bend", { cwd: REPO }).flatMap((file) =>
    Array.from(
      readFileSync(join(REPO, file), "utf8").matchAll(
        /^def (Rt\.[\w.]+)\(\) -> Nat:\n {2}(\d+)n$/gm,
      ),
      ([, name = "", number]) => [`rt(${number})`, name] as const,
    ),
  ),
);

// functions

// the def that a function of a module is a block of, by the name of the function
const getDef = (name: string): string =>
  RUNTIME.get(name) ??
  name
    .replace(/:\d+$/, "")
    .replaceAll(/_([0-9a-f]{2})_/g, (_, code: string) => String.fromCharCode(parseInt(code, 16)))
    .replaceAll("__", "_");

// an instance of the module that ran on the input, and its output
const getRun = (
  module: WebAssembly.Module,
  input: Bytes,
): { readonly instance: WebAssembly.Instance; readonly output: Bytes } => {
  const instance = new WebAssembly.Instance(module, {});
  const { memory, alloc, run } = instance.exports as Exports;
  const address = alloc(input.length) >>> 0;
  if (address === NO_ROOM) throw Error("out of memory");
  new Uint8Array(memory.buffer).set(input, address);
  const status = run(address, input.length);
  if (status !== 0) throw Error(`status ${status}`);
  const [from = 0, length] = new Uint32Array(memory.buffer, 0, 2);
  return { instance, output: new Uint8Array(memory.buffer, from, length).slice() };
};

// the output of the module on each input that it gets
const getRunner = (wasm: Bytes): ((input: Bytes) => Bytes) => {
  const module = new WebAssembly.Module(wasm);
  return (input) => getRun(module, input).output;
};

// the compilers of a script, by its arguments [LABEL=]COMPILER.wasm
export const getCompilers = (args: readonly string[]): readonly Compiler[] =>
  args.map((arg) => {
    const [, label, path = ""] = /^(?:([^=]*)=)?(.*)$/.exec(arg) ?? [];
    return { label: label ?? basename(path, ".wasm"), run: getRunner(readFileSync(path)) };
  });

// the output of the module on an input with its work. toName gives the name to show for a def:
// those with one name are one.
export const getWorker = (
  wasm: Bytes,
  toName: (def: Def) => string,
): ((input: Bytes) => Worked) => {
  const counted: Counted = getCounted(wasm);
  const { runs, names } = counted;
  const module = new WebAssembly.Module(counted.wasm);
  const defs = new Map(
    Array.from(
      Map.groupBy(names, ([, name]) => getDef(name)),
      ([name, blocks]) => {
        const fns = new Set(blocks.map(([fn]) => fn));
        const own = runs.filter(({ fn }) => fns.has(fn));
        const def = {
          name,
          size: own.reduce((sum, { all }) => sum + all, 0),
          isLoop: own.some(({ fn, to }) => typeof to === "number" && to <= fn && fns.has(to)),
        };
        return blocks.map(([fn]) => [fn, toName(def)] as const);
      },
    ).flat(),
  );
  const getName = (target: Target): string =>
    target === "unknown" ? "an unknown function" : (defs.get(target) ?? "?");
  const groups = Array.from(
    Map.groupBy(runs.keys(), (k) => {
      const { fn, cells, to, calls } = runs[k] as Run;
      const name = getName(fn);
      if (names.get(fn)?.startsWith("rt(")) return `rt ${name}`;
      return cells.frame === 0 ? name : `saved for ${getName(to ?? calls.at(-1) ?? "unknown")}`;
    }),
  );
  return (input) => {
    const { instance, output } = getRun(module, input);
    const counts = getCounts(instance, counted);
    const getSum = (ks: readonly number[], getOne: (run: Run) => number): number =>
      ks.reduce((sum, k) => sum + (counts[k] ?? 0) * getOne(runs[k] as Run), 0);
    const ran = [...runs.keys()].filter((k) => counts[k] !== 0);
    return {
      output,
      work: {
        all: getSum(ran, ({ all }) => all),
        saved: getSum(ran, ({ cells }) => cells.frame),
        made: getSum(ran, ({ cells }) => cells.record + cells.closure),
        causes: new Map(groups.map(([cause, ks]) => [cause, getSum(ks, ({ all }) => all)])),
      },
    };
  };
};
