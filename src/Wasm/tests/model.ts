// The compiled model for WasmTests.lean: runner.bend, compiled by src/main.wasm.

// imports

import { existsSync, writeFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { join } from "node:path";
import { getBend, getFileHash, getLake, getStamp, isKept, MAIN, REPO, run, runModule } from "../../Shared/shared.ts";

// constants

const WRITER = "src/Book/scripts/Write.lean";

// functions

// writes the module of runner.bend to work/runner.wasm, unless an earlier run made it there from the
// same book with the same compiler; and gives the variables that make WasmTests.lean use it, on each
// processor
export const writeRunner = (work: string): Record<"RUNNER" | "BUN" | "THREADS", string> => {
  const at = (name: string) => join(work, `runner.${name}`);
  run(getBend(join(REPO, "src/Wasm/tests/runner.bend"), at("bendtt")));
  const made = [at("bendtt"), MAIN, join(REPO, WRITER)].map(getFileHash).join(" ");
  if (!existsSync(at("wasm")) || !isKept(at("wasm"), made)) {
    run({
      ...getLake(["lean", WRITER], { BOOK: at("bendtt"), OUTPUT: at("book") }),
      stdout: "ignore",
    });
    runModule(MAIN, at("book"), at("wasm"));
    writeFileSync(getStamp(at("wasm")), made);
  }
  return {
    RUNNER: at("wasm"),
    BUN: process.execPath,
    THREADS: process.env.THREADS ?? String(availableParallelism()),
  };
};
