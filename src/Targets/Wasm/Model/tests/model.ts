// The compiled model for WasmTests.lean: runner.bend, compiled by bin/seed.wasm.

// imports

import { existsSync, writeFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { join } from "node:path";
import { getLowering } from "../../../../Front/lower.ts";
import { getFileHash, getLake, getStamp, isKept, REPO, run, runModule, SEED } from "../../../../Shared/shared.ts";

// constants

const WRITER = "src/Book/scripts/Write.lean";

// functions

// writes the module of runner.bend to work/runner.wasm, unless an earlier run made it there from the
// same book with the same compiler; and gives the variables that make WasmTests.lean use it, on each
// processor
export const writeRunner = (work: string): Record<"RUNNER" | "BUN" | "THREADS", string> => {
  const at = (name: string) => join(work, `runner.${name}`);
  run(getLowering(join(REPO, "src/Targets/Wasm/Model/tests/runner.bend"), at("bendtt")));
  const made = [at("bendtt"), SEED, join(REPO, WRITER)].map(getFileHash).join(" ");
  if (!existsSync(at("wasm")) || !isKept(at("wasm"), made)) {
    run({
      ...getLake(["lean", WRITER], { BOOK: at("bendtt"), OUTPUT: at("book") }),
      stdout: "ignore",
    });
    runModule(SEED, at("book"), at("wasm"));
    writeFileSync(getStamp(at("wasm")), made);
  }
  return {
    RUNNER: at("wasm"),
    BUN: process.execPath,
    THREADS: process.env.THREADS ?? String(availableParallelism()),
  };
};
