// Loaded only for --profile. Run the original host once under Bun's
// sampling profiler, with the same module, arguments and output file.

// imports

import { existsSync, mkdtempSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { REPO } from "../../src/Shared/shared.ts";
import { writeGraph } from "./graph.ts";

// constants

// Cir.module.with, Mach.funcs.core and Cg.make_dispatch, in emitted order.
const COMPILER = ["alloc", "run", "allocate", "make", "release", "dec", "release_all",
  "copy", "unpack_pair", "walk", "free_cascade", "copy_slow", "dispatch"];

// functions

export const profile = (host: string, wasm: string, input: string, output: string, session = false, budget?: number) => {
  // Keep earlier runs available for comparisons.
  let prefix = output;
  for (let i = 1; existsSync(prefix + ".flamegraph.html") || existsSync(prefix + ".cpuprofile"); i++) {
    prefix = output + "." + i;
  }
  const html = prefix + ".flamegraph.html";
  const json = prefix + ".cpuprofile";
  const compiler = resolve(wasm) === join(REPO, "src/main.wasm");
  const size = statSync(input).size + Number(session);
  const dir = mkdtempSync(join(dirname(resolve(output)), ".compile-profile-"));
  try {
    const child = Bun.spawnSync({
      cmd: [process.execPath, "--cpu-prof", "--cpu-prof-interval=100", "--cpu-prof-dir=" + dir,
        "--cpu-prof-name=run.cpuprofile", host, wasm, ...(session ? ["--incremental"] : []),
        ...(budget === undefined ? [] : ["--fuel", String(budget)]), input, output],
      stdout: "inherit", stderr: "inherit",
    });
    const path = join(dir, "run.cpuprofile");
    if (!existsSync(path)) {
      if (!child.success) return child.exitCode || 1;
      throw Error("Bun did not write a CPU profile");
    }
    const raw = readFileSync(path, "utf8");
    writeFileSync(json, raw, { flag: "wx" });
    writeGraph(raw, html, compiler ? COMPILER : ["alloc", "run"], "run", {
      title: compiler ? "Self-hosted compilation" : "Wasm execution",
      engine: "Bun · JavaScriptCore",
      details: size.toLocaleString("en-US") + " input bytes  ·  One invocation  ·  Exit " + child.exitCode,
      note: "Only samples inside Wasm run are shown. The raw CPU profile includes host setup, module instantiation and file I/O. Sampling and engine inlining affect the distribution.",
    });
    return child.exitCode ?? 1;
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
};
