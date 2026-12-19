// bun tools/fast-compiler/flamegraph.ts INPUT OUTPUT.html
// Only this command starts the sampling profiler. Node runs in a private
// directory and receives neither the input path nor the output path.

// imports

import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { getArgs } from "../../src/Shared/shared.ts";
import { getWorkload, SYMBOLS } from "./native.ts";
import { writeGraph } from "./graph.ts";

// side effects

const [input, output] = getArgs("INPUT", "OUTPUT.html");
if (existsSync(output) || existsSync(output + ".cpuprofile")) throw Error("Profile output already exists");
const { bytes, d, end, n, full, mem } = await getWorkload(input);
const tmp = mkdtempSync(join(import.meta.dir, ".profile-"));
try {
  writeFileSync(join(tmp, "native.wasm"), bytes);
  writeFileSync(join(tmp, "inputs.bin"), mem.subarray(8 * d));
  const worker = readFileSync(join(import.meta.dir, "sample.ts"), "utf8");
  writeFileSync(join(tmp, "sample.mjs"), new Bun.Transpiler({ loader: "ts", target: "node" }).transformSync(worker));
  const result = Bun.spawnSync({
    cmd: ["node", "--cpu-prof", "--cpu-prof-interval=100", "--cpu-prof-name=profile.cpuprofile",
      "sample.mjs", String(end), String(d)],
    cwd: tmp, stdout: "inherit", stderr: "inherit",
  });
  if (!result.success) throw Error("Node CPU sampling failed");
  const raw = readFileSync(join(tmp, "profile.cpuprofile"), "utf8");
  writeGraph(raw, output, SYMBOLS, "retrievalCycle", {
    title: "Native retrieval",
    engine: "Node · V8",
    details: n.toLocaleString("en-US") + " input names  ·  " + (full ? "Full spelling hash" : "Sampled suffix hash"),
    note: "Each cycle builds the index, probes every spelling, reads prepared handles, pushes and pops a sample of bindings and replaces rows in a batch. The chart includes only retrievalCycle samples. Staging and whole-program compilation are excluded.",
  });
  writeFileSync(output + ".cpuprofile", raw, { flag: "wx" });
} finally {
  rmSync(tmp, { recursive: true, force: true });
}
