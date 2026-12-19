// bun tools/fast-compiler/flamegraph.ts INPUT OUTPUT.html
// Only this command starts the sampling profiler. Node runs in a private
// directory and receives neither the input path nor the output path.

// imports

import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { getArgs } from "../../src/Shared/shared.ts";
import { getWorkload, SYMBOLS } from "./native.ts";

// types

type Sample = {
  id: number;
  callFrame: { functionName: string };
  hitCount: number;
  children?: number[];
};
type Frame = { name: string; self: number; total: number; children: Frame[] };

// functions

// V8 emits distinct JS-to-Wasm adapters per signature and tier.
// Fold those variants together while keeping their samples visible.
const getName = ({ callFrame: { functionName: name } }: Sample) => {
  const match = /^wasm-function\[(\d+)\]$/.exec(name);
  if (match) return SYMBOLS[Number(match[1])] ?? name;
  return name.startsWith("js-to-wasm") ? "JS → Wasm" : name || "(anonymous)";
};

const getFrame = (samples: Sample[], nodes: Map<number, Sample>): Frame => {
  const self = samples.reduce((sum, s) => sum + s.hitCount, 0);
  const calls = samples.flatMap(s => (s.children ?? []).map(id => nodes.get(id)!));
  const children = Array.from(Map.groupBy(calls, getName).values(), group => getFrame(group, nodes))
    .filter(f => f.total > 0).sort((a, b) => b.total - a.total);
  return { name: getName(samples[0]!), self, total: children.reduce((n, f) => n + f.total, self), children };
};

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
  const { nodes } = JSON.parse(raw) as { nodes: Sample[] };
  const roots = nodes.filter(s => getName(s) === "retrievalCycle");
  if (!roots.length) throw Error("No retrieval cycles in Node profile");
  const root = getFrame(roots, new Map(nodes.map(s => [s.id, s])));
  if (!root.total) throw Error("No CPU samples in retrieval cycles");
  const data = JSON.stringify({ root, n, full }).replaceAll("<", "\\u003c");
  const html = readFileSync(join(import.meta.dir, "flamegraph.html"), "utf8");
  writeFileSync(output, html.replace("/*PROFILE*/", () => data), { flag: "wx" });
  writeFileSync(output + ".cpuprofile", raw, { flag: "wx" });
  console.log(root.total, "retrieval samples in", output);
} finally {
  rmSync(tmp, { recursive: true, force: true });
}
