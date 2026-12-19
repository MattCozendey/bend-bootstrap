// imports

import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

// types

type Sample = {
  id: number;
  callFrame: { functionName: string };
  hitCount: number;
  children?: number[];
};
type Frame = { name: string; self: number; total: number; children: Frame[] };

type Report = {
  title: string;
  engine: string;
  details: string;
  note: string;
};

// functions

// V8 emits distinct JS-to-Wasm adapters per signature and tier.
// Fold those variants together while keeping their samples visible.
const getName = ({ callFrame: { functionName: name } }: Sample, symbols: readonly string[]) => {
  const match = /^\.?wasm-function\[(\d+)\]$/.exec(name);
  if (match) return symbols[Number(match[1])] ?? name;
  return name.startsWith("js-to-wasm") ? "JS → Wasm" : name || "(anonymous)";
};

const getFrame = (samples: Sample[], nodes: Map<number, Sample>, symbols: readonly string[]): Frame => {
  const self = samples.reduce((sum, s) => sum + s.hitCount, 0);
  const calls = samples.flatMap(s => (s.children ?? []).map(id => nodes.get(id)!));
  const children = Array.from(Map.groupBy(calls, child => getName(child, symbols)).values(), group => getFrame(group, nodes, symbols))
    .filter(f => f.total > 0).sort((a, b) => b.total - a.total);
  return { name: getName(samples[0]!, symbols), self, total: children.reduce((n, f) => n + f.total, self), children };
};

export const writeGraph = (raw: string, output: string, symbols: readonly string[], entry: string, report: Report) => {
  const { nodes } = JSON.parse(raw) as { nodes: Sample[] };
  const roots = nodes.filter(s => getName(s, symbols) === entry);
  const root = roots.length ? getFrame(roots, new Map(nodes.map(s => [s.id, s])), symbols)
    : { name: entry, self: 0, total: 0, children: [] };
  const data = JSON.stringify({ root, report }).replaceAll("<", "\\u003c");
  const html = readFileSync(join(import.meta.dir, "flamegraph.html"), "utf8");
  writeFileSync(output, html.replace("/*PROFILE*/", () => data), { flag: "wx" });
  console.log(root.total, "CPU samples inside", entry, "in", output);
  if (!root.total) console.warn("No samples inside the selected call. The invocation may be too short.");
};
