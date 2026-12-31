// time.ts DEVICE NEW OLD WORK SECONDS [ROW]: one lane, old against new host, for so many seconds a row, at least 11 pairs in turn.
// run: the time that both hosts print with --stats for the run, without start and compile (the old host rounds to 1 ms).
// wall: the whole process without --stats. Medians
import { writeFileSync } from "node:fs";
import { basename, join } from "node:path";
import * as G from "./win/src/Targets/shared/tests/gates.ts";
const [device, NEW, OLD, work, seconds, row] = process.argv.slice(2) as [string, string, string, string, string, string?];
const k = device === "Intel" ? 1 : 5;
const median = (xs: number[]) => { const s = xs.toSorted((a, b) => a - b); return s.length % 2 ? s[s.length >> 1]! : (s[s.length / 2 - 1]! + s[s.length / 2]!) / 2; };
let bad = 0;
const work5 = G.getWorkCase("even", 6, 180 * k, 1);
const rows: [string, G.Case, string[]][] = [
  ["work", work5, []], ["work, --ms 1", work5, ["--ms", "1"]], ["keep", G.getKeepCase(9, 6 * k, 1), []], ["share", G.getShareCase("rounds", 8, 60 * k, 200, 1), []],
  ["bitonic", G.getBitonicCase(k === 1 ? 8 : 10), []], ["deep", G.getLengthCase("deep", 12_000 * k), []]];
for (const [name, c, o] of rows.filter(([name]) => row === undefined || name === row)) {
  const spirv = join(work, `${basename(c.file, ".bend")}.spirv`), input = join(work, "timein"); writeFileSync(input, c.input);
  const start1 = (host: string, more: string[]) => {
    const t = performance.now(); const p = Bun.spawnSync([host, "--device", device, ...more, ...o, spirv, input], { stdout: "pipe", stderr: "pipe" }); const wall = performance.now() - t;
    if (p.exitCode !== 0 || Buffer.from(p.stdout).compare(c.want)) throw Error(`${c.label}: ${p.exitCode} ${p.stderr}`);
    return { wall, said: p.stderr.toString() };
  };
  const time = (host: string): [number, number] => {
    const { wall } = start1(host, []); const { said } = start1(host, ["--stats"]);
    return [Number(/run (\d+) ms/.exec(said)?.[1] ?? /"ms":([\d.]+)/.exec(said)![1]), wall];
  };
  time(OLD); time(NEW);
  const pairs: [[number, number], [number, number]][] = [];
  for (const start = performance.now(); pairs.length < 11 || performance.now() - start < Number(seconds) * 1000; ) {
    if (pairs.length % 2) { const b = time(NEW); pairs.push([time(OLD), b]); } else { const a = time(OLD); pairs.push([a, time(NEW)]); }
  }
  const [run, wall] = [0, 1].map((i) => { const a = median(pairs.map((p) => p[0][i]!)), b = median(pairs.map((p) => p[1][i]!)); return { a, b, d: (b / a - 1) * 100 }; });
  const ds = pairs.map(([a, b]) => (b[1] / a[1] - 1) * 100).toSorted((a, b) => a - b);
  const over = run!.d > 2 || wall!.d > 2; if (over) bad++;
  console.log(`${over ? "OVER" : "ok  "} | ${name} | ${device} | run ${run!.a.toFixed(1)} ${run!.b.toFixed(1)} ${run!.d.toFixed(2)}% | wall ${wall!.a.toFixed(1)} ${wall!.b.toFixed(1)} ${wall!.d.toFixed(2)}% | ${pairs.length} pairs, middle half of the wall pairs ${ds[ds.length >> 2]!.toFixed(2)}% to ${ds[(ds.length * 3) >> 2]!.toFixed(2)}%`);
}
process.exit(bad ? 1 : 0);
