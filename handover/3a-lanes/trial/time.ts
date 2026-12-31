import { readFileSync } from "node:fs";
const D = `${import.meta.dir}/`;
const HOST = `${D}host/target/release/spvhost.exe`;
const REPEATS = Number(process.env.REPEATS ?? 5);
const CASES = (process.env.CASES ?? "work8,bitonic12").split(",");
const DEVICES = (process.env.DEVICES ?? "NVIDIA").split(",");
type Conf = readonly [string, "one" | "group", readonly string[]];
const g = (n: number, t: number, b: number): Conf => [`many ${n} lanes, ${t} turns, batch ${b}`, "group", ["--groups", `${n}`, "--turns", `${t}`, "--batch", `${b}`]];
const CONFS: readonly Conf[] = [
  ["today's module, 1 lane", "one", []],
  g(1, 50000, 1),
  ...(process.env.LANES ?? "8,64").split(",").flatMap((n) => (process.env.ROUNDS ?? "250x16,1000x16").split(",").map((r) => { const [t, k] = r.split("x").map(Number); return g(Number(n), t as number, k as number); })),
];
const mid = (xs: readonly number[]): number => xs.toSorted((a, b) => a - b)[xs.length >> 1] as number;
const once = (dev: string, c: string, [, kind, args]: Conf) => {
  const p = Bun.spawnSync([HOST, "--device", dev, "--stats", ...args, `${D}${c.replace(/\d+$/, "")}.${kind}.spirv`, `${D}${c}.in`]);
  const ok = p.exitCode === 0 && Buffer.compare(p.stdout, readFileSync(`${D}${c}.want`)) === 0;
  const last = p.stderr.toString().trim().split("\n").at(-1) ?? "";
  if (!ok) { console.log(`FAIL ${dev} ${c} ${args.join(" ")}: exit ${p.exitCode} ${last.slice(0, 200)}`); return undefined; }
  const j = JSON.parse(last);
  return { ms: j.ms, busy: j.busyMs, gpu: j.gpuMs, n: j.dispatches.length, pages: j.pages.reduce((a: number, b: number) => a + b, 0) };
};
// one use of the slot takes at most 10 minutes
const END = Date.now() + 9 * 60_000;
for (const dev of DEVICES) for (const c of CASES) {
  if (Date.now() > END) { console.log(`no time for ${dev} ${c}`); continue; }
  for (const k of CONFS) once(dev, c, k);
  const runs = Array.from({ length: REPEATS }, (_, r) => (Date.now() > END ? [] : r % 2 ? CONFS.toReversed() : CONFS).map((k) => [k[0], once(dev, c, k)] as const)).flat();
  const of = (name: string) => runs.flatMap(([n, x]) => (n === name && x ? [x] : []));
  const base = mid(of(CONFS[0]![0]).map((x) => x.ms));
  for (const [name] of CONFS) {
    const xs = of(name);
    if (xs.length === 0) { console.log(`${dev} | ${c} | ${name} | no right run`); continue; }
    const ms = xs.map((x) => x.ms);
    console.log(`${dev} | ${c} | ${name} | run ms ${mid(ms).toFixed(1)} (${Math.min(...ms).toFixed(1)} to ${Math.max(...ms).toFixed(1)}) | ${(base / mid(ms)).toFixed(2)}x | busy ${mid(xs.map((x) => x.busy)).toFixed(1)} | gpu ${mid(xs.map((x) => x.gpu)).toFixed(1)} | ${mid(xs.map((x) => x.n))} submits | ${xs[0]!.pages} pages | ${xs.length}/${REPEATS} right`);
  }
}
