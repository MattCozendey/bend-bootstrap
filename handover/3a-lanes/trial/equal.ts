// the same bytes as one lane of today's module, and as plain arithmetic says, on each number of lanes and turns
import { readFileSync } from "node:fs";
import { LARGE, SMALL } from "./cases.ts";
const D = `${import.meta.dir}/`;
const HOST = `${D}host/target/release/spvhost.exe`;
const dev = process.env.DEVICE ?? "NVIDIA";
const names = process.env.CASES?.split(",") ?? Object.keys(process.env.SET === "large" ? LARGE : SMALL);
const ways = [["1"], ["2"], ["8"], ["64"]].flatMap(([n]) => (process.env.WAYS ?? "137x1,500x1,2000x1,1000x16").split(",").map((w) => { const [t, b] = w.split("x"); return ["--groups", n, "--turns", t, "--batch", b] as string[]; }));
const run = (n: string, kind: string, args: string[]) => { const p = Bun.spawnSync([HOST, "--device", dev, ...args, `${D}${n.replace(/[_\d].*$/, "")}.${kind}.spirv`, `${D}${n}.in`], { timeout: 120_000 }); return { code: p.exitCode, out: p.stdout, err: p.stderr.toString().trim().split("\n").at(-1)?.slice(0, 160) }; };
let [ok, bad] = [0, 0];
for (const n of names) {
  const want = readFileSync(`${D}${n}.want`);
  const one = run(n, "one", []);
  if (one.code !== 0 || Buffer.compare(one.out, want) !== 0) console.log(`BASE ${n}: ${one.code} ${one.err}`);
  for (const w of ways) { const r = run(n, "group", w); if (r.code === 0 && Buffer.compare(r.out, want) === 0 && Buffer.compare(r.out, one.out) === 0) ok++; else { bad++; console.log(`FAIL ${n} ${w.join(" ")}: exit ${r.code}, ${r.out.length} bytes, ${r.err}`); } }
}
console.log(`${dev}: ${ok} equal, ${bad} not`);
process.exit(bad ? 1 : 0);
