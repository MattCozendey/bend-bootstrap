// equal.ts KIND [SET]: the module KIND against the wanted bytes and against the module of today with one lane
import { existsSync, writeFileSync } from "node:fs";
import { basename, join } from "node:path";
import { LARGE, SMALL } from "./cases.ts";
const D = import.meta.dir;
const [kind = "group0", set = "small"] = process.argv.slice(2);
const all = set === "large" ? LARGE : SMALL;
const names = process.env.CASES?.split(",") ?? Object.keys(all);
const lanes = (process.env.LANES ?? "1,2,8").split(","), turns = (process.env.TURNS ?? "500,2000").split(",");
const icd = process.env.SPV_ICD ? ["--icd", process.env.SPV_ICD] : [];
const T = Number(process.env.LIMIT ?? 120) * 1000;
const run = (file: string, input: string, args: string[]) => {
  const t = performance.now();
  const p = Bun.spawnSync([join(D, "spvhost"), ...icd, "--stats", ...args, file, input], { timeout: T, stdout: "pipe", stderr: "pipe" });
  const said = p.stderr.toString().trim().split("\n").at(-1) ?? "";
  let n: number | string = NaN;
  try { n = JSON.parse(said).dispatches.length; } catch {}
  return { code: p.exitCode, out: p.stdout, n, said: said.replace(/"dispatches".*/, "").slice(0, 140), s: ((performance.now() - t) / 1000).toFixed(1) };
};
let [ok, bad] = [0, 0];
for (const n of names) {
  const c = all[n]!, prog = basename(c.file, ".bend"), input = join(D, `${n}.in`);
  writeFileSync(input, c.input);
  const want = Buffer.from(c.want);
  const one = run(join(D, `${prog}.one.spirv`), input, ["--groups", "1", "--turns", "2000"]);
  if (one.code !== 0 || !want.equals(one.out)) console.log(`BASE ${n}: ${one.code} ${one.said}`);
  const line: string[] = [];
  for (const g of lanes) for (const t of turns) {
    const r = run(join(D, `${prog}.${kind}.spirv`), input, ["--groups", g, "--turns", t]);
    if (r.code === 0 && want.equals(r.out)) { ok++; line.push(`${g}x${t}:${r.n}`); } else { bad++; line.push(`${g}x${t}:FAIL`); console.log(`FAIL ${n} ${g} lanes ${t} turns: exit ${r.code}, ${r.out.length} bytes, ${r.s} s, ${r.said}`); }
  }
  console.log(`${n}: one ${one.n} | ${line.join(" ")}`);
}
console.log(`${kind} ${set}: ${ok} equal, ${bad} not`);

