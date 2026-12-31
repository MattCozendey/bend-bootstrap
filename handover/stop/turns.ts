// turns.bend on today's module and on lanes: exit 3 after the last response, and a line of 4 bytes for each turn
import { runModule } from "../../src/Shared/shared.ts";
import { writeFileSync } from "node:fs";
const D = `${import.meta.dir}/`;
const next = (x: number) => (Math.imul(x, 1664525) + 1) >>> 0, mix = (a: number, b: number) => (Math.imul(a, 2654435761) + b) >>> 0;
const spin = (n: number, x: number) => { for (let k = 0; k < n; k++) x = next(x); return x; };
const fold = (d: number, i: number): number => { if (d === 0) { let x = i, s = i; for (let k = 0; k < 7; k++) { x = next(x); s = mix(s, x); } return s; } return mix(fold(d - 1, (i << 1) >>> 0), fold(d - 1, ((i << 1) + 1) >>> 0)); };
const [n, s, d, i] = [20000, 50, Number(process.env.DEPTH ?? 8), 7], answers = Number(process.env.ANSWERS ?? 4);
writeFileSync(`${D}turns${process.pid}.in`, new Uint8Array(Uint32Array.of(1000, n, s, d, i).buffer));
const want: number[] = [spin(n, i)]; 
const kept = fold(d, i), given = spin(s, i);
const leaves = (n: number, x: number): number[][] => Array.from({ length: 2 ** n }, (_, k) => { let y = (Math.imul(x, 2 ** n) + k) >>> 0; return Array.from({ length: 8 }, () => { const z = y; y = next(y); return z; }); });
const join = (xs: number[]): number => xs.length === 1 ? xs[0]! : join(xs.flatMap((x, k) => k % 2 ? [] : [mix(x, xs[k + 1]!)]));
const tree = (x: number) => { const xs: number[] = []; for (let k = 0; k < 20000; k++) { xs.unshift(x); x = next(x); } return xs.reduce((a, y) => mix(a, y), 0); };
for (let k = 0; k < answers; k++) want.push(mix(mix(tree(want.at(-1)!), given), kept));
const bytes = Buffer.concat(want.flatMap((x) => [Buffer.from(Uint32Array.of(x).buffer), Buffer.from("\n")]));

const [kind = "stop", ...ways] = process.argv.slice(2);
let bad = 0;
for (const w of ways) {
  const [g, t, m] = w.split(":");
  const p = Bun.spawnSync([`${D}spvhost`, "--stats", "--groups", g!, "--turns", t!, ...(m ? ["--max-pages", m] : []), `${D}turns.${kind}.spirv`, `${D}turns${process.pid}.in`], { stdin: Buffer.from("a\n".repeat(answers)), timeout: 100000 });
  const said = p.stderr.toString().trim().split("\n").at(-1) ?? "", ok = Buffer.compare(p.stdout, bytes) === 0 && p.exitCode === 3;
  if (!ok) bad++;
  console.log(`${kind} ${w}: exit ${p.exitCode} ${ok ? "right" : `WRONG after ${Math.floor(p.stdout.length / 5)} of ${want.length}`} ${said.match(/"dispatches":.*/)?.[0].split("turns").length! - 1} dispatches ${said.match(/"pages.*?]/)?.[0]} ${said.match(/"stops":\w+/)?.[0]} ${ok ? "" : said.slice(0, 120)}`);
}
console.log(`${bad} bad`);
