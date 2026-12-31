// turns.bend on today's module and on lanes: exit 3 after the last response, and a line of 4 bytes for each turn
import { runModule } from "../../src/Shared/shared.ts";
import { writeFileSync } from "node:fs";
const D = `${import.meta.dir}/`;
const next = (x: number) => (Math.imul(x, 1664525) + 1) >>> 0, mix = (a: number, b: number) => (Math.imul(a, 2654435761) + b) >>> 0;
const spin = (n: number, x: number) => { for (let k = 0; k < n; k++) x = next(x); return x; };
const fold = (d: number, i: number): number => { if (d === 0) { let x = i, s = i; for (let k = 0; k < 7; k++) { x = next(x); s = mix(s, x); } return s; } return mix(fold(d - 1, (i << 1) >>> 0), fold(d - 1, ((i << 1) + 1) >>> 0)); };
const [n, s, d, i] = [20000, 50, Number(process.env.DEPTH ?? 8), 7], answers = Number(process.env.ANSWERS ?? 4);
writeFileSync(`${D}turns.in`, new Uint8Array(Uint32Array.of(1000, n, s, d, i).buffer));
const want: number[] = [spin(n, i)]; 
const kept = fold(d, i), given = spin(s, i);
const leaves = (n: number, x: number): number[][] => Array.from({ length: 2 ** n }, (_, k) => { let y = (Math.imul(x, 2 ** n) + k) >>> 0; return Array.from({ length: 8 }, () => { const z = y; y = next(y); return z; }); });
const join = (xs: number[]): number => xs.length === 1 ? xs[0]! : join(xs.flatMap((x, k) => k % 2 ? [] : [mix(x, xs[k + 1]!)]));
const tree = (x: number) => { const xs: number[] = []; for (let k = 0; k < 20000; k++) { xs.unshift(x); x = next(x); } return xs.reduce((a, y) => mix(a, y), 0); };
for (let k = 0; k < answers; k++) want.push(mix(mix(tree(want.at(-1)!), given), kept));
const bytes = Buffer.concat(want.flatMap((x) => [Buffer.from(Uint32Array.of(x).buffer), Buffer.from("\n")]));
const run = (name: string, file: string, args: string[]) => {
  const p = Bun.spawnSync([`${D}host/target/release/spvhost.exe`, "--device", process.env.DEVICE ?? "NVIDIA", "--dump", ...args, file, `${D}turns.in`], { stdin: Buffer.from("a\n".repeat(answers)), timeout: 150000 });
  console.log(name, args.join(" "), "exit", p.exitCode, Buffer.compare(p.stdout, bytes) === 0 && p.exitCode === 3 ? "right" : `WRONG after ${Math.floor(p.stdout.length / 5)} of ${want.length}`, "|", p.stderr.toString().trim().split("\n").filter((l) => /^0:|^spvhost/.test(l)).join(" ").slice(0, 160));
};
runModule(`${D}spirv-compile.wasm`, `${D}turns.book`, `${D}turns.one.spirv`); run("today", `${D}turns.one.spirv`, []);
for (const v of process.argv.slice(2)) { runModule(`${D}v/${v}.wasm`, `${D}turns.book`, `${D}turns.${v}.spirv`); for (const w of [["8", "1000", "64"]]) run(v, `${D}turns.${v}.spirv`, ["--groups", w[0]!, "--turns", w[1]!, "--batch", w[2]!]); }
