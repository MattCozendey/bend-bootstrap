// one-off checks of spvhost on a real GPU: gpu.ts DEVICE NEW OLD WORK
import { mkdirSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
import { basename, join } from "node:path";
import { assemble, program } from "./asm.ts";
import * as G from "./win/src/Targets/shared/tests/gates.ts";
const [device, NEW, OLD, work] = process.argv.slice(2) as [string, string, string, string];
const S = import.meta.dir;
mkdirSync(work, { recursive: true });
let bad = 0, n = 0;
const check = (what: string, ok: boolean, more = "") => { n++; if (!ok) bad++; if (!ok || more) console.log(`${ok ? "ok  " : "FAIL"} ${what} ${more}`); };
const run = (host: string, args: string[], stdin = "") => {
  const p = Bun.spawnSync([host, "--device", device, ...args], { stdin: Buffer.from(stdin), stdout: "pipe", stderr: "pipe" });
  return { code: p.exitCode, out: Buffer.from(p.stdout).toString("hex"), err: p.stderr.toString().trim() };
};
const file = (name: string, bytes: Uint8Array) => { const f = join(work, name); writeFileSync(f, bytes); return f; };
// 1. programs of the compiler: old and new host say the same with no new option
const compiler = join(S, "win/.cache/spirv-compile.wasm");
const progs = "win/src/Compiler/tests/progs";
const old = readdirSync(join(S, progs)).filter((f) => f.endsWith(".bend"));
for (const f of old) {
  const { spirv } = G.getBuilt(work, compiler, join(S, progs, f));
  for (const text of ["", "hello", "x".repeat(3000)]) for (const framed of [[], ["--framed"]]) {
    const i = file("in", Buffer.from(text));
    const [a, b] = [OLD, NEW].map((h) => run(h, [...framed, spirv, i]));
    check(`old = new ${basename(f)} ${text.length} ${framed}`, a!.code === b!.code && a!.out === b!.out, a!.code ? `code ${b!.code}` : "");
  }
}
// 2. the gate programs with fixed turns, lanes and rounds, on today's shader
const seed = 77;
const cases = [G.getWorkCase("even", 4, 20, seed), G.getWorkCase("four", 2, 20, seed), G.getKeepCase(6, 4, seed), G.getShareCase("rounds", 5, 6, 20, seed), G.getShareCase("given", 30, 0, 9, seed),
  G.getShareCase("taken", 30, 0, 9, seed), G.getBitonicCase(5)];
const built = new Map(cases.map((c) => c.file).filter((f, k, a) => a.indexOf(f) === k).map((f) => [f, G.getBuilt(work, compiler, f).spirv]));
for (const c of cases) for (const o of [[], ["--turns", "500"], ["--groups", "2"], ["--turns", "500", "--groups", "8"], ["--turns", "2000", "--groups", "128"], ["--rounds", "500:1,500:8,500:1,2000:128,500:2"]]) {
  const r = run(NEW, ["--stats", ...o, built.get(c.file)!, file("in", c.input)]);
  let s: any; try { s = JSON.parse(r.err.split("\n").at(-1)!); } catch { s = undefined; }
  const right = r.code === 0 && r.out === Buffer.from(c.want).toString("hex");
  const want = o[0] === "--rounds" ? [[500, 1], [500, 8], [500, 1], [2000, 128], [500, 2]] : undefined;
  const rounds = s?.dispatches?.every((d: any, k: number) => want ? d.turns === want[k % 5]![0] && d.groups === want[k % 5]![1]
    : (o.includes("--turns") ? d.turns === Number(o[1]) : d.turns >= 500) && d.groups === (o.includes("--groups") ? Number(o.at(-1)) : 1));
  check(`${c.label} ${o.join(" ")}`, right && rounds, right && rounds ? "" : JSON.stringify(r).slice(0, 300));
  if (o.length === 0 && c === cases[0]) console.log(r.err.slice(0, 500));
}
// 3. modules that use several lanes
const words = (xs: number[]) => Buffer.from(Uint32Array.from(xs).buffer).toString("hex");
const widths = assemble(readFileSync(join(S, "widths.spvasm"), "utf8"));
const wf = file("widths.spirv", program(widths));
for (const [rounds, want] of [["2:2,3:1,4:2,5:1,1:2", [1, 2, 0, 0, 5, 0, 7, 8, 9, 0]], ["2:1,3:2,4:1,5:2,1:1", [1, 0, 0, 0, 5, 6, 7, 0, 9, 10]]] as const) {
  const r = run(NEW, ["--rounds", rounds, wf]);
  check(`widths ${rounds}`, r.code === 0 && r.out === words([...want]), r.code + " " + r.out);
}
const echoText = readFileSync(join(S, "echo.spvasm"), "utf8");
const echo = file("echo.spirv", program(assemble(echoText)));
for (const k of [1, 3, 128]) { const r = run(NEW, ["--groups", String(k), echo, file("in", Buffer.from("hello, spir-v"))]); check(`echo ${k}`, r.code === 0 && r.out === Buffer.from("hello, spir-v").toString("hex"), JSON.stringify(r)); }
// 4. ends that must be errors
const err = (what: string, code: number, args: string[]) => { const r = run(NEW, args); check(what, r.code === code && r.out === "", `code ${r.code}: ${r.err}`); };
err("groups 0", 1, ["--groups", "0", echo]);
err("rounds and turns", 1, ["--rounds", "5:1", "--turns", "3", echo]);
err("bad rounds", 1, ["--rounds", "5", echo]);
err("too many turns", 1, ["--turns", "4194305", echo]);
err("no such file", 1, ["nothing.spirv"]);
err("short program", 1, [file("short", program(widths).slice(0, 200))]);
err("odd program", 1, [file("odd", program(widths).slice(0, 201))]);
{ const r = run(NEW, ["--groups", "65536", echo]); check("most groups", r.code === 0, `code ${r.code}: ${r.err}`); }
err("most pages", 6, ["--max-pages", "70000", echo]);
err("large group", 6, [file("wide", program(assemble(echoText.replace("LocalSize 4 1 1", "LocalSize 4096 1 1"))))]);
err("many in a group", 6, [file("deep", program(assemble(echoText.replace("LocalSize 4 1 1", "LocalSize 1024 1024 1"))))]);
err("end outside the memory", 1, [file("out", program(assemble(echoText.replace("%last = OpLabel", "%last = OpLabel\nOpStore %p3 %page NonPrivatePointer").replace("OpStore %p4 %page NonPrivatePointer", "OpStore %p4 %page NonPrivatePointer")))), file("in", Buffer.from("hello"))]);
err("end at no word", 1, [file("un", program(assemble(echoText.replace("%last = OpLabel", "%last = OpLabel\nOpStore %p3 %1 NonPrivatePointer")))), file("in", Buffer.from("hello"))]);
if (device === "Intel") file("main", program(assemble(echoText.replace('"main"', '"mair"')))); else err("refused by the driver", 7, [file("main", program(assemble(echoText.replace('"main"', '"mair"'))))]);
err("grow the code", 1, [file("code", program(assemble(echoText.replace("OpStore %p3 %1 NonPrivatePointer", "OpStore %p3 %3 NonPrivatePointer"))))]);
{ const end = G.getSpirvEnd([NEW, "--device", device, "--stats", echo, file("in", Buffer.from("a\n\r\n"))]).end; check("framed end of gates.ts", end.kind === "result" && Buffer.from(end.bytes).toString() === "a\n\r\n", JSON.stringify(end)); }
// no module of the compiler has OpArrayLength (68)
if (device === "Intel") { const seen = new Set<number>(); let count = 0;
  for (const f of [...old.map((f) => basename(f, ".bend")), "work", "keep", "share", "bitonic"]) { const b = readFileSync(join(work, `${f}.spirv`)); const w = new Uint32Array(b.buffer.slice(b.byteOffset, b.byteOffset + b.length));
    let at = 1 + w[0]!; for (let k = 0; k < w[0]!; k++) { count++; const end = at + w[1 + k]!; if (w[at] !== 0x07230203) throw Error("no module"); for (let i = at + 5; i < end; i += w[i]! >>> 16) seen.add(w[i]! & 65535); at = end; } }
  check(`OpArrayLength in ${count} modules`, !seen.has(68), `opcodes ${[...seen].sort((a, b) => a - b).join(" ")}`); }
for (const stats of [[], ["--stats"]]) {
  const e = (args: string[]) => JSON.stringify(G.getSpirvEnd([NEW, "--device", device, ...stats, ...args]).end);
  check(`no_result ${stats}`, e([join(work, "big.spirv")]).includes('"no_result"'), e([join(work, "big.spirv")]));
  const keep = G.getKeepCase(6, 4, seed); const kf = file("keepin", keep.input);
  check(`out_of_memory ${stats}`, e(["--max-pages", "20", built.get(keep.file)!, kf]).includes('"out_of_memory"'), e(["--max-pages", "20", built.get(keep.file)!, kf]));
  const m = e([join(work, "main")]); check(`crash or refusal ${stats}`, device === "Intel" ? m.includes("exit 5") : m.includes('"refused"'), m);
}
console.log(`${device}: ${n} checks, ${bad} failures`);
process.exit(bad ? 1 : 0);
