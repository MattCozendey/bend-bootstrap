// machines.ts DEVICE: a one-off check of the two machines of a pair, each alone and both at once
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { getWasmMachine } from "./win/src/Targets/Wasm/Model/host.ts";
import { getSpirvMachine } from "./win/src/Targets/Spirv/Model/host.ts";
import type { Machine } from "./win/src/Targets/Pair/Model/machine.ts";
import * as G from "./win/src/Targets/shared/tests/gates.ts";
const device = process.argv[2]!; const work = join(import.meta.dirname, "win/.cache", device);
const run = (cmd: string[]) => { const p = Bun.spawnSync(cmd, { cwd: join(import.meta.dirname, "win") }); if (p.exitCode) throw Error(`${p.stderr}`); };
for (const x of ["wasm", "spirv"]) run([process.execPath, "tools/compile.ts", "src/Front/tests/io/print.bend", join(work, `print.${x}`)]);
let n = 0, bad = 0;
const check = (name: string, ok: boolean, more: unknown = "") => { n++; if (!ok) bad++; console.log(ok ? "ok  " : "FAIL", name, more); };
const text = (b: Uint8Array) => Buffer.from(b).toString();
const make = (kind: string, file: string, o = {}): Machine => { const b = readFileSync(join(work, `${file}.${kind}`)); return kind === "wasm" ? getWasmMachine(b) : getSpirvMachine(b, { device, maxPages: 0, lose: -1, ...o }); };
const once = (m: Machine, ...parts: Uint8Array[]) => { m.step(parts); return m.collect(); };
for (const kind of ["wasm", "spirv"]) {
  const echo = make(kind, "echo"); check(`${kind} is there`, echo.isOpen());
  const got = once(echo, Buffer.from("hello"), new Uint8Array(), Buffer.from(", wor"), Buffer.from("ld")); check(`${kind} four parts`, got.kind === "halt" && text(got.bytes) === "hello, world", got.kind);
  check(`${kind} an ended machine stays so`, once(echo, Buffer.from("x")).kind === "halt"); echo.stop();
  const none = make(kind, "big"); check(`${kind} no result`, once(none, Buffer.from("x")).kind === "no_result"); none.stop();
  // requests, and reads between steps
  const print = make(kind, "print"); const said: string[] = []; let e = once(print);
  while (e.kind === "reply" && said.length < 50) { said.push(text(e.bytes)); e = once(print); }
  check(`${kind} requests`, e.kind === "halt" && said.length === 7, `${said.length} ${e.kind}`);
  print.stop();
  const p2 = make(kind, "print"); once(p2);
  const whole = p2.read([{ at: 0, size: 65536 }])!; check(`${kind} reads a page`, whole?.[0]?.length === 65536);
  const [a, b, c] = p2.read([{ at: 1, size: 7 }, { at: 4093, size: 9 }, { at: 65535, size: 1 }])!;
  check(`${kind} reads at any byte`, !Buffer.compare(a!, whole[0]!.subarray(1, 8)) && !Buffer.compare(b!, whole[0]!.subarray(4093, 4102)) && c![0] === whole[0]![65535]);
  let low = 65536, high = 2 ** 33; while (high - low > 1) { const x = Math.floor((low + high) / 2); if (p2.read([{ at: x, size: 0 }])) low = x; else high = x; }
  check(`${kind} the end of its memory is ${low}`, low % 65536 === 0 && p2.read([{ at: low - 1, size: 1 }]) !== undefined && p2.read([{ at: low - 1, size: 2 }]) === undefined && p2.read([{ at: 0, size: 1 }, { at: low, size: 1 }]) === undefined);
  p2.stop();
  // 9 MiB, over the staging memory of 4 MiB
  const big = Uint8Array.from({ length: 9 << 20 }, (_, i) => (i * 7 + (i >> 9)) & 255); const m = make(kind, "echo");
  if (kind === "wasm") { const r = once(m, big.subarray(0, 5_000_001), big.subarray(5_000_001)); check("wasm 9 MiB", r.kind === "halt" && !Buffer.compare(r.bytes, big), r.kind); } m.stop();
}
writeFileSync(join(work, "junk.wasm"), Buffer.from("junk")); const junk = make("wasm", "junk"); check("wasm refused", once(junk).kind === "refused" && once(junk).kind === "refused"); junk.stop();
const odd = getSpirvMachine(Buffer.from("junk!"), { device, maxPages: 0, lose: -1 }); check("spirv junk is unsupported", once(odd).kind === "unsupported"); odd.stop();
const no = getSpirvMachine(readFileSync(join(work, "echo.spirv")), { device: "no such device", maxPages: 0, lose: -1 }); check("no device", !no.isOpen() && once(no).kind === "lost"); no.stop();
const test = G.getWorkCase("even", 6, 890, 1); const keep = G.getKeepCase(6, 4, 1);
const counted = getSpirvMachine(readFileSync(join(work, "work.spirv")), { device, maxPages: 0, lose: -1 }); once(counted, test.input); const first = counted.getDispatches(); check("spirv dispatches are counted", first > 0, first); counted.stop();
const lost = make("spirv", "work", { lose: 20 }); check("lost after 20 dispatches", lost.isOpen() && once(lost, test.input).kind === "lost" && once(lost, test.input).kind === "lost"); lost.stop();
const full = make("spirv", "keep", { maxPages: 20 }); check("spirv out of memory", once(full, keep.input).kind === "out_of_memory"); full.stop();
// both at once: a step comes back at once, and the two overlap
const times = (["wasm", "spirv"] as const).map((k) => { const m = make(k, "work"); m.isOpen(); const c = k === "wasm" ? G.getWorkCase("even", 6, 200_000, 1) : test; once(make(k, "echo"), c.input); const t = performance.now(); const r = once(m, c.input); const ms = performance.now() - t; check(`${k} work`, r.kind === "halt" && !Buffer.compare(r.bytes, c.want)); m.stop(); return { k, c, ms }; });
const ms = times.map(({ k, c }) => ({ m: make(k, "work"), c })); ms.forEach(({ m }) => m.isOpen());
const t = performance.now(); ms.forEach(({ m, c }) => m.step([c.input])); const launched = performance.now() - t; const busy = ms.map(({ m }) => !m.isDone(0));
const ends = ms.map(({ m }) => m.collect()); const both = performance.now() - t;
check("both at once", busy.every(Boolean) && ends.every((r, k) => r.kind === "halt" && !Buffer.compare(r.bytes, ms[k]!.c.want)), `launch ${launched.toFixed(2)} ms, alone ${times.map((x) => x.ms.toFixed(0)).join(" and ")} ms, together ${both.toFixed(0)} ms`);
ms.forEach(({ m }) => m.stop());
for (const k of ["spirv", "wasm"]) { const c = times.find((x) => x.k === k)!.c; const m = make(k, "work"); m.isOpen(); if (k === "wasm") Bun.sleepSync(100); m.step([c.input]); Bun.sleepSync(30); const was = !m.isDone(0); const u = performance.now(); m.stop(); const took = performance.now() - u; check(`${k} stop of a running step`, was && took < 200, `${took.toFixed(1)} ms`); }
console.log(`${device}: ${n} checks, ${bad} failures`); process.exit(bad ? 1 : 0);
