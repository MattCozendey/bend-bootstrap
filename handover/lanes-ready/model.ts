// model.ts WORK: the hand-made programs on the model, one line for each driver
import { mkdirSync, readFileSync, writeFileSync } from "node:fs"; import { join } from "node:path";
import { asker, jumper, program, value, worker } from "./progs.ts";
import { tryRunner } from "../src/Targets/Spirv/Model/tests/cases.ts"; import { getModel } from "../src/Targets/Spirv/Model/tests/spec.ts";
const work = process.argv[2]!; mkdirSync(work, { recursive: true });
const runner = new WebAssembly.Module(readFileSync(getModel(work, "program")));
const w = (x: number) => { const b = Buffer.alloc(4); b.writeUInt32LE(x); return b; };
const run = (p: Uint8Array, rounds: number, groups = 0, seed = 0) => { const o = tryRunner(runner, Buffer.concat([Buffer.from([groups, seed, rounds]), w(p.length / 4), p])); if (!o) return "none";
  const b = Buffer.from(o.slice(1)); return JSON.stringify([o[0], ...(b.length % 4 ? b : new Uint32Array(b.buffer.slice(b.byteOffset, b.byteOffset + b.length)))]); };
const [rounds, seed] = [20, 1234567]; const progs = { asks: program(asker(5000), worker(rounds, seed)), limit: program(asker(3), worker(rounds, seed)), jumps: program(jumper(), worker(rounds, seed)) };
for (const m of [asker(5000), asker(3), jumper(), worker(rounds, seed)].entries()) writeFileSync(join(work, `m${m[0]}.spv`), new Uint8Array(m[1].buffer));
console.log("value", value(rounds, seed));
for (const [name, p] of Object.entries(progs)) if (name === process.argv[3]) for (const r of [...(name === "asks" ? [] : [0]), 5, 6, 7, 8, 9, 10, 12, 15, 20, 30, 40]) console.log(name, `ready from dispatch ${r - 5}`, run(p, r), run(p, r, 6, 7));
