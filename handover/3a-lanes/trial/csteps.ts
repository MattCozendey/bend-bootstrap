// the wasm steps that a compiler takes for one book: csteps.ts COMPILER.wasm BOOK...
import { readFileSync } from "node:fs";
import { getWorker } from "../../src/Compiler/bench/causes.ts";
const w = getWorker(new Uint8Array(readFileSync(process.argv[2]!)), ({ name }) => name);
for (const f of process.argv.slice(3)) { const b = new Uint8Array(readFileSync(f)); const r = w(b)!; console.log(`${process.argv[2]!.split(/[\\/]/).at(-1)} ${f.split(/[\\/]/).at(-1)}: ${(r.work.all / 1e6).toFixed(1)} M steps, ${r.output.length} bytes`); }
