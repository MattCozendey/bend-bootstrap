import { readFileSync } from "node:fs";
import { getWorker } from "../../src/Compiler/bench/causes.ts";
const D = `${import.meta.dir}/em/`;
for (const m of process.argv.slice(2)) {
  const r = getWorker(new Uint8Array(readFileSync(`${D}${m}.wasm`)), ({ name }) => name)(new Uint8Array())!;
  console.log(`${m}: ${(r.work.all / 1e6).toFixed(1)} M steps, ${r.output.length} bytes, ${(4 * r.work.all / r.output.length).toFixed(0)} steps for a word`);
  [...r.work.causes].toSorted((a, b) => b[1] - a[1]).slice(0, 22).forEach(([k, x]) => console.log(`  ${(x / 1e6).toFixed(1)} M ${k}`));
}
