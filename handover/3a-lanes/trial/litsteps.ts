import { readFileSync } from "node:fs";
import { getWorker } from "../../src/Compiler/bench/causes.ts";
const D = `${import.meta.dir}/`;

for (const [m, f] of [["pone","one"],["pgroup","group"]]) { const one = readFileSync(`${D}lit/${f}.words`);
  const r = getWorker(new Uint8Array(readFileSync(`${D}lit/${m}.wasm`)), ({ name }) => name)(new Uint8Array())!;
  console.log(m, r.work.all, "steps", r.output.length, "bytes, equal to the module:", Buffer.from(r.output).equals(one));
}
