// per turn: the collections of an instrumented module (words 4..7: minors, words they moved, majors, words they moved)
import { readFileSync } from "node:fs";
import { getSession } from "/home/user/bend-bootstrap/src/Session/host.ts";
import { getHost, getReplied } from "/home/user/bend-bootstrap/src/Solver/scripts/computehost.ts";
const [MODULE_PATH = "", ...STEPS] = process.argv.slice(2);
const session = getSession(new WebAssembly.Module(readFileSync(MODULE_PATH)));
const MB = (x: bigint | number) => (Number(x) / 1048576).toFixed(1);
const counts = () => Array.from(new BigUint64Array(session.memory.buffer, 32, 4), Number);
let host = getHost();
let before = counts();
for (const step of STEPS) {
  const letter = step.slice(0, 1);
  const rest = step.slice(2);
  const arg = rest === "" ? new Uint8Array() : letter === "R" ? Buffer.from(rest) : readFileSync(rest);
  const t = performance.now();
  const replied = getReplied(host, session, Buffer.concat([Buffer.from(letter), arg]));
  host = replied.host;
  const ms = performance.now() - t;
  const now = counts();
  const [minors, minorWords, majors, majorWords] = now.map((x, i) => x - before[i]!);
  before = now;
  session.save(8128);
  const v = new BigUint64Array(session.memory.buffer, 8128, 8);
  console.log(`${step.slice(0, 1)} ${ms.toFixed(0)} ms: ${minors} minor collections moved ${MB(minorWords! * 8)} MiB (${(minorWords! * 8 / 1024 / Math.max(1, minors!)).toFixed(0)} KiB each, ${(100 * minorWords! * 8 / (minors! * 1048576)).toFixed(1)}% of a nursery); ${majors} major moved ${MB(majorWords! * 8)} MiB; top ${MB(v[4]!)} end ${MB(v[6]!)}`);
}
