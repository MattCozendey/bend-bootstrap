// measure a session's memory: registers after each step
import { readFileSync } from "node:fs";
import { getSession, getSnapshot } from "/home/user/bend-bootstrap/src/Session/host.ts";
import { getHost, getReplied } from "/home/user/bend-bootstrap/src/Solver/scripts/computehost.ts";
const [MODULE_PATH = "", ...STEPS] = process.argv.slice(2);
const session = getSession(new WebAssembly.Module(readFileSync(MODULE_PATH)));
const regs = () => {
  session.save(8128);
  const v = new BigUint64Array(session.memory.buffer, 8128, 8);
  return Array.from(v, (x) => "0x" + x.toString(16));
};
console.log("start", regs(), session.memory.buffer.byteLength / 65536);
let host = getHost();
for (const step of STEPS) {
  const letter = step.slice(0, 1);
  const rest = step.slice(2);
  const arg = rest === "" ? new Uint8Array() : readFileSync(rest);
  const t = performance.now();
  const replied = getReplied(host, session, Buffer.concat([Buffer.from(letter), arg]));
  host = replied.host;
  console.log(step, (performance.now() - t).toFixed(0), "ms", "pages", session.memory.buffer.byteLength / 65536, regs());
}
const t = performance.now();
const snap = getSnapshot(session);
console.log("snapshot", snap.length, (performance.now() - t).toFixed(0), "ms");
