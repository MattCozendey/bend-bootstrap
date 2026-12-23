// measure a session's memory: registers after each step; then a young collection (a small turn),
// then a full one (the register `from` set to the start of the old space by the host: a hack to measure)
import { readFileSync } from "node:fs";
import { getSession, getSnapshot } from "/home/user/bend-bootstrap/src/Session/host.ts";
import { getHost, getReplied } from "/home/user/bend-bootstrap/src/Solver/scripts/computehost.ts";
const [MODULE_PATH = "", ...STEPS] = process.argv.slice(2);
const session = getSession(new WebAssembly.Module(readFileSync(MODULE_PATH)));
const OLD = 0x102000n;
const MB = (x: bigint | number) => (Number(x) / 1048576).toFixed(1);
const regs = () => {
  session.save(8128);
  const v = new BigUint64Array(session.memory.buffer, 8128, 8);
  const [hp, lim, from, to, top, full, end] = v;
  return `hp ${MB(hp! - 0x2000n)} from ${MB(from!)} to ${MB(to!)} top ${MB(top!)} full ${MB(full!)} end ${MB(end!)} | old space ${MB(top! - OLD)} MiB`;
};
const lastNonZero = () => {
  const m = new BigUint64Array(session.memory.buffer);
  let i = m.length - 1;
  while (i > 0 && m[i] === 0n) i--;
  return MB(i * 8);
};
let host = getHost();
const turn = (label: string, bytes: Uint8Array) => {
  const t = performance.now();
  const replied = getReplied(host, session, bytes);
  host = replied.host;
  console.log(`${label}\t${(performance.now() - t).toFixed(0)} ms\treply ${replied.reply.length} b\t${regs()} | nonzero to ${lastNonZero()}`);
};
for (const step of STEPS) {
  const letter = step.slice(0, 1);
  const rest = step.slice(2);
  if (letter === "!") {
    session.save(8128);
    new BigUint64Array(session.memory.buffer, 8128, 8)[2] = OLD;
    session.load(8128);
    console.log("from := old");
    continue;
  }
  const arg = rest === "" ? new Uint8Array() : letter === "R" ? Buffer.from(rest) : readFileSync(rest);
  turn(step.slice(0, 30), Buffer.concat([Buffer.from(letter), arg]));
}
const t = performance.now();
const snap = getSnapshot(session);
console.log("snapshot", MB(snap.length), "MiB", (performance.now() - t).toFixed(0), "ms");
const t2 = performance.now();
const s2 = getSession(new WebAssembly.Module(readFileSync(MODULE_PATH)), snap);
console.log("restore", (performance.now() - t2).toFixed(0), "ms");
