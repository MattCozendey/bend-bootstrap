// compares three sessions on the same commands: one that is never saved; one that collects (alloc(0)) before each
// edit; one that is saved small (alloc(0), bytes up to the register top) and restored before each edit
import { readFileSync, readdirSync } from "node:fs";
import { getSession, getSnapshot, type Session } from "/home/user/bend-bootstrap/src/Session/host.ts";
import { getHost, getReplied } from "/home/user/bend-bootstrap/src/Solver/scripts/computehost.ts";
const [MODULE_PATH = "", BOOK = "", EDITS = "", PREFIX = "", COUNT = "20"] = process.argv.slice(2);
const module = new WebAssembly.Module(readFileSync(MODULE_PATH));
const MB = (x: number) => (x / 1048576).toFixed(1);
const small = (s: Session): Uint8Array<ArrayBuffer> => {
  if (s.alloc(0) >>> 0 === 0xffffffff) throw Error("out of memory");
  s.save(8128);
  const view = new DataView(s.memory.buffer);
  const top = Number(view.getBigUint64(8128 + 32, true));
  const out = new Uint8Array(8 + top);
  new DataView(out.buffer).setBigUint64(0, BigInt(s.memory.buffer.byteLength / 65536), true);
  out.set(new Uint8Array(s.memory.buffer, 0, top), 8);
  return out;
};
const cmd = (letter: string, bytes: Uint8Array) => Buffer.concat([Buffer.from(letter), bytes]);
const edits = readdirSync(EDITS).filter((f) => f.startsWith(PREFIX) && f.endsWith(".book")).slice(0, Number(COUNT));
const commands = [cmd("B", readFileSync(BOOK)), cmd("C", new Uint8Array()), ...edits.map((f) => cmd("E", readFileSync(`${EDITS}/${f}`))), cmd("R", Buffer.from("zz")), cmd("C", new Uint8Array()), cmd("S", new Uint8Array())];
const run = (mode: number): string[] => {
  let session = getSession(module);
  let host = getHost();
  const sizes: number[] = [];
  const replies = commands.map((c, i) => {
    if (i >= 2 && mode === 1) session.alloc(0), session.alloc(0);
    if (i >= 2 && mode === 2) {
      const snap = small(session);
      sizes.push(snap.length);
      session = getSession(module, snap);
    }
    if (i >= 2 && mode === 3) {
      const snap = getSnapshot(session);
      sizes.push(snap.length);
      session = getSession(module, snap);
    }
    const replied = getReplied(host, session, c);
    host = replied.host;
    return Buffer.from(replied.reply).toString("latin1");
  });
  if (sizes.length > 0) console.log(`mode ${mode}: snapshots ${MB(Math.min(...sizes))} to ${MB(Math.max(...sizes))} MiB`);
  return replies;
};
const [plain, collected, restored, old] = [run(0), run(1), run(2), run(0)];
const same = (a: string[], b: string[]) => a.length === b.length && a.every((x, i) => x === b[i]);
console.log(`${commands.length} commands, replies of ${plain.reduce((n, r) => n + r.length, 0)} bytes; collected: ${same(plain, collected)}; saved small and restored: ${same(plain, restored)}; saved as before and restored: ${same(plain, old)}`);
