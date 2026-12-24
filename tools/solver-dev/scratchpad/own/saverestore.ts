// times getSnapshot and getSession of the repo's host after B and C, and an edit after the restore
import { readFileSync } from "node:fs";
import { getSession, getSnapshot, getTurn } from "/home/user/bend-bootstrap/src/Session/host.ts";
const [modulePath = "", bookPath = "", editPath = ""] = process.argv.slice(2);
const cmd = (letter: string, bytes: Uint8Array) => Buffer.concat([Buffer.from(letter), bytes]);
const module = new WebAssembly.Module(readFileSync(modulePath));
const first = getSession(module);
getTurn(first, cmd("B", readFileSync(bookPath)));
const all = getTurn(first, cmd("C", new Uint8Array()));
const a = performance.now();
const snapshot = getSnapshot(first);
const b = performance.now();
const saves = [b - a];
for (let i = 0; i < 4; i++) { const t = performance.now(); getSnapshot(first); saves.push(performance.now() - t); }
console.log(`${all.length} defs; instance ${(first.memory.buffer.byteLength / 1048576).toFixed(1)} MiB; saved ${(snapshot.length / 1048576).toFixed(1)} MiB; save ms: ${saves.map((x) => x.toFixed(1)).join(" ")}`);
const out: string[] = [];
for (let run = 0; run < 5; run++) {
  const c = performance.now();
  const session = getSession(module, snapshot);
  const d = performance.now();
  const reply = Buffer.from(getTurn(session, cmd("E", readFileSync(editPath)))).toString("latin1");
  const e = performance.now();
  out.push(`${(d - c).toFixed(1)}+${(e - d).toFixed(1)}(${reply.length} b)`);
}
console.log(`restore ms + first edit ms: ${out.join(" ")}`);
