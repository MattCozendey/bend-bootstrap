// Saves the supersolver's session after "keep the book" and "ask all", then times a new
// session from that saved one, and an edit in it. usage: bun restore.ts MODULE BOOK EDIT.book
import { readFileSync } from "node:fs";
import { getSession, getSnapshot, getTurn } from "/home/user/bend-bootstrap/src/Session/host.ts";

const [modulePath = "", bookPath = "", editPath = ""] = process.argv.slice(2);
const command = (letter: string, bytes: Uint8Array): Uint8Array => {
  const out = new Uint8Array(bytes.length + 1);
  out[0] = letter.charCodeAt(0);
  out.set(bytes, 1);
  return out;
};
const text = (bytes: Uint8Array): string => Buffer.from(bytes).toString("latin1");
const module = new WebAssembly.Module(readFileSync(modulePath));
const first = getSession(module);
getTurn(first, command("B", readFileSync(bookPath)));
const all = text(getTurn(first, command("C", new Uint8Array())));
const a = performance.now();
const snapshot = getSnapshot(first);
const b = performance.now();
console.log(`${all.length} defs asked; the saved session has ${(snapshot.length / 1048576).toFixed(1)} MiB, saved in ${(b - a).toFixed(1)} ms`);
for (let run = 0; run < 3; run++) {
  const c = performance.now();
  const session = getSession(module, snapshot);
  const d = performance.now();
  const reply = text(getTurn(session, command("E", readFileSync(editPath))));
  const e = performance.now();
  console.log(`restore ${(d - c).toFixed(1)} ms; then an edit and its check: ${reply} in ${(e - d).toFixed(3)} ms`);
}
