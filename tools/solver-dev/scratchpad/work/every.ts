// Keeps a book, asks all, then asks the supersolver to fill every def from its type alone.
// usage: bun every.ts MODULE BOOK
import { readFileSync } from "node:fs";
import { getSession, getTurn } from "/home/user/bend-bootstrap/src/Session/host.ts";

const [modulePath = "", bookPath = ""] = process.argv.slice(2);
const command = (letter: string, bytes: Uint8Array): Uint8Array => {
  const out = new Uint8Array(bytes.length + 1);
  out[0] = letter.charCodeAt(0);
  out.set(bytes, 1);
  return out;
};
const text = (bytes: Uint8Array): string => Buffer.from(bytes).toString("latin1");
const count = (s: string, c: string): number => s.split(c).length - 1;
const session = getSession(new WebAssembly.Module(readFileSync(modulePath)));
getTurn(session, command("B", readFileSync(bookPath)));
const all = text(getTurn(session, command("C", new Uint8Array())));
const a = performance.now();
const every = text(getTurn(session, command("S", new Uint8Array())));
const b = performance.now();
console.log(`${all.length} defs, proven ${count(all, "1")}; filled from the type alone ${count(every, "1")}, refused ${count(every, "X")}, in part ${count(every, "P")}, stopped for work ${count(every, "W")}, nothing ${count(every, "?")}, in ${(b - a).toFixed(0)} ms`);
