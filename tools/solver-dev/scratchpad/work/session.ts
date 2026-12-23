// Drives the supersolver's session (src/supersolver.bend) on one book: keep it, ask of each def
// that it is proven, then send each edit and time its reply. usage:
//   bun session.ts MODULE BOOK EDIT.book...
import { readFileSync } from "node:fs";
import { getSession, getTurn } from "/home/user/bend-bootstrap/src/Session/host.ts";

const [modulePath = "", bookPath = "", ...edits] = process.argv.slice(2);
const command = (letter: string, bytes: Uint8Array): Uint8Array => {
  const out = new Uint8Array(bytes.length + 1);
  out[0] = letter.charCodeAt(0);
  out.set(bytes, 1);
  return out;
};
const text = (bytes: Uint8Array): string => Buffer.from(bytes).toString("latin1");
const t0 = performance.now();
const session = getSession(new WebAssembly.Module(readFileSync(modulePath)));
const t1 = performance.now();
const kept = text(getTurn(session, command("B", readFileSync(bookPath))));
const t2 = performance.now();
const all = text(getTurn(session, command("C", new Uint8Array())));
const t3 = performance.now();
const count = (s: string, c: string): number => s.split(c).length - 1;
console.log(`module ${(t1 - t0).toFixed(1)} ms; keep the book: ${kept} in ${(t2 - t1).toFixed(1)} ms`);
console.log(`ask all: ${all.length} defs, found ${count(all, "1")}, unknown ${count(all, "?")}, none ${count(all, "0")} in ${(t3 - t2).toFixed(1)} ms`);
const times: number[] = [];
const replies: string[] = [];
for (const edit of edits) {
  const bytes = command("E", readFileSync(edit));
  const a = performance.now();
  const reply = text(getTurn(session, bytes));
  times.push(performance.now() - a);
  replies.push(reply);
}
const traced = process.env.TRACE;
if (traced !== undefined) {
  const a = performance.now();
  const trace = text(getTurn(session, command("R", Buffer.from(traced, "latin1"))));
  console.log(`trace of ${traced} in ${(performance.now() - a).toFixed(3)} ms:\n${trace}`);
}
if (times.length > 0) {
  const sorted = [...times].sort((x, y) => x - y);
  const at = (q: number): number => sorted[Math.min(sorted.length - 1, Math.floor(q * sorted.length))] ?? 0;
  console.log(`${times.length} edits: replies ${replies.join("")}`);
  console.log(`edit and its check, ms: least ${at(0).toFixed(3)}, median ${at(0.5).toFixed(3)}, 95th ${at(0.95).toFixed(3)}, most ${at(1).toFixed(3)}, sum ${times.reduce((x, y) => x + y, 0).toFixed(2)}`);
}
