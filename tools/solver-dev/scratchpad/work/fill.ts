// Drives the supersolver's fill: keep a book, ask all, then ask a suggestion for each hole.
// usage: bun fill.ts MODULE BOOK NAMES_FILE HOLE_DIR
import { readFileSync } from "node:fs";
import { getSession, getTurn } from "/home/user/bend-bootstrap/src/Session/host.ts";

const [modulePath = "", bookPath = "", namesPath = "", dir = ""] = process.argv.slice(2);
const command = (letter: string, bytes: Uint8Array): Uint8Array => {
  const out = new Uint8Array(bytes.length + 1);
  out[0] = letter.charCodeAt(0);
  out.set(bytes, 1);
  return out;
};
const session = getSession(new WebAssembly.Module(readFileSync(modulePath)));
const text = (bytes: Uint8Array): string => Buffer.from(bytes).toString("utf8");
console.log(`keep: ${text(getTurn(session, command("B", readFileSync(bookPath))))}`);
const all = text(getTurn(session, command("C", new Uint8Array())));
console.log(`ask all: ${all}`);
const a = performance.now();
const every = text(getTurn(session, command("S", new Uint8Array())));
console.log(`fill every def from its type: ${every} in ${(performance.now() - a).toFixed(2)} ms`);
for (const name of readFileSync(namesPath, "utf8").split("\n").filter((n) => n !== "")) {
  const bytes = command("F", readFileSync(`${dir}/hole.${name}.book`));
  const b = performance.now();
  const reply = text(getTurn(session, bytes));
  console.log(`${(performance.now() - b).toFixed(3).padStart(8)} ms  ${name}: ${reply}`);
}
