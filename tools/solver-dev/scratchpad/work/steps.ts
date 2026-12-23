// Drives the supersolver's session: keep a book, then a list of steps. A step is E:FILE (an
// edit), F:FILE (a suggestion for a hole) or C (ask all). usage: bun steps.ts MODULE BOOK STEP...
import { readFileSync, writeFileSync } from "node:fs";
import { getSession, getTurn } from "/home/user/bend-bootstrap/src/Session/host.ts";

const [modulePath = "", bookPath = "", ...steps] = process.argv.slice(2);
const command = (letter: string, bytes: Uint8Array): Uint8Array => {
  const out = new Uint8Array(bytes.length + 1);
  out[0] = letter.charCodeAt(0);
  out.set(bytes, 1);
  return out;
};
const text = (bytes: Uint8Array): string => Buffer.from(bytes).toString("utf8");
const session = getSession(new WebAssembly.Module(readFileSync(modulePath)));
console.log(`keep: ${text(getTurn(session, command("B", readFileSync(bookPath))))}`);
for (const step of steps) {
  const [letter = "", path = ""] = step.split(":");
  const bytes = command(letter, path === "" ? new Uint8Array() : readFileSync(path));
  const a = performance.now();
  const reply = text(getTurn(session, bytes));
  const ms = (performance.now() - a).toFixed(3).padStart(9);
  const name = path.split("/").pop()?.replace(/^hole\.|\.book$/g, "") ?? "";
  console.log(`${ms} ms  ${letter} ${name}: ${reply}`);
  if (letter === "F" && process.env.SAVE !== undefined) writeFileSync(`${process.env.SAVE}/${name}.reply`, reply);
}
