// as nbe/session.ts, with the host's part. usage: bun session.ts MODULE BOOK LIST   (OLD=1: a module of the old protocol)
import { readFileSync } from "node:fs";
import { getSession, getTurn } from "/home/user/bend-bootstrap/src/Session/host.ts";
import { getHost, getKept, getReplied, type Host } from "/home/user/bend-bootstrap/src/Solver/scripts/computehost.ts";
const [modulePath = "", bookPath = "", listPath = ""] = process.argv.slice(2);
const old = process.env["OLD"] === "1";
const text = (bytes: Uint8Array): string => Buffer.from(bytes).toString("latin1");
const counts = (reply: string): string => [...new Set(reply)].sort().map((b) => `${b}:${reply.split(b).length - 1}`).join(",");
const session = getSession(new WebAssembly.Module(readFileSync(modulePath)));
let host: Host = getHost();
const send = (letter: string, path: string): string => {
  const input = Buffer.concat([Buffer.from(letter, "latin1"), path === "" ? new Uint8Array() : readFileSync(path)]);
  if (old) return text(getTurn(session, input));
  const replied = getReplied(getKept(host, letter, path), session, input);
  host = replied.host;
  return text(replied.reply);
};
console.log("B", send("B", bookPath));
console.log("C", counts(send("C", "")));
const start = performance.now();
for (const path of readFileSync(listPath, "utf8").split("\n").filter((line) => line !== "")) {
  console.log("E", path.split("/").pop(), send("E", `${path}.book`));
}
console.error(`edits: ${(performance.now() - start).toFixed(0)} ms`);
const all = send("C", "");
console.log("C", counts(all), Bun.hash(all).toString(16));
