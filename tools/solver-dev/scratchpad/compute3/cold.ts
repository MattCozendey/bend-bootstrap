// cold "keep the book, ask all": the time of B and of C. usage: bun cold.ts p1|p2 MODULE BOOK
import { readFileSync } from "node:fs";
import { getSession, getTurn } from "/home/user/bend-bootstrap/src/Session/host.ts";
import * as p2 from "/home/user/bend-bootstrap/src/Solver/scripts/computehost.ts";
import * as p1 from "./p1/computehost.ts";
const [mode = "", modulePath = "", bookPath = ""] = process.argv.slice(2);
const t0 = performance.now();
const session = getSession(new WebAssembly.Module(readFileSync(modulePath)));
let host1 = mode === "p1" ? p1.getHost() : undefined;
let host2 = mode === "p2" ? p2.getHost() : undefined;
const send = (letter: string, path: string): number => {
  const input = Buffer.concat([Buffer.from(letter, "latin1"), path === "" ? new Uint8Array() : readFileSync(path)]);
  const start = performance.now();
  if (host1 !== undefined) {
    const r = p1.getReplied(p1.getKept(host1, letter, path), session, input);
    host1 = r.host;
    if (letter === "C" && Buffer.from(r.reply).toString("latin1").replaceAll("1", "") !== "") throw new Error("not all 1");
  } else {
    const r = p2.getReplied(host2, session, input);
    host2 = r.host;
    if (letter === "C" && Buffer.from(r.reply).toString("latin1").replaceAll("1", "") !== "") throw new Error("not all 1");
  }
  return performance.now() - start;
};
const b = send("B", bookPath);
const c = send("C", "");
console.log(`${mode} ${bookPath.split("/").pop()}: B ${b.toFixed(0)} ms, C ${c.toFixed(0)} ms, B+C ${(b + c).toFixed(0)} ms, with the start of the module ${(performance.now() - t0).toFixed(0)} ms`);
process.exit(0);
