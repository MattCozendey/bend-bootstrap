// child.ts MODULE BOOK: reads def indexes on stdin, one a line; answers "i byte ms"
import { readFileSync } from "node:fs";
import { getSession } from "/home/user/bend-bootstrap/src/Session/host.ts";
import { getHost, getReplied } from "/home/user/bend-bootstrap/src/Solver/scripts/computehost.ts";
const [m = "", b = ""] = process.argv.slice(2);
const s = getSession(new WebAssembly.Module(readFileSync(m)));
let h = getReplied(getHost(), s, Buffer.concat([Buffer.from("B"), readFileSync(b)])).host;
const w = (n: number) => [n >>> 24, (n >>> 16) & 255, (n >>> 8) & 255, n & 255];
console.log("ready");
for await (const line of console) {
  const i = Number(line), t = performance.now();
  try {
    const r = getReplied(h, s, Uint8Array.from([65, ...w(i), ...w(1)]));
    h = r.host; console.log(i, Buffer.from(r.reply).toString(), (performance.now() - t).toFixed(1));
  } catch (e) { console.log(i, "MEM", (performance.now() - t).toFixed(1)); process.exit(1); }
}
