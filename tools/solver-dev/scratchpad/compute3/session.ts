// keeps BOOK, asks all, sends each edit of LIST as E, asks all. Prints one line a step, and on stderr the time of the edits
// and how many comparisons compiled code answered. usage: bun session.ts p1|p2 MODULE BOOK LIST
import { readFileSync } from "node:fs";
import { getSession, getTurn } from "/home/user/bend-bootstrap/src/Session/host.ts";
import * as p2 from "/home/user/bend-bootstrap/src/Solver/scripts/computehost.ts";
import * as p1 from "./p1/computehost.ts";
const [mode = "", modulePath = "", bookPath = "", listPath = ""] = process.argv.slice(2);
const text = (bytes: Uint8Array): string => Buffer.from(bytes).toString("latin1");
const counts = (reply: string): string => [...new Set(reply)].sort().map((b) => `${b}:${reply.split(b).length - 1}`).join(",");
const session = getSession(new WebAssembly.Module(readFileSync(modulePath)));
const stat = { requests: 0, books: 0, compiled: 0, none: 0, failed: 0 };
let host1 = p1.getHost();
let host2 = p2.getHost();
const send = (letter: string, path: string): string => {
  const input = Buffer.concat([Buffer.from(letter, "latin1"), path === "" ? new Uint8Array() : readFileSync(path)]);
  if (mode === "p1") host1 = p1.getKept(host1, letter, path);
  let output = getTurn(session, input);
  while (output[0] === 33) {
    stat.requests += 1;
    if (mode === "p1") {
      const request = text(output.subarray(1));
      const lines = request.split("\n").length;
      const answered = p1.getAnsweredFor(host1, request);
      host1 = answered.host;
      const r = answered.answers;
      stat.compiled += [...r].filter((c) => c === "1" || c === "0").length;
      stat.none += Math.floor(lines / 3) - [...r].filter((c) => c === "1" || c === "0").length;
      output = getTurn(session, Buffer.from(r, "latin1"));
    } else {
      const request = output.subarray(1);
      if (new DataView(request.buffer, request.byteOffset).getUint32(4) > 0) stat.books += 1;
      const responded = p2.getResponse(host2, request);
      host2 = responded.host;
      const r = text(responded.response);
      if (r.startsWith("1")) {
        stat.compiled += [...r.slice(1)].filter((c) => c === "1" || c === "0").length;
        stat.none += [...r.slice(1)].filter((c) => c === "?").length;
      } else stat.failed += 1;
      output = getTurn(session, responded.response);
    }
  }
  return text(output.subarray(1));
};
console.log("B", send("B", bookPath));
console.log("C", counts(send("C", "")));
const start = performance.now();
for (const path of readFileSync(listPath, "utf8").split("\n").filter((line) => line !== "")) {
  console.log("E", path.split("/").pop(), send("E", `${path}.book`));
}
const ms = (performance.now() - start).toFixed(0);
const all = send("C", "");
console.log("C", counts(all), Bun.hash(all).toString(16));
console.error(`edits: ${ms} ms; ${JSON.stringify(stat)}`);
process.exit(0);
