// raw session: sends B then C, answering each "!" request with the given answer string ("" = none)
import { readFileSync } from "node:fs";
import { getSession, getTurn } from "/home/user/bend-bootstrap/src/Session/host.ts";
const [modulePath = "", bookPath = "", answer = ""] = process.argv.slice(2);
const text = (bytes: Uint8Array): string => Buffer.from(bytes).toString("latin1");
const session = getSession(new WebAssembly.Module(readFileSync(modulePath)));
const send = (input: Uint8Array): string => {
  const t0 = performance.now();
  let out = text(getTurn(session, input));
  while (out.startsWith("!")) {
    console.log(`request ${out.length} bytes after ${(performance.now() - t0).toFixed(0)} ms: ${JSON.stringify(out.slice(0, 300))}`);
    const n = out.split("\n").length / 3;
    out = text(getTurn(session, Buffer.from(answer.repeat(Math.floor(n)), "latin1")));
  }
  console.log(`${(performance.now() - t0).toFixed(0)} ms`);
  return out;
};
console.log(send(Buffer.concat([Buffer.from("B"), readFileSync(bookPath)])));
const c = send(Buffer.from("C"));
console.log(c.length, [...new Set(c)].map((b) => `${b}:${c.split(b).length - 1}`).join(","));
