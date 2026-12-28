// Run the Bend request on a separate book for measurement. The source file stays untouched.
// bun measure/suggest/offer.ts SUGGEST.wasm IN.book OUT.book [ROOT]

// imports

import { readFileSync, writeFileSync } from "node:fs";
import { getResult } from "../../src/Front/host.ts";

// functions

const getReply = (program: WebAssembly.Module, command: string, request: Buffer): Uint8Array => {
  const reply = getResult(program, Buffer.concat([Buffer.from(command), request]));
  if ("refused" in reply) throw Error(reply.refused);
  return reply.bytes;
};

// side effects

const [wasm = "", source = "", output = "", root = "main"] = process.argv.slice(2);
const program = new WebAssembly.Module(readFileSync(wasm));
const request = Buffer.concat([Buffer.from(root), Buffer.of(0), readFileSync(source)]);
process.stdout.write(getReply(program, "1", request));
writeFileSync(output, getReply(program, "0", request), { flag: "wx" });
