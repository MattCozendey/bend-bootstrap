// writes the book of the first request of C to OUT.book and its input to OUT.req. usage: bun dump.ts MODULE BOOK OUT
import { readFileSync, writeFileSync } from "node:fs";
import { getSession, getTurn } from "/home/user/bend-bootstrap/src/Session/host.ts";
const [modulePath = "", bookPath = "", out = ""] = process.argv.slice(2);
const session = getSession(new WebAssembly.Module(readFileSync(modulePath)));
getTurn(session, Buffer.concat([Buffer.from("B"), readFileSync(bookPath)]));
const request = getTurn(session, Buffer.from("C")).subarray(1);
const size = new DataView(request.buffer, request.byteOffset).getUint32(4);
writeFileSync(`${out}.book`, request.subarray(8, 8 + size));
writeFileSync(`${out}.req`, request.subarray(8 + size));
console.log(`book ${size} bytes, input ${request.length - 8 - size} bytes`);
