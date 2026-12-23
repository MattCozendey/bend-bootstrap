// the host's time limit: a book whose main does not end, then a book that answers. usage: COMPUTE_MS=300 bun limit.ts
import { readFileSync } from "node:fs";
import { getHost, getResponse } from "/home/user/bend-bootstrap/src/Solver/scripts/computehost.ts";
const D = "/tmp/claude-0/s/032191005486/scratchpad/compute3";
const request = (key: number, book: Uint8Array, input: Uint8Array): Uint8Array => {
  const head = new DataView(new ArrayBuffer(8));
  head.setUint32(0, key);
  head.setUint32(4, book.length);
  return Buffer.concat([new Uint8Array(head.buffer), book, input]);
};
const timed = (name: string, host: ReturnType<typeof getHost>, bytes: Uint8Array): ReturnType<typeof getHost> => {
  const start = performance.now();
  const r = getResponse(host, bytes);
  const text = Buffer.from(r.response).toString("latin1");
  console.log(`${name}: ${(performance.now() - start).toFixed(0)} ms, response ${text.length} bytes, starts ${JSON.stringify(text.slice(0, 6))}`);
  return r.host;
};
let host = getHost();
host = timed("a main that does not end", host, request(1, readFileSync(`${D}/loop.book`), Uint8Array.of(1, 2, 3)));
host = timed("no book of the number 7", host, request(7, new Uint8Array(), readFileSync(`${D}/p2.trees_400.req`)));
host = timed("the book of trees_400", host, request(2, readFileSync(`${D}/p2.trees_400.book`), readFileSync(`${D}/p2.trees_400.req`)));
host = timed("its input again, no book", host, request(2, new Uint8Array(), readFileSync(`${D}/p2.trees_400.req`)));
host = timed("bytes that are no book", host, request(3, Uint8Array.of(9, 9, 9), Uint8Array.of(1)));
process.exit(0);
