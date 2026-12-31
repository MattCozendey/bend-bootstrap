// go.ts COUNT.wasm FIB.book: runs the module of count.bend on the bytes of a book
import { readFileSync } from "node:fs";
import { getSession, getTurn } from "../../src/Session/host.ts";
const [module, book] = process.argv.slice(2) as [string, string];
console.log(Buffer.from(getTurn(getSession(new WebAssembly.Module(readFileSync(module))), readFileSync(book))).toString("latin1"));
