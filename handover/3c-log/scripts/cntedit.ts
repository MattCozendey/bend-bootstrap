// The exact steps of the WASM server for the first compile and for one edit of defs_1000. usage: bun cntedit.ts TREE
import { readFileSync } from "node:fs";
import { join, resolve } from "node:path";
const tree = resolve(process.argv[2] ?? ".");
const B = await import(join(tree, "src/Compiler/bench/programs.ts"));
const H = await import(join(tree, "src/Session/host.ts"));
const { getPieces } = await import(join(tree, "src/Targets/Wasm/host.ts"));
const { getCounted, getCounts } = await import(join(tree, "src/Compiler/bench/counters.ts"));
const file = B.getProgram("defs_1000");
B.writePrograms([join(tree, "src/server.bend"), file], false);
const seed = new WebAssembly.Module(readFileSync(join(tree, "bin/seed.wasm")));
const wasm = H.getTurn(H.getSession(seed), readFileSync(B.getWork("server.book")));
const counted = getCounted(wasm);
const instance = new WebAssembly.Instance(new WebAssembly.Module(counted.wasm), {});
const session = instance.exports;
const book = readFileSync(B.getWork("defs_1000.book"));
const getAll = () => getCounts(instance, counted).reduce((sum: number, n: number, k: number) => sum + n * counted.runs[k].all, 0);
const join2 = (...p: Uint8Array[]) => new Uint8Array(Buffer.concat(p));
const DEF = 13, BYTE = 6, OPEN = [21, 25, 28];
const TAKES = [0,0,0,0,1,0,1,0,2,0,0,0,2,4,1,1,2,3,1,2,3,2,3,3,3,1,1,1,3,0,3,0,3];
const TRUE = Uint8Array.of(1,0,5,0,...[..."eurT"].flatMap((c) => [BYTE, c.charCodeAt(0)]),27,0);
const ends = Array.from({ length: book.length / 2 }, (_, k) => 2 * k).filter((at) => book[at] === DEF);
const defs = ends.map((at, k) => [(ends[k - 1] ?? -2) + 4, at + 2] as const);
const getChanged = (def: Uint8Array) => {
  const tags = Array.from({ length: def.length / 2 - 2 }, (_, k) => def[2 * k] ?? 0);
  const end = tags.findLastIndex((t) => !OPEN.includes(t)) + 1;
  let start = end, items = 1;
  for (let k = end - 1; k >= 0 && items > 0; k--) { start = k; items += (TAKES[tags[k]!] ?? 0) - 1; }
  return join2(def.subarray(0, 2 * start), TRUE, def.subarray(2 * start, 2 * end), Uint8Array.of(24, 0), def.subarray(2 * end));
};
let state = getPieces(), last = 0;
const run = (what: string, command: string, data: Uint8Array) => {
  H.getTurn(session, join2(Buffer.from(command), data));
  const c = H.compile(session, state); state = c.pieces;
  const now = getAll(); console.log(what.padEnd(16), "steps", now - last, "bytes sent", c.size); last = now;
};
console.log("server module", wasm.length, "bytes; defs", defs.length);
run("first compile", "L", book);
for (const k of [0, 7919, 15838]) {
  const [a, b] = defs[k % defs.length]!; const def = book.subarray(a, b);
  const put = (d: Uint8Array) => join2(Uint8Array.of(11, 0), d, Uint8Array.of(12, 0));
  run(`edit of def ${k % defs.length}`, "U", put(getChanged(def))); run("  and back", "U", put(def));
}
