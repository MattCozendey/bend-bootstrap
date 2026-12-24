// the time of C on a book, for each module in turn, ROUNDS rounds in one process: the least and the median.
// usage: bun bench.ts ROUNDS BOOK MODULE...
import { readFileSync } from "node:fs";
import { getSession, getTurn } from "/home/user/bend-bootstrap/src/Session/host.ts";
const W = "/tmp/claude-0/s/032191005486/scratchpad/work";
const [rounds = "5", book = "", ...modules] = process.argv.slice(2);
const command = (letter: string, bytes: Uint8Array): Uint8Array => Buffer.concat([Buffer.from(letter, "latin1"), bytes]);
const bytes = readFileSync(`${W}/${book}.book`);
const compiled = modules.map((name) => new WebAssembly.Module(readFileSync(`${W}/${name}.wasm`)));
const times: number[][] = modules.map(() => []);
for (let round = 0; round < Number(rounds); round++) {
  compiled.forEach((module, i) => {
    const session = getSession(module);
    getTurn(session, command("B", bytes));
    const start = performance.now();
    getTurn(session, command("C", new Uint8Array()));
    times[i]!.push(performance.now() - start);
  });
}
modules.forEach((name, i) => {
  const sorted = [...times[i]!].sort((a, b) => a - b);
  console.log(`${book}\t${name}\tmin ${sorted[0]!.toFixed(0)}\tmedian ${sorted[Math.floor(sorted.length / 2)]!.toFixed(0)}\t${times[i]!.map((t) => t.toFixed(0)).join(" ")}`);
});
