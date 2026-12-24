// timebc.ts BOOK RUNS MODULE...: the least and the median ms of B and of C for each module, in turn
import { readFileSync } from "node:fs";
import { getSession, getTurn } from "/home/user/bend-bootstrap/src/Session/host.ts";
const [book = "", runs = "5", ...modules] = process.argv.slice(2);
const data = Buffer.concat([Buffer.from("B"), readFileSync(book)]);
const times = new Map(modules.map((m) => [m, { b: [] as number[], c: [] as number[], top: 0, end: 0 }]));
for (let r = 0; r < Number(runs); r++)
  for (const m of modules) {
    const s = getSession(new WebAssembly.Module(readFileSync(m)));
    const t0 = performance.now();
    getTurn(s, data);
    const t1 = performance.now();
    getTurn(s, Buffer.from("C"));
    const t2 = performance.now();
    const rec = times.get(m)!;
    rec.b.push(t1 - t0);
    rec.c.push(t2 - t1);
    s.save(8128);
    const v = new BigUint64Array(s.memory.buffer, 8128, 8);
    rec.top = Number(v[4]) / 1048576;
    rec.end = Number(v[6]) / 1048576;
  }
const stat = (xs: number[]) => { const s = [...xs].sort((a, b) => a - b); return `min ${s[0]!.toFixed(0)} med ${s[s.length >> 1]!.toFixed(0)}`; };
for (const [m, { b, c, top, end }] of times) console.log(m.split("/").pop()!.padEnd(14), "B", stat(b), "| C", stat(c), "| B+C min", (Math.min(...b) + Math.min(...c)).toFixed(0), `| top ${top.toFixed(0)} end ${end.toFixed(0)} MiB`);
