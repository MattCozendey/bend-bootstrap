// causes.ts KIND BOOK: the wasm steps of the compiler v/KIND.wasm for BOOK.book and their causes, to causes/KIND.BOOK.json; slow, so run it once for each
// causes.ts A B BOOK [N]: compares two of these. From .cache/lanes
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { getWorker } from "../../src/Compiler/bench/causes.ts";
const args = process.argv.slice(2); mkdirSync("causes", { recursive: true });
const M = (k: number) => (k / 1e6).toFixed(1);
if (args.length === 2) {
  const [kind, book] = args as [string, string];
  const r = getWorker(new Uint8Array(readFileSync(`v/${kind}.wasm`)), ({ name }) => name)(new Uint8Array(readFileSync(`${book}.book`)))!;
  writeFileSync(`causes/${kind}.${book}.json`, JSON.stringify({ all: r.work.all, bytes: r.output.length, by: [...(r.work.causes as Iterable<[string, number]>)] }));
  console.log(`${kind} ${book}: ${M(r.work.all)} M steps, ${r.output.length} bytes`);
} else {
  const [a, b, book, n = "20"] = args as [string, string, string, string?];
  const [x, y] = [a, b].map((k) => { const r = JSON.parse(readFileSync(`causes/${k}.${book}.json`, "utf8")); return { all: r.all, by: new Map<string, number>(r.by) }; }) as [any, any];
  console.log(`${book}: ${a} ${M(x.all)} M, ${b} ${M(y.all)} M`);
  [...new Set([...x.by.keys(), ...y.by.keys()])].map((k: any) => [k, x.by.get(k) ?? 0, y.by.get(k) ?? 0]).toSorted((p: any, q: any) => Math.abs(q[2] - q[1]) - Math.abs(p[2] - p[1])).slice(0, Number(n)).forEach(([k, p, q]: any) => console.log(`  ${M(q - p).padStart(7)} (${M(p)} to ${M(q)}) ${k.slice(0, 80)}`));
}
