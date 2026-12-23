// Times Bend's JS checker in two parts: the load (read and parse) and the check (book_valid),
// several times in one process, each on a fresh book. usage: bun jscheck.ts RUNS FILE...
import * as B from "/home/user/bend-bootstrap/bend/bend2/bend.ts";

const runs = Number(process.argv[2]);
for (const file of process.argv.slice(3)) {
  const loads: number[] = [];
  const checks: number[] = [];
  let defs = 0;
  for (let r = 0; r < runs; r++) {
    const book = B.book_nil();
    const t0 = performance.now();
    await B.book_load(book, file, "", new Map());
    const t1 = performance.now();
    B.book_valid(book, 0);
    const t2 = performance.now();
    loads.push(t1 - t0);
    checks.push(t2 - t1);
    defs = book.order.length;
  }
  const f = (xs: number[]) => xs.map((x) => (x / 1000).toFixed(3)).join(" ");
  console.log(`${file.split("/").slice(-2, -1)[0]}: ${defs} tlds\n  load  ${f(loads)}\n  check ${f(checks)}`);
}
