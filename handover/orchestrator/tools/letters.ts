import { readFileSync } from "node:fs";
for (const f of process.argv.slice(2)) {
  const names = readFileSync(f, "utf8").trim().split(/\s+/);
  const real = names.map((n) => n.replace(/__/g, "_").replace(/_([0-9a-f]{2})_/g, "x"));
  console.log(f.split("/").pop(), "defs", names.length, "escaped", names.reduce((a, n) => a + n.length, 0), "real", real.reduce((a, n) => a + n.length, 0));
}
