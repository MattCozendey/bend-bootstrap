// wishes.ts KIND..: dispatches (stops) of variants with the module coming at a given dispatch, --turns 2000. Host: host_ready.patch, as .cache/lanes/spvdelay (env DELAY). From .cache/lanes
import { writeFileSync } from "node:fs"; import { basename, join } from "node:path"; import { LARGE, SMALL } from "./cases.ts";
const D = import.meta.dir, all: any = { ...SMALL, ...LARGE }, ks = process.argv.slice(2);
const run = async (n: string, k: string, delay: number, g: number, pages?: number) => { const c = all[n], i = `/tmp/w.${n}`; writeFileSync(i, c.input);
  const p = Bun.spawn(["timeout", "100", join(D, "spvdelay"), "--stats", "--turns", "2000", "--groups", `${g}`, ...(pages ? ["--max-pages", `${pages}`] : []), join(D, `${basename(c.file, ".bend")}.${k}.spirv`), i], { env: { ...process.env, DELAY: `${delay}` }, stdout: "pipe", stderr: "pipe" });
  const [o, e] = await Promise.all([new Response(p.stdout).bytes(), new Response(p.stderr).text()]); await p.exited; return `${Buffer.from(c.want).equals(Buffer.from(o)) ? "" : "WRONG "}${(e.match(/"turns":/g) ?? []).length} (${e.match(/"stops":(\d+)/)?.[1] ?? "-"})`; };
const rows: [string, number, number, number?][] = [...[177, 200].flatMap((m) => [8, 1000, 2000, 3000, 4000, 8000].map((d) => ["keep13", d, 8, m] as [string, number, number, number])), ...["work8", "work_even", "keep11", "bitonic12"].flatMap((n) => [8, 32].map((g) => [n, 8, g] as [string, number, number]))];
console.log("case, from, lanes, pages |", ks.join(" | "), "| one lane");
for (const [n, d, g, m] of rows) console.log(`${n} ${d} ${g} ${m ?? ""}`.padEnd(24), "|", (await Promise.all([...ks.map((k) => run(n, k, d, g, m)), run(n, ks[0]!, 8, 1, m)])).join(" | "));
