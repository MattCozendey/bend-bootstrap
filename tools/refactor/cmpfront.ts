// the old front compiler against the new one, on the same sources: are the outputs the same bytes, and how long (best of 3, by turns)
import { readFileSync } from "node:fs";
import { join, resolve } from "node:path";
const S = import.meta.dir, tree = join(S, "now");
const { getResult } = await import(join(tree, "src/Front/host.ts"));
const { getSources } = await import(join(tree, "src/Front/sources.ts"));
const mods = [join(S, "base/bin/front.wasm"), join(S, "now/bin/front.wasm")].map((f) => new WebAssembly.Module(readFileSync(f)));
for (const arg of process.argv.slice(2)) {
  const [cmd, file] = arg.split("=") as [string, string];
  const input = getSources(cmd, resolve(tree, file));
  const best = [Infinity, Infinity]; const out: Uint8Array[] = [];
  for (let i = 0; i < 3; i++) for (const k of [0, 1]) {
    const t = performance.now(); const r = getResult(mods[k], input); best[k] = Math.min(best[k]!, performance.now() - t);
    if ("refused" in r) { console.log(arg, k, "REFUSED", r.refused.slice(0, 200)); out[k] = new Uint8Array(); } else out[k] = r.bytes;
  }
  console.log(arg, out.map((o) => o.length).join(" > "), Buffer.compare(out[0]!, out[1]!) === 0 ? "SAME BYTES" : "DIFFERENT", best.map((b) => Math.round(b) + " ms").join(" > "));
}
