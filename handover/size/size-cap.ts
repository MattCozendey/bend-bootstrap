// size-cap.ts ROOT..: how much memory front.wasm NEEDS for a root (command U): the smallest maximum of its memory with which it still ends, by halving.
// The size at the end says only what it took. CAPS=a,b,c (MiB): only these. OPEN=1 as in size-mem.ts
import { readFileSync } from "node:fs";
const { getSources } = await import(`${process.cwd()}/src/Front/sources.ts`);
const wasm = readFileSync("bin/front.wasm");
const leb = (n: number): number[] => (n < 128 ? [n] : [(n & 127) | 128, ...leb(n >>> 7)]);
const read = (at: number): [number, number] => { let [v, s, b] = [0, 1, 0]; do { b = wasm[at++]!; v += (b & 127) * s; s *= 128; } while (b & 128); return [v, at]; };
// the module with this maximum of pages for its first memory
const cap = (pages: number): Uint8Array => {
  for (let at = 8; at < wasm.length; ) {
    const id = wasm[at]!; const [size, body] = read(at + 1);
    if (id === 5) {
      let [count, p] = read(body); const out: number[] = [...leb(count)];
      for (let i = 0; i < count; i++) {
        const flag = wasm[p++]!; let min: number; [min, p] = read(p); let max = 65536; if (flag & 1) [max, p] = read(p);
        out.push(flag | 1, ...leb(min), ...leb(i === 0 ? Math.min(max, pages) : max));
      }
      return Buffer.concat([wasm.subarray(0, at + 1), Buffer.from([...leb(out.length), ...out]), wasm.subarray(body + size)]);
    }
    at = body + size;
  }
  throw Error("no memory section");
};
const tryIt = (input: Uint8Array, mib: number): string => {
  const { memory, alloc, run } = new WebAssembly.Instance(new WebAssembly.Module(cap(mib * 16)), {}).exports as any;
  const t = performance.now(); const at = alloc(input.length) >>> 0;
  if (at === 0xffffffff) return "no room for the input";
  new Uint8Array(memory.buffer).set(input, at);
  let code = -1; try { code = run(at, input.length); } catch (e) { return `trap ${String(e).slice(0, 60)}`; }
  const v = new DataView(memory.buffer);
  const said = code === 0 ? Buffer.from(new Uint8Array(memory.buffer, v.getUint32(0, true), Math.min(60, v.getUint32(4, true)))).toString("latin1").replace(/[^ -~]/g, ".") : "";
  return `${code === 0 ? "ends" : `code ${code}`} compact ${code === 0 ? v.getUint32(4, true) : 0} memory ${Math.round(memory.buffer.byteLength / 2 ** 20)} MiB in ${Math.round(performance.now() - t)} ms${said.startsWith("Error") ? ` ${said}` : ""}`;
};
for (const file of process.argv.slice(2)) {
  const input = getSources("U", file);
  console.log(`${file} source ${input.length}`);
  if (process.env.CAPS) { for (const c of process.env.CAPS.split(",")) console.log(`  max ${c} MiB: ${tryIt(input, Number(c))}`); continue; }
  let [lo, hi] = [0, Number(process.env.TOP ?? 1024)];
  while (hi - lo > Math.max(2, hi / 40)) { const mid = Math.round((lo + hi) / 2); const said = tryIt(input, mid); if (said.startsWith("ends")) hi = mid; else lo = mid; if (process.env.SAY) console.log(`  max ${mid}: ${said}`); }
  console.log(`  NEEDS ${hi} MiB, ${(hi * 2 ** 20 / input.length).toFixed(1)} bytes for each byte of source: ${tryIt(input, hi)}`);
}
