// size-mem.ts COMMAND FILE..: the memory of front.wasm at the end, for each root (run it in the folder of the checkout)
import { readFileSync } from "node:fs";
const { getSources } = await import(`${process.cwd()}/src/Front/sources.ts`);
const { getLongBook } = await import(`${process.cwd()}/src/Front/short.ts`);
// OPEN=1: a law that no file of the root fills becomes a def that calls itself, so that the book of a part can be written. Diagnosis only
const close = (input: Buffer): Buffer => {
  const parts: Buffer[] = [];
  for (let at = 1; at < input.length; ) { const n = input.readUInt32LE(at); parts.push(input.subarray(at + 4, at + 4 + n)); at += 4 + n; }
  const files = new Map<string, string>();
  for (let i = 0; i < parts.length; i += 2) files.set(parts[i]!.toString(), parts[i + 1]!.toString());
  const filled = new Set<string>();
  const { posix } = require("node:path");
  for (const [p, s] of files) {
    const al = new Map([...s.matchAll(/^import (\S+) as (\w+)/gm)].map((m) => [m[2]!, posix.resolve(posix.dirname(p), m[1]!)]));
    for (const m of s.matchAll(/^def ([\w.]+)/gm)) { const [a, ...r] = m[1]!.split("."); if (al.has(a!)) filled.add(`${al.get(a!)}:${r.join(".")}`); filled.add(`${p}:${m[1]}`); }
  }
  let closed = 0; const names: string[] = [];
  const out: Buffer[] = [input.subarray(0, 1)];
  const put = (b: Buffer) => { const n = Buffer.alloc(4); n.writeUInt32LE(b.length); out.push(n, b); };
  for (const [p, s] of files) {
    const u = s.replace(/^law ([\w.]+):[^\n]*\n((?:(?:[ ]+[^\n]*)?\n)*?)(?=^\S|(?![\s\S]))/gm, (all, name, body) => {
      // the laws of Base with no body are foreign defs, which the front end knows
      if (p === "Base" || filled.has(`${p}:${name}`)) return all;
      closed++; names.push(`${p.split("/").slice(-3).join("/")}:${name}`);
      const lines = body.split("\n").map((l: string) => l.replace(/#.*$/, "").trimEnd()).filter((l: string) => l.trim() !== "");
      const ps: string[] = []; const ex: string[] = []; const rest: string[] = [];
      let into: string[] | undefined;
      for (const l of lines) {
        const m = /^  (for|exs) (.*)$/.exec(l);
        if (m) { into = m[1] === "for" ? ps : ex; into.push(m[2]!); }
        else if (/^    /.test(l) && into !== undefined && rest.length === 0) into[into.length - 1] += " " + l.trim();
        else { into = undefined; rest.push(l.trim()); }
      }
      const type = ex.reduceRight((b, e) => { const [x, ...t] = e.split(":"); return `Sigma<${t.join(":").trim()}, ${x!.replace(/^[+-]/, "")} => ${b}>`; }, rest.join(" "));
      const args = ps.map((q) => { const x = q.split(":")[0]!.trim(); return x[0] === "~" ? x : x.replace(/^[+-]/, ""); });
      return `def ${name}(${ps.join(", ")}) -> ${type}:\n  ${name}(${args.join(", ")})\n\n`;
    });
    put(Buffer.from(p)); put(Buffer.from(u));
  }
  console.log(`closed ${closed} open laws ${names.slice(0, Number(process.env.NAMES ?? 0)).join(" ")}`);
  return Buffer.concat(out);
};
const module = new WebAssembly.Module(readFileSync("bin/front.wasm"));
const [command, ...files] = process.argv.slice(2);
// WITH=a,b: these files go with each root, for templates that need a user ("no term was found for the type of ..~..")
const { writeFileSync, rmSync } = require("node:fs");
for (const root of files) {
  const file = process.env.WITH ? "src/zz_with.bend" : root;
  if (process.env.WITH) writeFileSync(file, `import Base\n${[root, ...process.env.WITH.split(",")].map((f, i) => `import ./${f.replace(/^src\//, "")} as Z${i}`).join("\n")}\n\ndef zz_with() -> Nat:\n  0n\n`);
  const { memory, alloc, run } = new WebAssembly.Instance(module, {}).exports as any;
  const input = process.env.OPEN === "1" ? close(getSources(command, file)) : getSources(command, file);
  const at = alloc(input.length) >>> 0;
  const first = memory.buffer.byteLength;
  new Uint8Array(memory.buffer).set(input, at);
  const t = performance.now();
  const code = run(at, input.length);
  const ms = Math.round(performance.now() - t);
  const view = new DataView(memory.buffer);
  const [from, size] = code === 0 ? [view.getUint32(0, true), view.getUint32(4, true)] : [0, 0];
  const text = Buffer.from(new Uint8Array(memory.buffer, from, Math.min(size, 200))).toString("latin1");
  const words = text.startsWith("Error") ? text.replace(/[^ -~]/g, ".") : "";
  console.log(`${root} ${command} code ${code} source ${input.length} compact ${size} memory ${memory.buffer.byteLength} (start ${first}) in ${ms} ms ${words}`);
}
rmSync("src/zz_with.bend", { force: true });
