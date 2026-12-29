// makes the front compiler of the copy TREE; the Lean step runs in the main repo, whose Lean files are the same
import { copyFileSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
const [tree, main, work] = process.argv.slice(2).map((x) => resolve(x)) as [string, string, string];
const { getSources } = await import(join(tree, "src/Front/sources.ts"));
const { getPart } = await import(join(tree, "src/Front/lower.ts"));
const { getLake, HOST, SEED, run, getFileHash } = await import(join(tree, "src/Shared/shared.ts"));
const at = (f: string) => join(work, f); mkdirSync(work, { recursive: true });
const time = (name: string, f: () => void) => { const t = performance.now(); f(); console.log(name, Math.round(performance.now() - t), "ms"); };
const source = join(tree, "src/front.bend");
writeFileSync(at("front.sources"), getSources("M", source));
time("book", () => run(getPart(source, at("front.bendtt"))));
process.chdir(main);
time("write", () => run({ ...getLake(["lean", "src/Book/scripts/Write.lean"], { BOOK: at("front.bendtt"), OUTPUT: at("front.book") }), cwd: main }));
time("seed compiles front", () => run({ cmd: [process.execPath, HOST, SEED, at("front.book"), at("front.wasm")], stdout: "ignore" }));
time("front compiles itself", () => run({ cmd: [process.execPath, HOST, at("front.wasm"), at("front.sources"), at("first.wasm")], stdout: "ignore" }));
console.log(readFileSync(at("front.wasm")).length, "bytes, valid:", WebAssembly.validate(readFileSync(at("front.wasm"))), WebAssembly.validate(readFileSync(at("first.wasm"))));
copyFileSync(at("front.wasm"), join(tree, "bin/front.wasm"));
