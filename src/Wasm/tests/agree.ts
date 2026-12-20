// agree.ts WORK: tests of kind a (bend2 skill) of the model's Host section (Wasm.run of
// src/Wasm/impl.bend, AGENTS.md 3.9.1.3.3): on each case, the model, run by the Lean interpreter
// (src/Wasm/scripts/Host.lean), and a real host, src/Compiler/tests/host.ts in bun's engine, give
// the same outcome. A law cannot state it: the real host is not Bend. The cases are the paths of
// host/cases.wasm and the modules host/init.wasm and host/nomemory.wasm, whose outcomes are also
// fixed here, and a few compiled programs, which the compiler's own code compiles in the Lean
// interpreter, all on an engine that grants each grow within 2^16 pages and each call, and accepts
// each module, as bun does on these. Bun never refuses a grow, so on engines that refuse some (fewer
// pages, answers that refuse a grow or a call, or a refused module: AGENTS.md 3.9.1.2), the model
// alone runs paths of host/cases.wasm and a compiled program, and must give the outcome that the
// spec gives on that engine, fixed here. WORK is a folder for what the tests write.
//
//   bun src/Wasm/tests/agree.ts WORK

// imports

import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { getArgs, getBend, getLake, REPO, run } from "../../Shared/shared.ts";

// types

// a case: a module (a .wasm file, or a program to compile) and an input; for a case of a module of
// host/ or of the model alone, the outcome that it must give; and for a case of the model alone,
// its engine (Wasm.Engine): its pages, its answers to grows ('0' refuses a grow, '1' grants it;
// past them, it grants each), whether it accepts the module (by default it does), and its answers
// to calls (by default none)
type Case = {
  readonly name: string;
  readonly module: { readonly wasm: string } | { readonly program: string };
  readonly input: string;
  readonly want?: string;
  readonly engine?: {
    readonly pages: number;
    readonly grows: string;
    readonly accepts?: boolean;
    readonly calls?: readonly number[];
  };
};

// constants

const HERE = import.meta.dir;
const HOST = join(REPO, "src/Compiler/tests/host.ts");
const CASES = join(HERE, "host", "cases.wasm");
const INIT = join(HERE, "host", "init.wasm");
const NOMEMORY = join(HERE, "host", "nomemory.wasm");

// the paths of host/cases.wasm, picked by the input's first byte (alloc's, by its length), and of
// host/init.wasm and host/nomemory.wasm, and what they give: an outcome is its name
// (Wasm.Outcome), with a result's bytes in hex
const HOSTED: readonly Case[] = [
  { name: "e", input: "ehello", want: `result ${Buffer.from("ehello").toString("hex")}` },
  { name: "o", input: "o", want: "out_of_memory" },
  { name: "n", input: "n", want: "no_result" },
  { name: "x", input: "x", want: "trap" },
  { name: "r", input: "r", want: "trap" },
  { name: "w", input: "w", want: "trap" },
  { name: "t", input: "t", want: "trap" },
  { name: "z", input: "z", want: "result " },
  { name: "m", input: "m\u0002", want: `result ${Buffer.from("3").toString("hex")}` },
  { name: "g", input: "g", want: `result ${Buffer.from("A").toString("hex")}` },
  { name: "h", input: "h", want: `result ${Buffer.from("B").toString("hex")}` },
  { name: "c", input: "c", want: `result ${Buffer.from("C").toString("hex")}` },
  { name: "big", input: "b".repeat(60001), want: "out_of_memory" },
  { name: "empty", input: "", want: "no_result" },
  { name: "alloc.trap", input: "aaa", want: "trap" },
  { name: "alloc.out", input: "aaaa", want: "trap" },
  { name: "init", input: "", want: "trap", wasm: INIT },
  { name: "nomemory", input: "", want: "trap", wasm: NOMEMORY },
].map(({ wasm = CASES, ...c }) => ({ ...c, module: { wasm } }));

// paths of host/cases.wasm, and a compiled program, on engines that refuse some grows or give fewer
// pages: the model alone
const ENGINES: readonly Case[] = [
  ...[
    // the first grow, refused, takes the answer; the second, past the answers, is granted
    { name: "g.0", input: "g", engine: { pages: 65536, grows: "0" }, want: "B" },
    { name: "g.00", input: "g", engine: { pages: 65536, grows: "00" }, want: "A" },
    { name: "g.10", input: "g", engine: { pages: 65536, grows: "10" }, want: "A" },
    // a grow past the limit fails and takes no answer: the grow by 1 takes the refusal
    { name: "h.0", input: "h", engine: { pages: 65536, grows: "0" }, want: "A" },
    { name: "m.0", input: "m\u0002", engine: { pages: 65536, grows: "0" }, want: "1" },
    // a grow past the engine's pages fails; one within them is granted
    { name: "m.p2", input: "m\u0002", engine: { pages: 2, grows: "" }, want: "1" },
    { name: "m.p3", input: "m\u0002", engine: { pages: 3, grows: "" }, want: "3" },
    // a call's answer is the most frames that the stack may hold after it: answers equal to the
    // frames after alloc's invocation (1), run's (1), and run's two nested calls (2, 3) grant each
    { name: "c.123", input: "c", engine: { pages: 65536, grows: "", calls: [1, 1, 2, 3] }, want: "C" },
  ].map((c) => ({
    ...c,
    module: { wasm: CASES },
    want: `result ${Buffer.from(c.want).toString("hex")}`,
  })),
  // fewer pages than the memory's minimum: the module has no instance
  {
    name: "e.p0",
    module: { wasm: CASES },
    input: "ehello",
    engine: { pages: 0, grows: "" },
    want: "out_of_memory",
  },
  // the engine refuses the module, as the spec lets it (Implementation Limitations)
  {
    name: "e.refused",
    module: { wasm: CASES },
    input: "ehello",
    engine: { pages: 65536, grows: "", accepts: false },
    want: "refused",
  },
  // the engine refuses a call, as the spec lets it: the invocation of alloc (answer 0), the call of
  // run's outer function (it would make 2 frames, past the answer 1), or the call of its inner one
  // (3 frames, past 2)
  ...[
    { name: "e.c0", input: "ehello", calls: [0] },
    { name: "c.111", input: "c", calls: [1, 1, 1] },
    { name: "c.122", input: "c", calls: [1, 1, 2, 2] },
  ].map(({ calls, ...c }) => ({
    ...c,
    module: { wasm: CASES },
    engine: { pages: 65536, grows: "", calls },
    want: "out_of_stack",
  })),
  // alloc grows the memory for the input, and the engine refuses, as the spec lets it
  // (memory.grow-fail): alloc gives -1
  {
    name: "echo.g0",
    module: { program: "echo" },
    input: "x".repeat(65536),
    engine: { pages: 65536, grows: "0" },
    want: "out_of_memory",
  },
];

// compiled programs (src/Compiler/tests/progs) on inputs that the Lean interpreter runs in seconds
const COMPILED: readonly Case[] = [
  ["echo", "hi"],
  ["echo", ""],
  ["rev", "hello"],
  ["inc", "az"],
  ["rwt", "hello"],
  ["big", "x"],
].map(([program = "", input = ""], k) => ({ name: `${program}.${k}`, module: { program }, input }));

// functions

// the outcome that bun's host.ts gives, as Host.lean writes the model's: it prints result,
// out_of_memory or no_result, and anything else (another status, or an error) is a trap
const getRealOutcome = (wasm: string, input: string, output: string): string => {
  const said = Bun.spawnSync({ cmd: [process.execPath, HOST, wasm, input, output] })
    .stdout.toString()
    .trim();
  if (said === "result") return `result ${readFileSync(output).toString("hex")}`;
  return said === "out_of_memory" || said === "no_result" ? said : "trap";
};

// the outcome that Host.lean wrote: its name, and a result's bytes in hex
const getModelOutcome = (file: string): string => {
  const [name = "", bytes = ""] = readFileSync(file, "utf8").split("\n");
  return name === "result" ? `result ${bytes}` : name;
};

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
const at = (file: string) => join(work, file);
mkdirSync(work, { recursive: true });

run(getBend(join(REPO, "src/main.bend"), at("main.bendtt")));
const cases = [...HOSTED, ...COMPILED, ...ENGINES];
const programs = [
  ...new Set(cases.flatMap((c) => ("program" in c.module ? [c.module.program] : []))),
];
programs.forEach((p) =>
  run(getBend(join(REPO, "src/Compiler/tests/progs", `${p}.bend`), at(`${p}.bendtt`))),
);
writeFileSync(
  at("write.jobs"),
  programs.map((p) => `${at(`${p}.bendtt`)}\t${at(`${p}.book`)}\n`).join(""),
);
run({
  ...getLake(["lean", "src/Book/scripts/Write.lean"], { JOBS: at("write.jobs") }),
  stdout: "ignore",
});

cases.forEach((c) => writeFileSync(at(`${c.name}.in`), c.input));
writeFileSync(
  at("host.jobs"),
  cases
    .map((c) => {
      const module = "wasm" in c.module ? c.module.wasm : at(`${c.module.program}.book`);
      const engine =
        c.engine === undefined
          ? ""
          : `\t${c.engine.pages}\t${c.engine.grows}\t${c.engine.accepts === false ? 0 : 1}` +
            `\t${(c.engine.calls ?? []).join(",")}`;
      return `${module}\t${at(`${c.name}.in`)}\t${at(`${c.name}.model`)}${engine}\n`;
    })
    .join(""),
);
run(
  getLake(["lean", "src/Wasm/scripts/Host.lean"], {
    BOOK: at("main.bendtt"),
    JOBS: at("host.jobs"),
  }),
);

const failures = cases.filter((c) => {
  const wasm = "wasm" in c.module ? c.module.wasm : at(`${c.name}.model.wasm`);
  const model = getModelOutcome(at(`${c.name}.model`));
  const want = c.want === undefined ? "" : `, want ${c.want}`;
  if (c.engine !== undefined) {
    const ok = model === c.want;
    const { pages, grows, accepts = true, calls = [] } = c.engine;
    console.log(
      `${ok ? "ok  " : "FAIL"} ${c.name}: model ${model}${want} (${pages} pages, answers ` +
        `"${grows}", ${accepts ? "accepts" : "refuses"}, calls [${calls.join(", ")}])`,
    );
    return !ok;
  }
  const real = getRealOutcome(wasm, at(`${c.name}.in`), at(`${c.name}.bun`));
  const ok = model === real && (c.want === undefined || model === c.want);
  console.log(`${ok ? "ok  " : "FAIL"} ${c.name}: model ${model}, bun ${real}${want}`);
  return !ok;
});
console.log(`${failures.length} failed`);
if (failures.length > 0) process.exit(1);
