// compare.ts WORK: compares programs compiled to SPIR-V (run via src/Targets/Spirv/Model/host) against the same
// programs compiled to WASM (bin/seed.wasm, run via src/Compiler/tests/host.ts). Kind b test:
// compares our SPIR-V compiler and Rust Vulkan host against a real driver and the WASM target.
//
//   [SPV_ICD=driver.so] [SPV_DEVICE=name] [SPVHOST=bin] bun src/Targets/Spirv/tests/compare.ts WORK

// imports

import { existsSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { basename, join, resolve } from "node:path";
import { getArgs, getOutcome, REPO, run, runModule, SEED } from "../../../Shared/shared.ts";

// types

type Input = string | { readonly file: string; readonly bytes: Uint8Array };
type RunResult = { readonly kind: "result"; readonly bytes: Uint8Array } | { readonly kind: "other"; readonly detail: string };

// constants

const PROGS_DIR = join(REPO, "src", "Compiler", "tests", "progs");
const HOST_DIR = join(REPO, "src", "Targets", "Spirv", "Model", "host");
const HOST_BIN = join(HOST_DIR, "target", "release", process.platform === "win32" ? "spvhost.exe" : "spvhost");
const COMPILE_BEND = join(import.meta.dir, "compile.bend");

const EVERY: Input = { file: "every", bytes: Uint8Array.from({ length: 256 }, (_, b) => b) };
const LCG = Array.from({ length: 500 }).reduce<readonly number[]>(
  (xs) => [...xs, ((xs.at(-1) ?? 7) * 1103515245 + 12345) % 2147483648],
  [],
);
const RANDOM_500: Input = {
  file: "random500",
  bytes: Uint8Array.from(LCG, (x) => Math.floor(x / 65536) % 256),
};
const X_20000: Input = { file: "x20000", bytes: Buffer.from("x".repeat(20000)) };

const INPUTS: Readonly<Record<string, readonly Input[]>> = {
  echo: ["hello, world", "", EVERY],
  rev: ["hello", "", EVERY],
  inc: ["az", EVERY],
  sort: ["hello", "zyxwv", RANDOM_500],
  count: ["", "hello", RANDOM_500],
  adder: ["abc", ""],
  partial: ["abc"],
  quant: ["abc"],
  deep: ["hello", X_20000],
  big: ["x"],
  rwt: ["hello", ""],
};

// functions

const getResultLabel = (result: RunResult): string =>
  result.kind === "result" ? `result(${result.bytes.length} bytes)` : result.detail;

// side effects

const [workArg] = getArgs("WORK");
const work = resolve(workArg);
const at = (file: string) => join(work, file);
mkdirSync(work, { recursive: true });

const host = process.env.SPVHOST ?? HOST_BIN;
if (!existsSync(host)) {
  run({ cmd: ["cargo", "build", "--manifest-path", join(HOST_DIR, "Cargo.toml"), "--release", "--locked"] });
}
const extra = [
  ...(process.env.SPV_ICD ? ["--icd", process.env.SPV_ICD] : []),
  ...(process.env.SPV_DEVICE ? ["--device", process.env.SPV_DEVICE] : []),
];
const spirvCompiler = at("spirv-compile.wasm");
run({ cmd: [process.execPath, join(REPO, "tools", "compile.ts"), COMPILE_BEND, spirvCompiler] });

const progs = readdirSync(PROGS_DIR)
  .filter((file) => file.endsWith(".bend"))
  .toSorted()
  .map((file) => basename(file, ".bend"));
progs.forEach((name) => {
  run({
    cmd: [process.execPath, join(REPO, "tools", "compile.ts"), join(PROGS_DIR, `${name}.bend`), at(`${name}.book`)],
    env: { ...process.env, UNCHECKED: "1" },
  });
  runModule(SEED, at(`${name}.book`), at(`${name}.wasm`));
  runModule(spirvCompiler, at(`${name}.book`), at(`${name}.spirv`));
});

const cases = progs.flatMap((name) => (INPUTS[name] ?? [""]).map((input, index) => ({ name, input, index })));
const failures = cases.flatMap(({ name, input, index }) => {
  const inputFile = at(`${name}.${index}.in`);
  const wasmOut = at(`${name}.${index}.wasm.out`);
  writeFileSync(inputFile, typeof input === "string" ? Buffer.from(input) : input.bytes);
  const wasmOutcome = getOutcome(at(`${name}.wasm`), inputFile, wasmOut);
  const wasm: RunResult =
    wasmOutcome === "result" ? { kind: "result", bytes: readFileSync(wasmOut) } : { kind: "other", detail: wasmOutcome };
  const proc = Bun.spawnSync([host, ...extra, at(`${name}.spirv`), inputFile], { stdout: "pipe", stderr: "pipe" });
  const spirv: RunResult =
    proc.exitCode === 0
      ? { kind: "result", bytes: new Uint8Array(proc.stdout) }
      : proc.exitCode === 5
        ? { kind: "other", detail: "no_result" }
        : proc.exitCode === 4
          ? { kind: "other", detail: "out_of_memory" }
          : { kind: "other", detail: `exit ${proc.exitCode}: ${proc.stderr.toString().trim()}` };
  const isSame =
    wasm.kind === "result" && spirv.kind === "result"
      ? Buffer.from(wasm.bytes).equals(Buffer.from(spirv.bytes))
      : wasm.kind === "other" && spirv.kind === "other" && wasm.detail === spirv.detail;
  if (isSame) return [];
  const label = typeof input === "string" ? JSON.stringify(input) : input.file;
  return [`FAIL ${name}(${label}): wasm=${getResultLabel(wasm)} spirv=${getResultLabel(spirv)}`];
});

failures.forEach((line) => console.error(line));
console.log(`${cases.length} SPIR-V vs WASM cases; ${failures.length} failures`);
process.exit(failures.length === 0 ? 0 : 1);
