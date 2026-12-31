// run.ts MODULE: runs the module of a program whose main is an IO (tools/compile.ts makes it), and exits with the code of the
// program. The module has no code of an effect: it stops at a request for one, whose bytes src/Front/Host/impl.bend
// describes, and goes on with the answer. The effects are those of EFFECTS.
//
// A MODULE with a name that ends in .pair runs as a pair (src/Targets/Pair/Model/raw.ts): its main on WASM, and its helper on
// SPIR-V, or on WASM too with HELPER=wasm. SPV_DEVICE is a part of the name of the device. When the file has no helper, or this
// machine cannot run it, the ordinary module of the file runs, and a line on the standard error says so.

// imports

import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { getSession, getStop } from "../src/Session/host.ts";
import { getArgs, REPO } from "../src/Shared/shared.ts";
import { chooseAll } from "../src/Targets/Pair/Model/choice.ts";
import type { Bytes, Machine } from "../src/Targets/Pair/Model/machine.ts";
import { getOutcome } from "../src/Targets/Pair/Model/raw.ts";
import { getSpirvMachine } from "../src/Targets/Spirv/Model/host.ts";
import { getWasmMachine } from "../src/Targets/Wasm/Model/host.ts";

// types

// the code for the def of a name: from its arguments, as the parts of their bytes, to the bytes of the answer
type Effect = (args: readonly string[]) => Bytes;

// constants

// the bytes of a Unit, and the first input, which the program does not use
const NONE = new Uint8Array();
const [STDOUT, STDERR] = [1, 2];
const MOST_CODE = 255;
// a part of the bytes: a U32, or the end of a String. Only its last byte is less than 128
const PART = /[\x80-\xff]*[\x00-\x7f]/g;
const STRING_END = "\x80\x00";
const HOST_DIR = join(REPO, "src", "Targets", "Spirv", "Model", "host");
const COORDINATOR = join(REPO, "bin/coordinator.wasm");
const HOST_BIN = join(HOST_DIR, "target", "release", process.platform === "win32" ? "spvhost.exe" : "spvhost");

// functions

const getParts = (bytes: Uint8Array): readonly string[] => Buffer.from(bytes).toString("latin1").match(PART) ?? [];

const getNumber = (part: string): number =>
  Array.from(part).reduceRight((number, char) => number * 128 + (char.charCodeAt(0) % 128), 0);

// the String at the start of the parts, and the parts after it. As in bend, a character that Unicode does not have is
// U+FFFD
const getString = (parts: readonly string[]): readonly [string, readonly string[]] => {
  const end = parts.indexOf(STRING_END);
  const codes = parts.slice(0, end).map(getNumber);
  const chars = codes.map((code) => (code > 0x10ffff || (code >= 0xd800 && code <= 0xdfff) ? "\ufffd" : String.fromCodePoint(code)));
  return [chars.join(""), parts.slice(end + 1)];
};

const EFFECTS: ReadonlyMap<string, Effect> = new Map([
  [
    "IO.print",
    (args) => {
      const [text] = getString(args);
      writeFileSync(STDOUT, `${text}\n`);
      return NONE;
    },
  ],
]);

const getAnswer = (request: Uint8Array): Bytes => {
  const [name, args] = getString(getParts(request));
  const effect = EFFECTS.get(name);
  if (effect === undefined) throw Error(`this host has no code for ${name}`);
  return effect(args);
};

// runs a WASM program up to its end: the bytes of that. A loop, since a program may make requests without end
const getWasmEnd = (module: WebAssembly.Module): Uint8Array => {
  const session = getSession(module);
  for (let answer: Uint8Array = NONE; ; ) {
    const { isEnd, bytes } = getStop(session, answer);
    if (isEnd) return bytes;
    answer = getAnswer(bytes);
  }
};

// the Rust host, and its library
const buildHost = (): void => {
  const { success } = Bun.spawnSync(["cargo", "build", "--manifest-path", join(HOST_DIR, "Cargo.toml"), "--release", "--locked"], {
    stdio: ["inherit", "inherit", "inherit"],
  });
  if (!success) throw Error("spvhost build failed");
};

// reads at least need bytes from reader after rem, returning the first need bytes and the remainder
const getBytes = async (
  reader: { readonly read: () => Promise<{ readonly value?: Uint8Array; readonly done: boolean }> },
  rem: Uint8Array,
  need: number,
): Promise<readonly [Uint8Array, Uint8Array]> => {
  if (rem.length >= need) return [rem.subarray(0, need), rem.subarray(need)];
  const { value, done } = await reader.read();
  if (done || value === undefined) throw Error("spvhost ended without a result");
  return getBytes(reader, Buffer.concat([rem, value]), need);
};

// runs a SPIR-V program through the pinned Rust host in --framed binary mode
const getSpirvEnd = async (file: string): Promise<Uint8Array> => {
  const bin = process.env.SPVHOST ?? HOST_BIN;
  if (!existsSync(bin)) buildHost();
  const extra = [
    ...(process.env.SPV_ICD ? ["--icd", process.env.SPV_ICD] : []),
    ...(process.env.SPV_DEVICE ? ["--device", process.env.SPV_DEVICE] : []),
  ];
  const child = Bun.spawn([bin, "--framed", ...extra, file], { stdin: "pipe", stdout: "pipe", stderr: "inherit" });
  const reader = child.stdout.getReader();
  for (let rem: Uint8Array = NONE; ; ) {
    const [head, afterHead] = await getBytes(reader, rem, 5);
    const tag = head[0];
    const size = new DataView(head.buffer, head.byteOffset + 1, 4).getUint32(0, true);
    const [body, afterBody] = await getBytes(reader, afterHead, size);
    if (tag === 2) {
      child.stdin.end();
      const code = await child.exited;
      if (code !== 0) throw Error(`spvhost exited with ${code}`);
      return body;
    }
    if (tag !== 3) throw Error(`unexpected spvhost frame tag ${tag}`);
    const answer = getAnswer(body);
    const prefix = new Uint8Array(4);
    new DataView(prefix.buffer).setUint32(0, answer.length, true);
    child.stdin.write(prefix);
    child.stdin.write(answer);
    await child.stdin.flush();
    rem = afterBody;
  }
};

// the machine of a SPIR-V program. When there is no library for it, it builds one first. undefined: that failed too
const trySpirvMachine = (program: Uint8Array, isMissing = false): Machine | undefined => {
  try {
    if (isMissing) buildHost();
    return getSpirvMachine(program, { device: process.env.SPV_DEVICE ?? "", maxPages: 0, lose: -1 });
  } catch {
    return isMissing ? undefined : trySpirvMachine(program, true);
  }
};

// the programs of a file, each after its size: 1, or 4 with a pair. undefined: the file is not whole
const getPrograms = (bytes: Buffer, programs: readonly Uint8Array[] = []): readonly Uint8Array[] | undefined => {
  if (bytes.length === 0) return programs.length === 1 || programs.length === 4 ? programs : undefined;
  const end = bytes.length < 4 ? Infinity : 4 + bytes.readUInt32LE(0);
  return end > bytes.length ? undefined : getPrograms(bytes.subarray(end), [...programs, bytes.subarray(4, end)]);
};

const getPairEnd = (file: string): Uint8Array => {
  const programs = getPrograms(readFileSync(file));
  if (programs === undefined) {
    console.error(`${file} is no whole file of a pair: make it again with tools/compile.ts`);
    return process.exit(1);
  }
  const [ordinary = NONE, main, wasm = NONE, spirv = NONE] = programs;
  const isReady = existsSync(COORDINATOR);
  // each machine loads its program on its own thread, so all of them start before one is needed
  const [coordinator, first] = main === undefined || !isReady ? [] : [readFileSync(COORDINATOR), main].map(getWasmMachine);
  const helper = main === undefined || !isReady ? undefined : process.env.HELPER === "wasm" ? getWasmMachine(wasm) : trySpirvMachine(spirv);
  if (coordinator === undefined || first === undefined || !helper?.isOpen()) {
    coordinator?.stop();
    first?.stop();
    const why =
      main === undefined
        ? "the program has no pair"
        : !isReady
          ? "there is no bin/coordinator.wasm (tools/selfhost.ts makes it)"
          : helper === undefined
            ? "there is no library for SPIR-V"
            : "no device runs the helper";
    console.error(`${why}, so the ordinary program runs`);
    return getWasmEnd(new WebAssembly.Module(ordinary));
  }
  const end = getOutcome({
    coordinator: () => coordinator,
    roles: [() => first, () => helper],
    ordinary: () => getWasmMachine(ordinary),
    input: NONE,
    ask: getAnswer,
    choose: chooseAll,
    onFall: (kind) => console.error(`the pair ended with ${kind}, so the ordinary program runs`),
  });
  if (end.kind !== "halt") throw Error(`the program ended with ${end.kind}`);
  return end.bytes;
};

// side effects

const [file] = getArgs("MODULE");
const end = file.endsWith(".spirv") ? await getSpirvEnd(file) : file.endsWith(".pair") ? getPairEnd(file) : getWasmEnd(new WebAssembly.Module(readFileSync(file)));
const [first = "", ...message] = getParts(end);
const code = getNumber(first);
if (message.length > 0) writeFileSync(STDERR, `${getString(message)[0]}\n`);
if (code > MOST_CODE) writeFileSync(STDERR, `the exit code must be in 0..${MOST_CODE}\n`);
process.exit(code > MOST_CODE ? 1 : code);
