// run.ts MODULE: runs the module of a program whose main is an IO (tools/compile.ts makes it), and exits with the code of the
// program. The module has no code of an effect: it stops at a request for one, whose bytes src/Front/Host/impl.bend
// describes, and goes on with the answer. The effects are those of EFFECTS.

// imports

import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { getSession, getStop } from "../src/Session/host.ts";
import { getArgs, REPO } from "../src/Shared/shared.ts";

// types

// the code for the def of a name: from its arguments, as the parts of their bytes, to the bytes of the answer
type Effect = (args: readonly string[]) => Uint8Array;

// constants

// the bytes of a Unit, and the first input, which the program does not use
const NONE = new Uint8Array();
const [STDOUT, STDERR] = [1, 2];
const MOST_CODE = 255;
// a part of the bytes: a U32, or the end of a String. Only its last byte is less than 128
const PART = /[\x80-\xff]*[\x00-\x7f]/g;
const STRING_END = "\x80\x00";
const HOST_DIR = join(REPO, "src", "Targets", "Spirv", "Model", "host");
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

const getAnswer = (request: Uint8Array): Uint8Array => {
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
  if (!existsSync(bin)) {
    const built = Bun.spawnSync(["cargo", "build", "--manifest-path", join(HOST_DIR, "Cargo.toml"), "--release", "--locked"], {
      stdio: ["inherit", "inherit", "inherit"],
    });
    if (built.exitCode !== 0) throw Error("spvhost build failed");
  }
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

// side effects

const [file] = getArgs("MODULE");
const end = file.endsWith(".spirv") ? await getSpirvEnd(file) : getWasmEnd(new WebAssembly.Module(readFileSync(file)));
const [first = "", ...message] = getParts(end);
const code = getNumber(first);
if (message.length > 0) writeFileSync(STDERR, `${getString(message)[0]}\n`);
if (code > MOST_CODE) writeFileSync(STDERR, `the exit code must be in 0..${MOST_CODE}\n`);
process.exit(code > MOST_CODE ? 1 : code);
