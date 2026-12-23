// The host's part of proofs by computation, for a session of src/supersolver.bend. When the
// session asks for comparisons (the byte "!", then three lines for each: the two sides and
// the type), the host makes a compute book from the text of the kept book, compiles it with
// the compiler module, runs all the comparisons in one run, and responds with a byte for
// each: 1 for equal, 0 for different, ? for no answer. The session then gives its reply.
//
// The text of a book is the file beside it, with .bendtt in the place of .book. With no such
// file, or with COMPUTE=0 in the environment, the host responds with no byte, and the
// session runs each comparison itself.
//
// No answer of this file is proven: computebook.ts and book.ts are TypeScript stand-ins for
// what the session is to write itself.

// Imports
import { existsSync, readFileSync } from "node:fs";
import { getTurn, type Session } from "../../Session/host.ts";
import { MAIN } from "../../Shared/shared.ts";
import { getBook } from "./book.ts";
import { type Compute, type Def, getCompute, getDefs, type Sides } from "./computebook.ts";

// Types
// what a compiled module exports to its host (src/Wasm/impl.bend, Host)
type Exports = {
  readonly memory: WebAssembly.Memory;
  readonly alloc: (size: number) => number;
  readonly run: (at: number, size: number) => number;
};
// a compute book and its compiled module
type Compiled = { readonly module: WebAssembly.Module; readonly compute: Compute };
// what the host keeps for a session: the compiler module, once it is loaded; the defs of the
// kept book, when the host has its text; and the last compute book, which stays until an edit
// changes a def that it was made from, or a comparison comes that it cannot run
export type Host = {
  readonly isOn: boolean;
  readonly compiler: WebAssembly.Module | undefined;
  readonly defs: readonly Def[] | undefined;
  readonly compiled: Compiled | undefined;
};
type Replied = { readonly reply: Uint8Array; readonly host: Host };

// Constants
// what alloc gives when the input does not fit
const NO_ROOM = 0xffffffff;
// the first byte of what a session gives when it asks its host for comparisons
const REQUEST = 33;
const NO_ANSWER = "?";

// Functions
// what the module gives on the input: its bytes, or undefined when it gives no result (it ran
// out of memory or of stack, or the evaluation gives none)
export const tryRun = (module: WebAssembly.Module, input: Uint8Array): Uint8Array | undefined => {
  try {
    const { memory, alloc, run } = new WebAssembly.Instance(module, {}).exports as Exports;
    const at = alloc(input.length) >>> 0;
    if (at === NO_ROOM) return undefined;
    new Uint8Array(memory.buffer).set(input, at);
    if (run(at, input.length) >>> 0 !== 0) return undefined;
    const view = new DataView(memory.buffer);
    return new Uint8Array(memory.buffer, view.getUint32(0, true), view.getUint32(4, true)).slice();
  } catch {
    return undefined;
  }
};

export const getHost = (): Host => ({
  isOn: process.env["COMPUTE"] !== "0",
  compiler: undefined,
  defs: undefined,
  compiled: undefined,
});

// the host after it saw the file of a command: B keeps the defs of a book, and E puts the
// first def of a book in the place of the def of its name, or as a new last def
export const getKept = (host: Host, letter: string, path: string): Host => {
  if (!host.isOn || (letter !== "B" && letter !== "E")) return host;
  const textPath = path.replace(/\.book$/u, ".bendtt");
  const read = textPath !== path && existsSync(textPath) ? getDefs(readFileSync(textPath, "utf8")) : undefined;
  if (letter === "B") return { ...host, defs: read, compiled: undefined };
  const [edit] = read ?? [];
  if (host.defs === undefined || edit === undefined) return { ...host, defs: undefined, compiled: undefined };
  const at = host.defs.findIndex((def) => def.name === edit.name);
  const compiled = host.compiled?.compute.reach.has(edit.name) === true ? undefined : host.compiled;
  return { ...host, defs: at < 0 ? [...host.defs, edit] : host.defs.with(at, edit), compiled };
};

// the compute book of the comparisons, compiled, or undefined when the compiler gives none
const tryCompiled = (compiler: WebAssembly.Module, defs: readonly Def[], laws: readonly Sides[]): Compiled | undefined => {
  try {
    const compute = getCompute(defs, laws);
    const bytes = tryRun(compiler, getBook(new TextEncoder().encode(compute.bendtt)));
    return bytes === undefined ? undefined : { module: new WebAssembly.Module(bytes), compute };
  } catch {
    return undefined;
  }
};

// the response to a request of comparisons, and the host after it
const getAnswered = (host: Host, request: string): { readonly answers: string; readonly host: Host } => {
  if (!host.isOn || host.defs === undefined) return { answers: "", host };
  const lines = request.split("\n");
  const laws = Array.from(
    { length: Math.floor(lines.length / 3) },
    (_, at): Sides => [lines[3 * at] ?? "", lines[3 * at + 1] ?? "", lines[3 * at + 2] ?? ""],
  );
  const compiler = host.compiler ?? new WebAssembly.Module(readFileSync(MAIN));
  const last = host.compiled;
  const compiled =
    last !== undefined && laws.every((sides) => typeof last.compute.getRequest(sides) !== "string")
      ? last
      : tryCompiled(compiler, host.defs, laws);
  const next = { ...host, compiler, compiled };
  if (compiled === undefined) return { answers: "", host: next };
  const asked = laws.map((sides) => {
    const request = compiled.compute.getRequest(sides);
    return typeof request === "string" ? undefined : request;
  });
  const output = tryRun(compiled.module, Uint8Array.from(asked.flatMap((bytes) => bytes ?? [])));
  // the module gives the answer of the last request first
  const given = [...Buffer.from(output ?? []).toString("latin1")].reverse();
  const places = asked.reduce<readonly number[]>(
    (made, bytes) => [...made, (made.at(-1) ?? -1) + (bytes === undefined ? 0 : 1)],
    [],
  );
  if (given.length !== (places.at(-1) ?? -1) + 1) return { answers: "", host: next };
  const answers = asked.map((bytes, at) => (bytes === undefined ? NO_ANSWER : (given[places[at] ?? 0] ?? NO_ANSWER)));
  return { answers: answers.join(""), host: next };
};

// the reply of the session to the input, after the host responded to each request that came
// before it, and the host after that
export const getReplied = (host: Host, session: Session, input: Uint8Array): Replied => {
  const output = getTurn(session, input);
  if (output[0] !== REQUEST) return { reply: output.subarray(1), host };
  const answered = getAnswered(host, Buffer.from(output.subarray(1)).toString("utf8"));
  return getReplied(answered.host, session, Buffer.from(answered.answers, "latin1"));
};
