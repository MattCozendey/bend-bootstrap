// run.ts MODULE: runs the module of a program whose main is an IO (tools/compile.ts makes it), and exits with the code of the
// program. The module has no code of an effect: it stops at a request for one, whose bytes src/Front/Host/impl.bend
// describes, and goes on with the answer. The effects are those of EFFECTS.

// imports

import { readFileSync, writeFileSync } from "node:fs";
import { getSession, getStop } from "../src/Session/host.ts";
import { getArgs } from "../src/Shared/shared.ts";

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

// runs the program up to its end: the bytes of that. A loop, since a program may make requests without end
const getEnd = (module: WebAssembly.Module): Uint8Array => {
  const session = getSession(module);
  for (let answer: Uint8Array = NONE; ; ) {
    const { isEnd, bytes } = getStop(session, answer);
    if (isEnd) return bytes;
    answer = getAnswer(bytes);
  }
};

// side effects

const [file] = getArgs("MODULE");
const [first = "", ...message] = getParts(getEnd(new WebAssembly.Module(readFileSync(file))));
const code = getNumber(first);
if (message.length > 0) writeFileSync(STDERR, `${getString(message)[0]}\n`);
if (code > MOST_CODE) writeFileSync(STDERR, `the exit code must be in 0..${MOST_CODE}\n`);
process.exit(code > MOST_CODE ? 1 : code);
