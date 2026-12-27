// The source files of a program, as src/front.bend takes them (src/Front/Load/impl.bend says how): the entry
// first, each file once, and before each path and each text its size. A file that is missing is left out, and the
// front end refuses the import of it.

// imports

import { existsSync, readFileSync, realpathSync } from "node:fs";
import { basename, dirname, join, relative, resolve } from "node:path";
import { REPO } from "../Shared/shared.ts";

// types

// the texts by the name that the front end knows them by: a full path, or BASE_NAME
type Sources = ReadonlyMap<string, Buffer>;

// constants

const SRC = realpathSync(join(REPO, "src"));
const BASE = realpathSync(join(REPO, "bend/bend2/base.bend"));
const BASE_NAME = "Base";
// what a module has in place of some defs of Base: of IO, and of F32. Each program without F32 would pay for the second one
// with a fifth of its compile
const HOST = join(SRC, "Front/Host/impl.bend");
const HOST_F32 = join(SRC, "Front/Host/float.bend");
// a text that may use F32. Each def of Base that does has it in its name
const F32 = /f32/i;
const IMPORT = /^import\s+(\S+)/;
// the bytes of a size
const SIZE_BYTES = 4;

// functions

// the names after import at the head of the text
const getImports = (text: string): readonly string[] => {
  const lines = text.split("\n").map((line) => line.trim()).filter((line) => line !== "" && !line.startsWith("#"));
  const end = lines.findIndex((line) => !IMPORT.test(line));
  return lines.slice(0, end < 0 ? lines.length : end).map((line) => IMPORT.exec(line)?.[1] ?? "");
};

// found, with the file at path and all that it imports
const addSource = (found: Sources, path: string): Sources => {
  const name = path === BASE ? BASE_NAME : path;
  if (found.has(name) || !existsSync(path)) return found;
  // two names of one file would be two modules
  if (realpathSync(path) !== path) throw Error(`${path} is a link: import the file itself`);
  const text = readFileSync(path, "utf8");
  return getImports(text)
    .map((to) => (to === BASE_NAME ? BASE : resolve(dirname(path), to)))
    .reduce(addSource, new Map([...found, [name, Buffer.from(text)]]));
};

// what a module of the program has besides them: the host files and what they import, by their paths from src/
const getHostSources = (program: Sources): Sources => {
  const hasF32 = [...program].some(([name, text]) => name !== BASE_NAME && F32.test(text.toString()));
  const found = (hasF32 ? [HOST, HOST_F32] : [HOST]).reduce(addSource, new Map<string, Buffer>());
  return new Map([...found].filter(([name]) => name !== BASE_NAME).map(([name, text]) => [relative(SRC, name), text]));
};

const getPart = (bytes: Buffer): Buffer => {
  const size = Buffer.alloc(SIZE_BYTES);
  size.writeUInt32LE(bytes.length);
  return Buffer.concat([size, bytes]);
};

// the bytes of the program whose entry is the file, after the command of src/front.bend
export const getSources = (command: "M" | "B", file: string): Buffer => {
  const entry = realpathSync(file);
  const sources = addSource(new Map(), entry);
  const laws = join(dirname(entry), "LAWS.bend");
  // the rule of bend for a proof beside its laws
  if (basename(entry) === "PROOF.bend" && existsSync(laws) && !sources.has(laws)) throw Error("PROOF.bend must import ./LAWS.bend");
  const files = command === "M" ? [...sources, ...getHostSources(sources)] : [...sources];
  return Buffer.concat([Buffer.from(command), ...files.flatMap(([name, text]) => [getPart(Buffer.from(name)), getPart(text)])]);
};
