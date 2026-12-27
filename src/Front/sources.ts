// The source files of a program, as src/front.bend takes them (src/Front/Load/impl.bend says how): the entry
// first, each file once, and before each path and each text its size. A file that is missing is left out, and the
// front end refuses the import of it.

// imports

import { existsSync, readFileSync, realpathSync } from "node:fs";
import { basename, dirname, join, resolve } from "node:path";
import { REPO } from "../Shared/shared.ts";

// types

// the texts by the name that the front end knows them by: a full path, or BASE_NAME
type Sources = ReadonlyMap<string, Buffer>;

// constants

const BASE = realpathSync(join(REPO, "bend/bend2/base.bend"));
const BASE_NAME = "Base";
// what a module has in place of some defs of Base (src/Front/Host/impl.bend)
const HOST = join(REPO, "src/Front/Host/impl.bend");
const HOST_NAME = "Host";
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
  const files = command === "M" ? [...sources, [HOST_NAME, readFileSync(HOST)] as const] : [...sources];
  return Buffer.concat([Buffer.from(command), ...files.flatMap(([name, text]) => [getPart(Buffer.from(name)), getPart(text)])]);
};
