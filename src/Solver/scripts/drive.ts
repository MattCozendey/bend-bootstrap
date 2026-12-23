// Drives the supersolver's session program (src/supersolver.bend) and times each reply.
//
//   bun src/Solver/scripts/drive.ts MODULE STEP...
//
// MODULE is the compiled session program. A step is a command letter of src/supersolver.bend,
// then ":" and what it takes: a file for B, E and F, a name for R, the work, ":" and a
// file for G, the first index, ":" and the number of defs for A, nothing for C and S.
//
//   bun src/Solver/scripts/drive.ts supersolver.wasm B:prog.book C E:edit.book F:hole.book R:name
//
// It is also the session's host for proofs by computation (computehost.ts): the time of a
// reply has the host's part in it.

// Imports
import { readFileSync } from "node:fs";
import { getSession } from "../../Session/host.ts";
import { getHost, getKept, getReplied } from "./computehost.ts";

// Constants
const [MODULE_PATH = "", ...STEPS] = process.argv.slice(2);
// a reply longer than this is shown as the number of each of its bytes
const LONGEST_SHOWN = 4000;

// Functions
const getCommand = (letter: string, bytes: Uint8Array): Uint8Array =>
  Buffer.concat([Buffer.from(letter, "latin1"), bytes]);

// a number of the commands A and G: four bytes, the first one the highest
const getWork = (work: number): Uint8Array =>
  Uint8Array.from([work >>> 24, (work >>> 16) & 255, (work >>> 8) & 255, work & 255]);

const getArgument = (letter: string, rest: string): Uint8Array => {
  if (rest === "") return new Uint8Array();
  if (letter === "R") return Buffer.from(rest, "utf8");
  const [first = "0", second = ""] = rest.split(":");
  if (letter === "A") return Buffer.concat([getWork(Number(first)), getWork(Number(second))]);
  if (letter !== "G") return readFileSync(rest);
  return Buffer.concat([getWork(Number(first)), readFileSync(second)]);
};

const getCounts = (reply: string): string =>
  [...new Set(reply)]
    .sort()
    .map((byte) => `${byte}: ${reply.split(byte).length - 1}`)
    .join(", ");

const getShown = (reply: string): string =>
  reply.length > LONGEST_SHOWN ? `${reply.length} bytes (${getCounts(reply)})` : reply;

// Side effects
const session = getSession(new WebAssembly.Module(readFileSync(MODULE_PATH)));
STEPS.reduce((host, step) => {
  const letter = step.slice(0, 1);
  const rest = step.slice(2);
  const command = getCommand(letter, getArgument(letter, rest));
  const start = performance.now();
  const replied = getReplied(getKept(host, letter, rest), session, command);
  const ms = (performance.now() - start).toFixed(3);
  console.log(`${ms} ms\t${letter} ${rest}\t${getShown(Buffer.from(replied.reply).toString("utf8"))}`);
  return replied.host;
}, getHost());
