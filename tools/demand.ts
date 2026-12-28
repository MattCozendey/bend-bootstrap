// mkdir -p .cache
// bun tools/compile.ts src/demand.bend .cache/demand.wasm
// bun tools/demand.ts ENTRY check NAME | all | file PATH | compile OUT | edit PATH [--stdin] | stop
// bun tools/demand.ts ENTRY stdio reads one JSON string array per line,
// for example ["check","main"] or ["edit","file.bend","replacement text"].
// It keeps one private session and returns one JSON string per command.
// why NAME gives a path from main. hub NAME counts other definitions
// depending on NAME in the checking book. Both take emitted names.
// diagnose [NAME] returns the first parser error or open declarations.
// holes [NAME] and remaining [NAME] also recover up to 64 TODO tokens
// in an inspection copy. An offset is the byte index of the question mark.
// suggest ROOT [FUEL] and resume [FUEL] spend up to FUEL candidates (1..255).
// A reply starts with more or done and includes all offers so far.
// All clients of one entry share its in-memory edits until stop. Edit sends
// the replacement bytes to Bend. New dependencies also need their own edit.
// Run on Unix or WSL. DEMAND can name another build of the session.

// imports

import { createHash } from "node:crypto";
import { existsSync, lstatSync, mkdirSync, readFileSync, realpathSync, writeFileSync } from "node:fs";
import { connect, createServer } from "node:net";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { createInterface } from "node:readline";
import { buffer } from "node:stream/consumers";
import { getSources } from "../src/Front/sources.ts";
import { getSession, getTurn } from "../src/Session/host.ts";
import { REPO } from "../src/Shared/shared.ts";

// constants

const [ENTRY = "", ACTION = "", ARG = "", MODE = ""] = process.argv.slice(2);
const WASM = realpathSync(process.env.DEMAND ?? join(REPO, ".cache/demand.wasm"));
const FILE = realpathSync(ENTRY);
const DIR = join(tmpdir(), `bend-${process.getuid?.()}`);
const KEY = createHash("sha256").update(JSON.stringify([WASM, FILE])).digest("hex").slice(0, 24);
const SOCKET = join(DIR, KEY);
const STOP = Buffer.from("stop");

// functions

const getOpen = () => {
  const session = getSession(new WebAssembly.Module(readFileSync(WASM)));
  getTurn(session, getSources("B", FILE).subarray(1));
  getTurn(session, getSources("M", FILE, true).subarray(1));
  return session;
};

// An edit may name a source that has never existed on disk.
const getPath = (path: string) => existsSync(path) ? realpathSync(path) : resolve(path);

const getRequest = (action: string, arg: string, text?: string): Buffer => {
  if (action === "stop") return STOP;
  if (action === "holes" || action === "remaining") return Buffer.from("H" + arg);
  if (action === "diagnose") return Buffer.from("D" + arg);
  if (action === "all" || (action === "check" && arg === "all")) return Buffer.from("A");
  if (action === "suggest" || action === "resume") {
    const count = Number((action === "suggest" ? text : arg) || 1);
    if (!Number.isInteger(count) || count < 1 || count > 255) throw Error("expected fuel between 1 and 255");
    return action === "suggest" ? Buffer.concat([Buffer.of(83, count), Buffer.from(arg)]) : Buffer.of(82, count);
  }
  if (arg === "") throw Error("expected check NAME, file PATH, compile OUT, edit PATH, all, or stop");
  if (action === "check" || action === "cone") return Buffer.from("C" + arg);
  if (action === "why") return Buffer.from("W" + arg);
  if (action === "hub") return Buffer.from("U" + arg);
  if (action === "file") return Buffer.from("F" + getPath(arg));
  if (action === "compile") return Buffer.from("M");
  if (action === "edit") {
    const file = getPath(arg);
    return Buffer.concat([Buffer.from("E" + file + "\0"), text === undefined ? readFileSync(file) : Buffer.from(text)]);
  }
  throw Error("unknown request");
};

const getReply = (bytes: Buffer, action: string, arg: string): string => {
  if (bytes.length === 0) throw Error("session closed before its reply");
  if (action !== "compile" || bytes.subarray(0, 7).toString() === "Error: ") return bytes.toString();
  writeFileSync(arg, bytes, { flag: "wx" });
  return arg;
};

// Only a failed connection is retried. A disconnect after sending an edit
// is ambiguous, so never replay it into a newly opened session.
const tryConnect = async () => new Promise<ReturnType<typeof connect> | undefined>((done, reject) => {
  const client = connect(SOCKET, () => done(client));
  client.once("error", (err: NodeJS.ErrnoException) => {
    if (err.code === "ENOENT" || err.code === "ECONNREFUSED") done(undefined);
    else reject(err);
  });
});

const getClient = async (left: number): Promise<ReturnType<typeof connect>> => {
  const client = await tryConnect();
  if (client) return client;
  if (left === 0 || ACTION === "stop") throw Error("no demand session for " + FILE);
  if (left === 120) {
    Bun.spawn([process.execPath, import.meta.path, FILE, "--serve"], {
      detached: true, stdin: "ignore", stdout: "ignore", stderr: "ignore",
    }).unref();
  }
  await Bun.sleep(50);
  return getClient(left - 1);
};

// side effects

if (ACTION === "stdio") {
  const session = getOpen();
  for await (const line of createInterface({ input: process.stdin })) {
    const args: unknown = JSON.parse(line);
    if (!Array.isArray(args) || !args.every((value) => typeof value === "string")) throw Error("expected a string array");
    const [action = "", arg = "", text] = args as string[];
    if (action === "stop") break;
    const reply = getTurn(session, getRequest(action, arg, text));
    console.log(JSON.stringify(getReply(Buffer.from(reply), action, arg)));
  }
} else {
  mkdirSync(DIR, { mode: 0o700, recursive: true });
  const folder = lstatSync(DIR);
  if (!folder.isDirectory() || folder.uid !== process.getuid?.() || (folder.mode & 0o077) !== 0) throw Error("expected a private socket directory");
  if (ACTION === "--serve") {
    const session = getOpen();
    const server = createServer({ allowHalfOpen: true }, async (client) => {
      client.on("error", () => client.destroy());
      try {
        const request = await buffer(client);
        if (request.equals(STOP)) {
          server.close();
          client.end("stopped");
        } else if (request.length === 0) {
          client.end("Error: empty request");
        } else {
          client.end(getTurn(session, request));
        }
      } catch (error) {
        server.close();
        client.end("Error: session stopped " + String(error));
      }
    });
    // The first listener owns the tree. Concurrent launches never replace it.
    server.listen(SOCKET);
  } else {
    const request = getRequest(ACTION, ARG, ACTION === "suggest" ? MODE : ACTION === "edit" && MODE === "--stdin" ? readFileSync(0, "utf8") : undefined);
    const client = await getClient(120);
    const result = buffer(client);
    client.end(request);
    const reply = getReply(await result, ACTION, ARG);
    if (reply.startsWith("Error: ")) {
      console.error(reply);
      process.exitCode = 1;
    } else {
      console.log(reply);
    }
  }
}
