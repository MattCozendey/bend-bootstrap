// Thin functional swarm host daemon + CLI client for src/swarm.bend (.cache/swarm.wasm).
//
// ALL kept state (front index/memo, proven solver session, per-def costs/hints, incremental
// compiler engine, and resumable fuel cursor) lives inside the live Bend WASM Session in memory.
// Zero TS-side disk caches or memo files.
//
// Linux / WSL. Build once with bun tools/compile.ts src/swarm.bend .cache/swarm.wasm.
// --client NAME (default BEND_CLIENT or parent pid) owns one pending request.
// A new command replaces that client's continuation. Edit/load reset all clients.
// Usage:
//   bun tools/server.ts load [entry.bend]
//   bun tools/server.ts edit <path> [source-file]
//   bun tools/server.ts check [--scope def|file|cone|all] [--fuel N] <target>
//   bun tools/server.ts synth [--fuel N] <target>
//   bun tools/server.ts compile [--entry NAME] [--fuel N] [--out FILE.wasm]
//   bun tools/server.ts holes [entry]
//   bun tools/server.ts remaining [entry]
//   bun tools/server.ts diagnose <path>
//   bun tools/server.ts cost [--top N] [target]
//   bun tools/server.ts hubs [--top N] [entry]
//   bun tools/server.ts why <def> [entry]
//   bun tools/server.ts suggest [--fuel N] [root]
//   bun tools/server.ts profile [--entry NAME] [--input FILE] [--runs N] [--flame FILE.svg]
//   bun tools/server.ts next [--fuel N] [--out FILE.wasm]
//   bun tools/server.ts status
//   bun tools/server.ts stop

// imports

import { profile } from "bun:jsc";
import { randomBytes } from "node:crypto";
import { closeSync, constants, existsSync, lstatSync, mkdirSync, openSync, readFileSync, readSync, realpathSync, unlinkSync, writeFileSync, writeSync } from "node:fs";
import { join, resolve } from "node:path";
import { getSources } from "../src/Front/sources.ts";
import { getCounted, getCounts } from "../src/Compiler/bench/counters.ts";
import { getSession, getStop, type Session } from "../src/Session/host.ts";
import { REPO } from "../src/Shared/shared.ts";
import { readBook, TERMS, TOKEN } from "../src/Solver/scripts/protocol.ts";
import { getDefText, getTermText } from "../src/Solver/scripts/show.ts";

// types

type Bytes = Uint8Array<ArrayBuffer>;

type DaemonState = {
  readonly session: Session;
  readonly wasmPath: string;
  readonly startedAt: number;
};

type ParsedArgs = {
  readonly flags: ReadonlyMap<string, string>;
  readonly positionals: readonly string[];
};

// constants

const DIR = join(REPO, ".cache", "swarm-" + process.getuid?.());
const QUEUE = join(DIR, "requests");
const DEFAULT_WASM = process.env.BEND_DEMAND_WASM ?? join(REPO, ".cache/swarm.wasm");
const DEFAULT_ENTRY = join(REPO, "src/main.bend");
const SIZE_BYTES = 4;
const SCOPE_BYTE: Readonly<Record<string, number>> = { def: 0, file: 1, cone: 2, all: 3 };
const DEFAULT_FUEL = 65536;
const DEFAULT_TOP = 20;
const DEFAULT_SUGGEST_FUEL = 32;
const DEFAULT_PROFILE_RUNS = 5;
const DAEMON_WAIT_MS = 120000;
const DAEMON_POLL_MS = 50;

// Protocol tag bytes (client <-> daemon IPC)
const IPC_RAW = 0x01;
const IPC_STATUS = 0x03;
const IPC_STOP = 0x04;
const IPC_LOAD_ENTRY = 0x05;

// Demand WASM reply tags
const [TAG_ACK, TAG_LAST, TAG_ERR] = [65, 77, 88] as const;
const HALT_CMD = Uint8Array.of(81);

// functions

const getPath = (file?: string) => {
  if (!file) throw Error("expected a file name");
  return existsSync(file) ? realpathSync(file) : resolve(file);
};

const getU32LE = (n: number): Buffer => {
  if (!Number.isInteger(n) || n < 0 || n > 0xffffffff) throw Error("expected an unsigned 32-bit integer");
  const buf = Buffer.alloc(SIZE_BYTES);
  buf.writeUInt32LE(n >>> 0, 0);
  return buf;
};

const getLP = (bytes: Uint8Array): Buffer => Buffer.concat([getU32LE(bytes.length), bytes]);

const getLPText = (text: string): Buffer => getLP(Buffer.from(text, "utf8"));

const getLPString = (buf: Uint8Array, at: number): readonly [string, number] => {
  const view = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  const len = view.getUint32(at, true);
  const start = at + SIZE_BYTES;
  const raw = buf.subarray(start, start + len);
  if (raw[0] === 0) return ["partial fill " + readBook(raw.subarray(1)).map(getDefText).join("\n"), start + len];
  return [new TextDecoder().decode(raw), start + len];
};

const getMany = <T>(
  count: number,
  at: number,
  step: (pos: number) => readonly [T, number],
  depth = 32,
): readonly [readonly T[], number] => {
  if (count === 0) return [[], at];
  if (count === 1) {
    const [item, next] = step(at);
    return [[item], next];
  }
  if (depth === 0) throw Error("invalid item count");
  const mid = Math.floor(count / 2);
  const [a, pos] = getMany(mid, at, step, depth - 1);
  const [b, end] = getMany(count - mid, pos, step, depth - 1);
  return [[...a, ...b], end];
};

const getLiveBundle = (entry: string) => getSources("M", entry, true).subarray(1);

// Status comes from the same source revision as every other response.
const getDaemonReply = (state: DaemonState, frame: Uint8Array): Uint8Array => {
  const { session, wasmPath, startedAt } = state;
  const body = frame.subarray(1);
  if (frame[0] === IPC_STATUS) {
    const reply = Buffer.from(getStop(session, Uint8Array.of(0, 0, 0, 0, 90)).bytes);
    return Buffer.from(JSON.stringify({
      pid: process.pid, rev: reply.readUInt32LE(1), entry: reply.toString("utf8", 5), wasm: wasmPath,
      uptimeMs: Date.now() - startedAt,
      memoryPages: session.memory.buffer.byteLength / 65536,
      flatPages: session.flat.buffer.byteLength / 65536,
    }));
  }
  if (frame[0] === IPC_STOP) return getStop(session, Buffer.concat([getLPText(""), HALT_CMD])).bytes;
  if (frame[0] === IPC_LOAD_ENTRY) {
    const entry = new TextDecoder().decode(body);
    const bundle = getLiveBundle(entry);
    return getStop(session, Buffer.concat([getLPText(""), Uint8Array.of(76), bundle])).bytes;
  }
  if (frame[0] === IPC_RAW) return getStop(session, body).bytes;
  return Buffer.concat([Uint8Array.of(TAG_ERR), Buffer.from("unknown IPC tag")]);
};

// One atomic ticket per client. The private FIFOs carry bytes only while both
// processes are attached. flock elects one reader for the tree, even on cold start.
const makePipes = (...paths: string[]) => {
  const result = Bun.spawnSync(["mkfifo", "-m", "600", ...paths]);
  if (!result.success) throw Error(result.stderr.toString());
};

const getPipe = (path: string, mode: number) => {
  if (!lstatSync(path).isFIFO()) throw Error("expected a private FIFO");
  return openSync(path, mode | constants.O_NOFOLLOW);
};

// A queued client can disappear before its turn. Open both private
// endpoints without blocking and acknowledge the reader before sending
// the body. Only the ticket queue itself waits indefinitely.
const getTransfer = (fd: number, data: Buffer, mode: "read" | "write", waitMs: number, offset = 0, since = Date.now()): Buffer => {
  if (offset === data.length) return data;
  const tryChunk = () => {
    try {
      const n = mode === "read" ? readSync(fd, data, offset, data.length - offset, null)
        : writeSync(fd, data, offset, data.length - offset);
      if (!n && offset > 0) throw Error("truncated IPC message");
      return n;
    } catch (error) {
      if ((error as NodeJS.ErrnoException).code === "EAGAIN") return 0;
      throw error;
    }
  };
  const n = tryChunk();
  if (n === 0) {
    if (Date.now() - since >= waitMs) throw Error("IPC peer did not respond");
    Bun.sleepSync(1);
  }
  return getTransfer(fd, data, mode, waitMs, offset + n, n ? Date.now() : since);
};

const getPacket = (fd: number, wait: number) => {
  const size = getTransfer(fd, Buffer.alloc(4), "read", wait).readUInt32LE();
  return getTransfer(fd, Buffer.alloc(size), "read", 10000);
};

const tryServe = (state: DaemonState, id: string): boolean => {
  const request = join(DIR, id + ".in");
  const response = join(DIR, id + ".out");
  try {
    const input = getPipe(request, constants.O_RDONLY | constants.O_NONBLOCK);
    try {
      const output = getPipe(response, constants.O_WRONLY | constants.O_NONBLOCK);
      try {
        getTransfer(output, Buffer.of(TAG_ACK), "write", 5000);
        const frame = getPacket(input, 5000);
        const reply = getDaemonReply(state, frame);
        getTransfer(output, getLP(reply), "write", 10000);
        return frame[0] === IPC_STOP;
      } catch (error) {
        const failure = Buffer.concat([Buffer.of(TAG_ERR), Buffer.from(String(error))]);
        try {
          getTransfer(output, getLP(failure), "write", 1000);
        } finally {
          if (error instanceof WebAssembly.RuntimeError) throw error;
        }
        return false;
      } finally {
        closeSync(output);
      }
    } finally {
      closeSync(input);
    }
  } catch (error) {
    if (["ENOENT", "ENXIO", "EPIPE"].includes((error as NodeJS.ErrnoException).code ?? "")) return false;
    throw error;
  }
};

const runDaemon = async (wasmPath: string, entry: string) => {
  const session = getSession(new WebAssembly.Module(readFileSync(wasmPath)));
  const initial = getStop(session, Buffer.concat([getLPText(""), Uint8Array.of(76), getLiveBundle(entry)])).bytes;
  if (initial[0] !== TAG_ACK) throw Error("could not load " + entry);
  if (!existsSync(QUEUE)) makePipes(QUEUE);
  const queue = getPipe(QUEUE, constants.O_RDWR);
  const serve = async (state: DaemonState): Promise<void> => {
    await Bun.sleep(0);
    const id = getTransfer(queue, Buffer.alloc(32), "read", Infinity).toString("ascii");
    if (!/^[a-f0-9]{32}$/.test(id) || !tryServe(state, id)) return serve(state);
  };
  try {
    await serve({ session, wasmPath, startedAt: Date.now() });
  } finally {
    closeSync(queue);
  }
};

// Only connection setup can be retried. A submitted edit must never be replayed.
const tryConnect = () => {
  try {
    return getPipe(QUEUE, constants.O_WRONLY | constants.O_NONBLOCK);
  } catch (error) {
    if (["ENOENT", "ENXIO"].includes((error as NodeJS.ErrnoException).code ?? "")) return undefined;
    throw error;
  }
};

const getConnection = async (deadline: number): Promise<number> => {
  const fd = tryConnect();
  if (fd !== undefined) return fd;
  if (Date.now() >= deadline) throw Error("no server for " + REPO);
  await Bun.sleep(DAEMON_POLL_MS);
  return getConnection(deadline);
};

const getResponse = async (payload: Uint8Array, wasmPath: string, entry: string, autoStart = true): Promise<Uint8Array> => {
  const current = tryConnect();
  if (current === undefined && autoStart) {
    if (!existsSync(wasmPath)) throw Error("build src/swarm.bend first");
    Bun.spawn(["flock", "-n", "-F", DIR, process.execPath, import.meta.filename, "--daemon", "--wasm", wasmPath, "--entry-file", entry], {
      stdin: "ignore", stdout: "ignore", stderr: "ignore", detached: true,
    }).unref();
  }
  const queue = current ?? await getConnection(Date.now() + (autoStart ? DAEMON_WAIT_MS : 0));
  const id = randomBytes(16).toString("hex");
  const request = join(DIR, id + ".in");
  const response = join(DIR, id + ".out");
  makePipes(request, response);
  const output = getPipe(response, constants.O_RDONLY | constants.O_NONBLOCK);
  try {
    if (writeSync(queue, Buffer.from(id)) !== id.length) throw Error("incomplete ticket");
    const ack = getTransfer(output, Buffer.alloc(1), "read", DAEMON_WAIT_MS);
    if (ack[0] !== TAG_ACK) throw Error("server did not accept request");
    const input = getPipe(request, constants.O_WRONLY | constants.O_NONBLOCK);
    try {
      getTransfer(input, getLP(payload), "write", 10000);
    } finally {
      closeSync(input);
    }
    return getPacket(output, DAEMON_WAIT_MS);
  } finally {
    closeSync(queue);
    closeSync(output);
    unlinkSync(request);
    unlinkSync(response);
  }
};

const getOffsetLineCol = (file: string, offset: number): string => {
  if (!existsSync(file)) return `${file}:${offset}`;
  const lines = readFileSync(file).subarray(0, offset).toString("utf8").split("\n");
  return `${file}:${lines.length}:${(lines.at(-1)?.length ?? 0) + 1}`;
};

const printCheckReply = (reply: Uint8Array, header: string, elapsedMs: number): void => {
  const view = new DataView(reply.buffer, reply.byteOffset, reply.byteLength);
  const done = reply[1] === 1;
  const left = view.getUint32(2, true);
  const spent = view.getUint32(6, true);
  const count = view.getUint32(10, true);
  const [rows] = getMany(count, 14, (pos) => {
    const verdict = String.fromCharCode(reply[pos] ?? 63);
    const [name, p1] = getLPString(reply, pos + 1);
    const hCount = view.getUint32(p1, true);
    const [hints, p2] = getMany(hCount, p1 + SIZE_BYTES, (hp) => getLPString(reply, hp));
    return [{ verdict, name, hints }, p2];
  });
  console.log(`${header} (done=${done}, spent=${spent}, left=${left}) in ${elapsedMs.toFixed(1)} ms`);
  if (!done) process.exitCode = 2;
  else if (count === 0 || rows.some((r) => r.verdict !== "1")) process.exitCode = 1;
  rows.forEach(({ verdict, name, hints }) => {
    const label = verdict === "1" ? "FOUND" : verdict === "0" ? "NONE" : "UNKNOWN";
    console.log(`  ${label} ${name}${hints.length > 0 ? ` :: ${hints.join("; ")}` : ""}`);
  });
};

const printSynthReply = (reply: Uint8Array, elapsedMs: number): void => {
  const view = new DataView(reply.buffer, reply.byteOffset, reply.byteLength);
  const done = reply[1] === 1;
  const left = view.getUint32(2, true);
  const spent = view.getUint32(6, true);
  const verdict = String.fromCharCode(reply[10] ?? 63);
  const [name, p1] = getLPString(reply, 11);
  const hasBody = reply[p1] === 1;
  const bodyLen = view.getUint32(p1 + 1, true);
  const bodyStart = p1 + 1 + SIZE_BYTES;
  const bodyBytes = reply.subarray(bodyStart, bodyStart + bodyLen);
  const p2 = bodyStart + bodyLen;
  const hCount = view.getUint32(p2, true);
  const [hints] = getMany(hCount, p2 + SIZE_BYTES, (hp) => getLPString(reply, hp));
  if (!done) process.exitCode = 2;
  else if (verdict !== "1" || !hasBody) process.exitCode = 1;
  const label = verdict === "1" ? "FOUND" : verdict === "0" ? "NONE" : "UNKNOWN";
  console.log(`synth ${name}: ${label} (done=${done}, spent=${spent}, left=${left}) in ${elapsedMs.toFixed(1)} ms`);
  if (hasBody && bodyBytes.length > 0) {
    const decoded = (() => {
      try {
        const wrapped = Buffer.concat([
          Uint8Array.of(TOKEN.noDefs, 0, TOKEN.word, 0, TERMS.Efq[0], 0),
          bodyBytes,
          Uint8Array.of(TOKEN.false, 0, TOKEN.def, 0, TOKEN.defs, 0),
        ]);
        const def = readBook(wrapped)[0];
        return def === undefined ? "" : getTermText(def.body);
      } catch {
        return `<${bodyBytes.length} raw term bytes>`;
      }
    })();
    console.log(`  body: ${decoded}`);
  }
  hints.forEach((hint) => console.log(`  hint: ${hint}`));
};

const printSuggestReply = (reply: Uint8Array, header: string, elapsedMs: number): void => {
  const done = reply[1] === 1;
  const [text] = getLPString(reply, 2);
  console.log(`${header} (done=${done}) in ${elapsedMs.toFixed(1)} ms`);
  if (text.length > 0) console.log(text.trimEnd());
};

const failIfError = (reply: Uint8Array): void => {
  if (reply[0] === 69) throw Error("no pending request");
  if (reply[0] === TAG_ERR) {
    console.error(`Error: ${new TextDecoder().decode(reply.subarray(1))}`);
    process.exit(1);
  }
};

const runCli = async (): Promise<void> => {
  const argv = process.argv.slice(2);
  const parseArgs = (i: number, flags: ReadonlyMap<string, string>, pos: readonly string[]): ParsedArgs => {
    if (i >= argv.length) return { flags, positionals: pos };
    const arg = argv[i] ?? "";
    if (arg.startsWith("--")) {
      const key = arg.slice(2);
      const next = argv[i + 1];
      if (next !== undefined && !next.startsWith("--")) {
        return parseArgs(i + 2, new Map([...flags, [key, next]]), pos);
      }
      return parseArgs(i + 1, new Map([...flags, [key, "true"]]), pos);
    }
    return parseArgs(i + 1, flags, [...pos, arg]);
  };
  const { flags, positionals } = parseArgs(0, new Map(), []);
  const wasmPath = resolve(flags.get("wasm") ?? DEFAULT_WASM);
  const entryPath = resolve(flags.get("entry-file") ?? DEFAULT_ENTRY);
  mkdirSync(DIR, { mode: 0o700, recursive: true });
  const dir = lstatSync(DIR);
  if (!dir.isDirectory() || dir.uid !== process.getuid?.() || (dir.mode & 0o077) !== 0) throw Error("need a private daemon directory");
  if (flags.get("daemon") === "true") {
    await runDaemon(wasmPath, entryPath);
    return;
  }
  const [cmd = "", ...rest] = positionals;
  const client = getLPText(flags.get("client") ?? process.env.BEND_CLIENT ?? String(process.ppid));
  const getReply = (data: Uint8Array, wasm: string, entry: string, start = true) =>
    getResponse(data[0] === IPC_RAW
      ? Buffer.concat([data.subarray(0, 1), client, data.subarray(1)]) : data, wasm, entry, start);
  const t0 = performance.now();
  const printSpecial = (reply: Uint8Array) => {
    if (reply[0] === 80) {
      console.log("paused, resume with next --fuel N");
      process.exitCode = 2;
      return true;
    }
    if (reply[0] === 66) {
      const verdict = new TextDecoder().decode(reply.subarray(1));
      console.log(`check all — ${verdict} (${(performance.now() - t0).toFixed(1)} ms)`);
      if (verdict !== "ok") process.exitCode = 1;
      return true;
    }
    if (reply[0] !== TAG_LAST) return false;
    const wasm = reply.subarray(1);
    const out = flags.get("out");
    if (out !== undefined) writeFileSync(out, wasm, { flag: "wx" });
    console.log(`compiled ${wasm.length} bytes${out ? " -> " + out : ""} in ${(performance.now() - t0).toFixed(1)} ms`);
    return true;
  };

  if (cmd === "status") {
    const reply = await getReply(Uint8Array.of(IPC_STATUS), wasmPath, entryPath, false);
    failIfError(reply);
    console.log(new TextDecoder().decode(reply));
    return;
  }

  if (cmd === "stop") {
    const reply = await getReply(Uint8Array.of(IPC_STOP), wasmPath, entryPath, false);
    const rev = reply.length >= 5 ? new DataView(reply.buffer, reply.byteOffset).getUint32(1, true) : 0;
    console.log(`stopped (rev=${rev})`);
    return;
  }

  if (cmd === "load") {
    const file = realpathSync(rest[0] ?? DEFAULT_ENTRY);
    const reply = await getReply(Buffer.concat([Uint8Array.of(IPC_LOAD_ENTRY), Buffer.from(file, "utf8")]), wasmPath, file);
    failIfError(reply);
    const rev = new DataView(reply.buffer, reply.byteOffset).getUint32(1, true);
    console.log(`loaded ${file} (rev=${rev}) in ${(performance.now() - t0).toFixed(1)} ms`);
    return;
  }

  if (cmd === "edit") {
    const path = getPath(rest[0]);
    const sourceFile = rest[1] ?? path;
    const bytes = readFileSync(sourceFile);
    const payload = Buffer.concat([Uint8Array.of(IPC_RAW, 69), getLPText(path), getLP(bytes)]);
    const reply = await getReply(payload, wasmPath, entryPath);
    failIfError(reply);
    const rev = new DataView(reply.buffer, reply.byteOffset).getUint32(1, true);
    console.log(`edited ${path} (rev=${rev}) in ${(performance.now() - t0).toFixed(1)} ms`);
    return;
  }

  if (cmd === "compile") {
    const entryName = flags.get("entry") ?? rest[0] ?? "main";
    const fuel = Number(flags.get("fuel") ?? DEFAULT_FUEL);
    const payload = Buffer.concat([Uint8Array.of(IPC_RAW, 67), getU32LE(fuel), getLPText(entryName)]);
    const reply = await getReply(payload, wasmPath, entryPath);
    failIfError(reply);
    if (!printSpecial(reply)) throw Error("expected a module");
    return;
  }

  if (cmd === "check") {
    const scopeName = flags.get("scope") ?? (rest[0] === "all" ? "all" : "def");
    const scopeByte = SCOPE_BYTE[scopeName];
    if (scopeByte === undefined) throw Error(`unknown scope: ${scopeName}`);
    const fuel = Number(flags.get("fuel") ?? DEFAULT_FUEL);
    const target = scopeName === "file" ? getPath(rest[0]) : (rest[0] ?? "");
    const payload = Buffer.concat([Uint8Array.of(IPC_RAW, 75, scopeByte), getU32LE(fuel), getLPText(target)]);
    const reply = await getReply(payload, wasmPath, entryPath);
    failIfError(reply);
    if (printSpecial(reply)) return;
    printCheckReply(reply, `check ${scopeName} ${target}`, performance.now() - t0);
    return;
  }

  if (cmd === "synth") {
    const fuel = Number(flags.get("fuel") ?? DEFAULT_FUEL);
    const target = rest[0] ?? "";
    const payload = Buffer.concat([Uint8Array.of(IPC_RAW, 83), getU32LE(fuel), getLPText(target)]);
    const reply = await getReply(payload, wasmPath, entryPath);
    failIfError(reply);
    printSynthReply(reply, performance.now() - t0);
    return;
  }

  if (cmd === "next") {
    const fuelFlag = flags.get("fuel");
    const payload =
      fuelFlag !== undefined
        ? Buffer.concat([Uint8Array.of(IPC_RAW, 78), getU32LE(Number(fuelFlag))])
        : Uint8Array.of(IPC_RAW, 78);
    const reply = await getReply(payload, wasmPath, entryPath);
    failIfError(reply);
    if (printSpecial(reply)) return;
    const elapsed = performance.now() - t0;
    if (reply[0] === 82) printCheckReply(reply, "next (check)", elapsed);
    else if (reply[0] === 89) printSynthReply(reply, elapsed);
    else if (reply[0] === 71) printSuggestReply(reply, "next (suggest)", elapsed);
    else console.log(`next: tag=${String.fromCharCode(reply[0] ?? 63)} (${reply.length} bytes) in ${elapsed.toFixed(1)} ms`);
    return;
  }

  if (cmd === "holes" || cmd === "remaining") {
    const entry = rest[0] ?? "";
    const payload = Buffer.concat([Uint8Array.of(IPC_RAW, 72), getLPText(entry)]);
    const reply = await getReply(payload, wasmPath, entryPath);
    failIfError(reply);
    const view = new DataView(reply.buffer, reply.byteOffset, reply.byteLength);
    const count = view.getUint32(1, true);
    const [holes] = getMany(count, 5, (pos) => {
      const kind = reply[pos] === 84 ? "?TODO" : reply[pos] === 78 ? "named hole" : "law";
      const [name, p1] = getLPString(reply, pos + 1);
      const [path, p2] = getLPString(reply, p1);
      const at = view.getUint32(p2, true);
      const revReach = view.getUint32(p2 + 4, true);
      const coneDefs = view.getUint32(p2 + 8, true);
      return [{ kind, name, path, at, revReach, coneDefs }, p2 + 12];
    });
    console.log(`holes (${holes.length}) in ${(performance.now() - t0).toFixed(1)} ms`);
    holes.forEach((h) => console.log(`  [${h.kind}] ${h.name}  ${getOffsetLineCol(h.path, h.at)}  rev_reach=${h.revReach} cone=${h.coneDefs}`));
    return;
  }

  if (cmd === "diagnose") {
    const path = getPath(rest[0]);
    const payload = Buffer.concat([Uint8Array.of(IPC_RAW, 68), getLPText(path)]);
    const reply = await getReply(payload, wasmPath, entryPath);
    failIfError(reply);
    const view = new DataView(reply.buffer, reply.byteOffset, reply.byteLength);
    const count = view.getUint32(1, true);
    const [diags] = getMany(count, 5, (pos) => {
      const at = view.getUint32(pos, true);
      const [why, p1] = getLPString(reply, pos + SIZE_BYTES);
      return [{ at, why }, p1];
    });
    console.log(`diagnose ${path}: ${diags.length} error(s) in ${(performance.now() - t0).toFixed(1)} ms`);
    diags.forEach(({ at, why }) => console.log(`  ${getOffsetLineCol(path, at)}: expected ${why}`));
    return;
  }

  if (cmd === "cost") {
    const topK = Number(flags.get("top") ?? DEFAULT_TOP);
    const target = rest[0] ?? "";
    const payload = Buffer.concat([Uint8Array.of(IPC_RAW, 84), getU32LE(topK), getLPText(target)]);
    const reply = await getReply(payload, wasmPath, entryPath);
    failIfError(reply);
    const view = new DataView(reply.buffer, reply.byteOffset, reply.byteLength);
    const ownSteps = view.getUint32(1, true);
    const coneSteps = view.getUint32(5, true);
    const coneDefs = view.getUint32(9, true);
    const coneBytes = view.getUint32(13, true);
    const cCount = view.getUint32(17, true);
    const [costRows, p1] = getMany(cCount, 21, (pos) => {
      const [name, next] = getLPString(reply, pos);
      return [{ name, steps: view.getUint32(next, true) }, next + SIZE_BYTES];
    });
    const mCount = view.getUint32(p1, true);
    const [mades] = getMany(mCount, p1 + SIZE_BYTES, (pos) => {
      const side = String.fromCharCode(reply[pos] ?? 63);
      const fns = view.getUint32(pos + 1, true);
      const bytes = view.getUint32(pos + 5, true);
      const calls = view.getUint32(pos + 9, true);
      const [name, next] = getLPString(reply, pos + 13);
      return [{ side, fns, bytes, calls, name }, next];
    });
    console.log(`cost ${target || "(all)"}: own_steps=${ownSteps} cone_steps=${coneSteps} cone_defs=${coneDefs} cone_bytes=${coneBytes} in ${(performance.now() - t0).toFixed(1)} ms`);
    if (costRows.length > 0) {
      console.log("  recorded solver steps:");
      costRows.forEach((r) => console.log(`    ${r.name}: ${r.steps} steps`));
    }
    if (mades.length > 0) {
      console.log("  compiler made:");
      mades.forEach((m) => console.log(`    [${m.side}] ${m.name}: fns=${m.fns} bytes=${m.bytes} calls=${m.calls}`));
    }
    return;
  }

  if (cmd === "hubs") {
    const topK = Number(flags.get("top") ?? DEFAULT_TOP);
    const entry = rest[0] ?? "main";
    const payload = Buffer.concat([Uint8Array.of(IPC_RAW, 85), getU32LE(topK), getLPText(entry)]);
    const reply = await getReply(payload, wasmPath, entryPath);
    failIfError(reply);
    const view = new DataView(reply.buffer, reply.byteOffset, reply.byteLength);
    const count = view.getUint32(1, true);
    const [hubs] = getMany(count, 5, (pos) => {
      const [name, p1] = getLPString(reply, pos);
      const revReach = view.getUint32(p1, true);
      const domCount = view.getUint32(p1 + 4, true);
      const callers = view.getUint32(p1 + 8, true);
      return [{ name, revReach, domCount, callers }, p1 + 12];
    });
    console.log(`hubs ${entry} (${hubs.length}) in ${(performance.now() - t0).toFixed(1)} ms`);
    hubs.forEach((h) => console.log(`  ${h.name}  rev_reach=${h.revReach} dom=${h.domCount} callers=${h.callers}`));
    return;
  }

  if (cmd === "why") {
    const defName = rest[0] ?? "";
    const entry = rest[1] ?? "main";
    const payload = Buffer.concat([Uint8Array.of(IPC_RAW, 87), getLPText(defName), getLPText(entry)]);
    const reply = await getReply(payload, wasmPath, entryPath);
    failIfError(reply);
    const view = new DataView(reply.buffer, reply.byteOffset, reply.byteLength);
    const pathFound = reply[1] === 1;
    const pathLen = view.getUint32(2, true);
    const [path, p1] = getMany(pathLen, 6, (pos) => getLPString(reply, pos));
    const hCount = view.getUint32(p1, true);
    const [hints, p2] = getMany(hCount, p1 + SIZE_BYTES, (pos) => getLPString(reply, pos));
    const cCount = view.getUint32(p2, true);
    const [callChoices, p3] = getMany(cCount, p2 + SIZE_BYTES, (pos) => {
      const inlined = reply[pos] === 1;
      const [callee, next] = getLPString(reply, pos + 1);
      return [{ inlined, callee }, next];
    });
    const vCount = view.getUint32(p3, true);
    const [valChoices] = getMany(vCount, p3 + SIZE_BYTES, (pos) => {
      const inlined = reply[pos] === 1;
      const [callee, next] = getLPString(reply, pos + 1);
      return [{ inlined, callee }, next];
    });
    console.log(`why ${defName} (from ${entry}) in ${(performance.now() - t0).toFixed(1)} ms`);
    console.log(`  path: ${pathFound ? path.join(" -> ") : "(not reachable)"}`);
    if (hints.length > 0) console.log(`  hints: ${hints.join("; ")}`);
    if (callChoices.length > 0) console.log(`  call choices: ${callChoices.map((c) => `${c.inlined ? "+" : "-"}${c.callee}`).join(", ")}`);
    if (valChoices.length > 0) console.log(`  value choices: ${valChoices.map((c) => `${c.inlined ? "+" : "-"}${c.callee}`).join(", ")}`);
    return;
  }

  if (cmd === "suggest") {
    const fuel = Number(flags.get("fuel") ?? DEFAULT_SUGGEST_FUEL);
    const root = rest[0] ?? "main";
    const payload = Buffer.concat([Uint8Array.of(IPC_RAW, 71), getU32LE(fuel), getLPText(root)]);
    const reply = await getReply(payload, wasmPath, entryPath);
    failIfError(reply);
    printSuggestReply(reply, `suggest ${root}`, performance.now() - t0);
    return;
  }

  if (cmd === "profile") {
    const entryName = flags.get("entry") ?? "main";
    const fuel = Number(flags.get("fuel") ?? DEFAULT_FUEL);
    const runs = Number(flags.get("runs") ?? DEFAULT_PROFILE_RUNS);
    if (!Number.isSafeInteger(runs) || runs < 1) throw Error("expected a positive number of runs");
    const inputPath = flags.get("input");
    const inputBytes: Bytes = inputPath !== undefined ? new Uint8Array(readFileSync(inputPath)) : new Uint8Array();
    const payload = Buffer.concat([Uint8Array.of(IPC_RAW, 67), getU32LE(fuel), getLPText(entryName)]);
    const reply = await getReply(payload, wasmPath, entryPath);
    failIfError(reply);
    if (reply[0] !== TAG_LAST) throw Error("profile requires a complete compile (at least 2 stages)");
    const wasmBytes: Bytes = new Uint8Array(reply.subarray(1));
    // Observer rule: exact counts from instrumented copy; wall time ONLY from separate plain runs
    const counted = getCounted(wasmBytes);
    const inst = new WebAssembly.Instance(new WebAssembly.Module(counted.wasm), {});
    const exports = inst.exports as Session;
    getStop(exports, inputBytes);
    const hits = getCounts(inst, counted);
    const zero = { instrs: 0, words: 0, records: 0, closures: 0, frames: 0 };
    const getSum = (a: typeof zero, b: typeof zero) => ({
      instrs: a.instrs + b.instrs, words: a.words + b.words, records: a.records + b.records,
      closures: a.closures + b.closures, frames: a.frames + b.frames,
    });
    const groups = Map.groupBy(counted.runs.keys(), (i) => counted.runs[i]!.fn);
    const byFn = new Map([...groups].map(([fn, ids]) => [fn, ids.reduce((total, i) => {
      const run = counted.runs[i]!;
      const n = hits[i] ?? 0;
      return n === 0 ? total : getSum(total, {
        instrs: n * run.all, words: n * run.words, records: n * run.cells.record,
        closures: n * run.cells.closure, frames: n * run.cells.frame,
      });
    }, zero)] as const));
    const totals = [...byFn.values()].reduce(getSum, zero);
    const topFns = [...byFn.entries()].sort(([, a], [, b]) => b.instrs - a.instrs).slice(0, 15);
    console.log("=== Exact Counts (instrumented copy; wall time NEVER measured here) ===");
    console.log(`instructions: ${totals.instrs}  words: ${totals.words}  cells: records=${totals.records} closures=${totals.closures} frames=${totals.frames}`);
    topFns.forEach(([fn, stat]) => {
      const pct = totals.instrs === 0 ? "0.0" : ((100 * stat.instrs) / totals.instrs).toFixed(1);
      console.log(`  ${pct.padStart(5)}%  ${String(stat.instrs).padStart(12)} instrs  ${String(stat.words).padStart(10)} words  ${counted.names.get(fn) ?? `fn#${fn}`}`);
    });
    const plainMod = new WebAssembly.Module(wasmBytes);
    const samples = Array.from({ length: runs }, () => {
      const s = getSession(plainMod);
      const runT0 = performance.now();
      getStop(s, inputBytes);
      const ms = performance.now() - runT0;
      // Both memories grow monotonically over the lifetime of this instance.
      return { ms, bytes: s.memory.buffer.byteLength + s.flat.buffer.byteLength };
    });
    const times = samples.map((sample) => sample.ms).sort((a, b) => a - b);
    const median = (times[Math.floor((runs - 1) / 2)]! + times[Math.floor(runs / 2)]!) / 2;
    const peak = samples.reduce((n, sample) => Math.max(n, sample.bytes), 0);
    console.log(`Peak plain WASM linear memory (heap + flat capacity): ${peak} bytes`);
    console.log(`=== Plain-Module Wall Time (${times.length} separate uninstrumented runs) ===`);
    console.log(`median: ${median.toFixed(2)} ms  (min=${(times[0] ?? 0).toFixed(2)} ms, max=${(times.at(-1) ?? 0).toFixed(2)} ms)`);
    // Sampling is a third run. No instrumented duration contributes to the median.
    const flame = flags.get("flame");
    if (flame) {
      const session = getSession(plainMod);
      const traces = profile(() => getStop(session, inputBytes), 100).stackTraces.traces;
      const stacks = traces.map(({ frames }) => frames.toReversed()
        .filter((f) => f.name.startsWith(".wasm-function["))
        .map((f) => f.name.slice(15, -1)));
      const wasm = stacks.filter((s) => s.length > 0);
      if (!wasm.length) throw Error("no WASM frames sampled, use a longer input for --flame");
      const height = 80 + 22 * wasm.reduce((h, stack) => Math.max(h, stack.length), 0);
      const scale = 1180 / wasm.length;
      const getXml = (text: string) => text.replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;");
      const getBars = (group: string[][], depth: number, left: number): string => {
        const rows = Map.groupBy(group, (stack) => stack[depth]);
        return [...rows].reduce(({ x, svg }, [name, sub]) => {
          if (name === undefined) return { x, svg };
          const w = sub.length * scale;
          const y = height - (depth + 1) * 22 - 12;
          const label = w > 30 ? getXml(name.slice(0, Math.floor((w - 10) / 8))) : "";
          const hue = (name.length * 7 + depth * 13) % 42;
          const rect = `<g><title>${getXml(name)} · ${sub.length} samples</title><rect x="${x}" y="${y}" width="${w}" height="21" fill="hsl(${hue},86%,68%)"/><text x="${x + 4}" y="${y + 15}">${label}</text></g>`;
          return { x: x + w, svg: svg + rect + getBars(sub, depth + 1, x) };
        }, { x: left, svg: "" }).svg;
      };
      const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="${height}" font-family="monospace" font-size="12"><rect width="100%" height="100%" fill="#fff"/><text x="10" y="24" font-size="16">Bend · ${getXml(entryName)}</text><text x="10" y="45">${wasm.length} samples with WASM frames of ${traces.length} total · roots at bottom · hover for counts</text>${getBars(wasm, 0, 10)}</svg>`;
      writeFileSync(flame, svg, { flag: "wx" });
      console.log(`Wrote ${flame} from ${wasm.length} sampled stacks`);
    }
    return;
  }

  console.error("usage: bun tools/server.ts <load|edit|check|synth|compile|holes|remaining|diagnose|cost|hubs|why|suggest|next|profile|status|stop> [args]");
  process.exit(1);
};

// side effects

runCli().catch((error: unknown) => {
  console.error(error instanceof Error ? error.message : String(error));
  process.exit(1);
});
