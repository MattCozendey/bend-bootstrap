// Thin functional swarm host daemon + CLI client for src/demand.bend (demand.wasm).
//
// ALL kept state (front index/memo, proven solver session, per-def costs/hints, incremental
// compiler engine, and resumable fuel cursor) lives inside the live Bend WASM Session in memory.
// Zero TS-side disk caches or memo files.
//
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
//   bun tools/server.ts profile [--entry NAME] [--input FILE] [--runs N]
//   bun tools/server.ts status
//   bun tools/server.ts stop

// imports

import { existsSync, mkdirSync, readFileSync, realpathSync, unlinkSync, writeFileSync } from "node:fs";
import { createConnection, createServer, type Socket } from "node:net";
import { basename, dirname, join, relative, resolve } from "node:path";
import { getCounted, getCounts } from "../src/Compiler/bench/counters.ts";
import { getModule, getPieces, getSession, getStop, type Pieces, type Session } from "../src/Session/host.ts";
import { REPO } from "../src/Shared/shared.ts";
import { readBook, TERMS, TOKEN } from "../src/Solver/scripts/protocol.ts";
import { getTermText } from "../src/Solver/scripts/show.ts";

// types

type Bytes = Uint8Array<ArrayBuffer>;

type Sources = ReadonlyMap<string, Buffer>;

type DaemonState = {
  readonly session: Session;
  readonly pieces: Pieces;
  readonly rev: number;
  readonly entry: string;
  readonly wasmPath: string;
  readonly startedAt: number;
};

type ParsedArgs = {
  readonly flags: ReadonlyMap<string, string>;
  readonly positionals: readonly string[];
};

type Piece = { readonly kind: string; readonly index: number; readonly bytes: Bytes };

// constants

const CACHE_DIR = join(REPO, ".cache");
const SOCK_PATH = process.env.BEND_DEMAND_SOCK ?? join(CACHE_DIR, "bend-demand.sock");
const DEFAULT_WASM = process.env.BEND_DEMAND_WASM ?? join(REPO, "bin/demand.wasm");
const DEFAULT_ENTRY = join(REPO, "src/main.bend");
const SRC = realpathSync(join(REPO, "src"));
const BASE = realpathSync(join(REPO, "bend/bend2/base.bend"));
const BASE_NAME = "Base";
const ALL_HOSTS = [
  join(SRC, "Front/Host/impl.bend"),
  join(SRC, "Front/Host/float.bend"),
  join(SRC, "Front/Host/atomic.bend"),
] as const;
const IMPORT_RE = /^import\s+(\S+)/;
const SIZE_BYTES = 4;
const BLOCK = 32;
const NONE = new Uint8Array();
const NO_BLOCK = { pieces: Array.from({ length: BLOCK }, () => NONE), bytes: NONE };
const COUNTS_KIND: Readonly<Record<string, string>> = { F: "N", T: "P", X: "P", M: "P" };
const SCOPE_BYTE: Readonly<Record<string, number>> = { def: 0, file: 1, cone: 2, all: 3 };
const DEFAULT_FUEL = 65536;
const DEFAULT_TOP = 20;
const DEFAULT_SUGGEST_FUEL = 32;
const DEFAULT_PROFILE_RUNS = 5;
const DAEMON_WAIT_MS = 15000;
const DAEMON_POLL_MS = 50;

// Protocol tag bytes (client <-> daemon IPC)
const IPC_RAW = 0x01;
const IPC_COMPILE = 0x02;
const IPC_STATUS = 0x03;
const IPC_STOP = 0x04;
const IPC_LOAD_ENTRY = 0x05;

// Demand WASM reply tags
const [TAG_ACK, TAG_PART, TAG_LAST, TAG_ERR] = [65, 84, 77, 88] as const;
const NEXT_CMD = Uint8Array.of(78);
const HALT_CMD = Uint8Array.of(81);

// functions

const getU32LE = (n: number): Buffer => {
  const buf = Buffer.alloc(SIZE_BYTES);
  buf.writeUInt32LE(n >>> 0, 0);
  return buf;
};

const getLP = (bytes: Uint8Array): Buffer => Buffer.concat([getU32LE(bytes.length), bytes]);

const getLPText = (text: string): Buffer => getLP(Buffer.from(text, "utf8"));

const getFrame = (payload: Uint8Array): Buffer => Buffer.concat([getU32LE(payload.length), payload]);

const getLPString = (buf: Uint8Array, at: number): readonly [string, number] => {
  const view = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  const len = view.getUint32(at, true);
  const start = at + SIZE_BYTES;
  return [new TextDecoder().decode(buf.subarray(start, start + len)), start + len];
};

const getMany = <T>(
  count: number,
  at: number,
  step: (pos: number) => readonly [T, number],
  acc: readonly T[] = [],
): readonly [readonly T[], number] => {
  if (count <= 0) return [acc, at];
  const [item, next] = step(at);
  return getMany(count - 1, next, step, [...acc, item]);
};

// Source bundle builder (always includes all HOSTS files so edits introducing F32/atomic compile cleanly)
const getSourcesWith = (found: Sources, path: string): Sources => {
  const name = path === BASE ? BASE_NAME : path;
  if (found.has(name) || !existsSync(path)) return found;
  if (realpathSync(path) !== path) throw Error(`${path} is a link: import the file itself`);
  const text = readFileSync(path, "utf8");
  const lines = text
    .split("\n")
    .map((line) => line.trim())
    .filter((line) => line !== "" && !line.startsWith("#"));
  const end = lines.findIndex((line) => !IMPORT_RE.test(line));
  const imports = lines.slice(0, end < 0 ? lines.length : end).map((line) => IMPORT_RE.exec(line)?.[1] ?? "");
  return imports
    .map((to) => (to === BASE_NAME ? BASE : resolve(dirname(path), to)))
    .reduce(getSourcesWith, new Map([...found, [name, Buffer.from(text)]]));
};

const getLiveBundle = (entryFile: string): Buffer => {
  const entry = realpathSync(entryFile);
  const sources = getSourcesWith(new Map(), entry);
  const laws = join(dirname(entry), "LAWS.bend");
  if (basename(entry) === "PROOF.bend" && existsSync(laws) && !sources.has(laws)) {
    throw Error("PROOF.bend must import ./LAWS.bend");
  }
  const hostFound = ALL_HOSTS.reduce(getSourcesWith, new Map<string, Buffer>());
  const hostSources = [...hostFound]
    .filter(([name]) => name !== BASE_NAME)
    .map(([name, text]) => [relative(SRC, name), text] as const);
  const files = [...sources, ...hostSources];
  return Buffer.concat(files.flatMap(([name, text]) => [getLPText(name), getLP(text)]));
};

const getCompileReplies = (
  session: Session,
  firstCmd: Uint8Array,
  acc: readonly Bytes[] = [],
): readonly [readonly Bytes[], Bytes | undefined] => {
  const reply = getStop(session, acc.length === 0 ? firstCmd : NEXT_CMD).bytes;
  if (reply[0] === TAG_ERR) return [[], reply];
  if (reply[0] === TAG_LAST) return [[...acc, reply], undefined];
  if (reply[0] !== TAG_PART) return [[], Buffer.concat([Uint8Array.of(TAG_ERR), Buffer.from(`unexpected compile reply ${reply[0]}`)])];
  return getCompileReplies(session, firstCmd, [...acc, reply]);
};

// Daemon turn dispatcher (pure state transition returning next state + IPC response)
const getDaemonReply = (state: DaemonState, frame: Uint8Array): readonly [DaemonState, Uint8Array, boolean] => {
  const ipcTag = frame[0] ?? 0;
  const body = frame.subarray(1);
  if (ipcTag === IPC_STATUS) {
    const info = JSON.stringify({
      pid: process.pid,
      rev: state.rev,
      entry: state.entry,
      wasm: state.wasmPath,
      uptimeMs: Date.now() - state.startedAt,
      memoryPages: state.session.memory.buffer.byteLength / 65536,
      flatPages: state.session.flat.buffer.byteLength / 65536,
    });
    return [state, Buffer.from(info, "utf8"), false];
  }
  if (ipcTag === IPC_STOP) {
    const reply = getStop(state.session, HALT_CMD).bytes;
    return [state, reply, true];
  }
  if (ipcTag === IPC_LOAD_ENTRY) {
    const entry = new TextDecoder().decode(body);
    const bundle = getLiveBundle(entry);
    const reply = getStop(state.session, Buffer.concat([Uint8Array.of(76), bundle])).bytes;
    const nextRev = reply[0] === TAG_ACK && reply.length >= 5 ? new DataView(reply.buffer, reply.byteOffset).getUint32(1, true) : state.rev;
    return [{ ...state, pieces: getPieces(), rev: nextRev, entry: realpathSync(entry) }, reply, false];
  }
  if (ipcTag === IPC_COMPILE) {
    const [replies, err] = getCompileReplies(state.session, body);
    if (err !== undefined) return [state, err, false];
    const sent = Map.groupBy(
      replies.flatMap((reply) => {
        const view = new DataView(reply.buffer, reply.byteOffset, reply.byteLength);
        const collect = (at: number, acc: readonly Piece[]): readonly Piece[] => {
          if (at >= reply.length) return acc;
          const size = view.getUint32(at + 5, true);
          const end = at + 9 + size;
          const piece: Piece = {
            kind: String.fromCharCode(view.getUint8(at)),
            index: view.getUint32(at + 1, true),
            bytes: reply.slice(at + 9, end),
          };
          return collect(end, [...acc, piece]);
        };
        return collect(1, []);
      }),
      ({ kind }) => kind,
    );
    const nextPieces: Pieces = new Map(
      [...state.pieces].map(([kind, row]) => {
        const count = sent.get(COUNTS_KIND[kind] ?? "")?.at(-1)?.index ?? row.count;
        const changed = Map.groupBy(sent.get(kind) ?? [], ({ index }) => Math.floor(index / BLOCK));
        if (changed.size === 0) return [kind, { ...row, count }] as const;
        const blocks = [...changed].map(([k, news]) => {
          const { pieces: old } = row.blocks.get(k) ?? NO_BLOCK;
          const all = news.reduce((cur, { index, bytes }) => cur.with(index % BLOCK, bytes), old);
          return [k, { pieces: all, bytes: Buffer.concat(all) }] as const;
        });
        return [kind, { count, blocks: new Map([...row.blocks, ...blocks]) }] as const;
      }),
    );
    const wasm = getModule(nextPieces);
    return [{ ...state, pieces: nextPieces }, Buffer.concat([Uint8Array.of(TAG_LAST), wasm]), false];
  }
  if (ipcTag === IPC_RAW) {
    const reply = getStop(state.session, body).bytes;
    const isAck = reply[0] === TAG_ACK && reply.length >= 5;
    const nextRev = isAck ? new DataView(reply.buffer, reply.byteOffset).getUint32(1, true) : state.rev;
    return [{ ...state, rev: nextRev }, reply, false];
  }
  return [state, Buffer.concat([Uint8Array.of(TAG_ERR), Buffer.from("unknown IPC tag")]), false];
};

const tryUnlink = (path: string): void => {
  try {
    if (existsSync(path)) unlinkSync(path);
  } catch {
    // ignore cleanup races
  }
};

const runDaemon = (wasmPath: string, entryPath: string): void => {
  mkdirSync(dirname(SOCK_PATH), { recursive: true });
  tryUnlink(SOCK_PATH);
  const wasmModule = new WebAssembly.Module(readFileSync(wasmPath));
  const session = getSession(wasmModule);
  const initReply = existsSync(entryPath)
    ? getStop(session, Buffer.concat([Uint8Array.of(76), getLiveBundle(entryPath)])).bytes
    : Uint8Array.of(TAG_ACK, 0, 0, 0, 0);
  const initRev = initReply[0] === TAG_ACK && initReply.length >= 5 ? new DataView(initReply.buffer, initReply.byteOffset).getUint32(1, true) : 0;
  // Single linear holder for the live WASM session across sequential socket requests
  const box = {
    state: {
      session,
      pieces: getPieces(),
      rev: initRev,
      entry: existsSync(entryPath) ? realpathSync(entryPath) : "",
      wasmPath: realpathSync(wasmPath),
      startedAt: Date.now(),
    } as DaemonState,
  };
  const server = createServer((socket: Socket) => {
    const chunks: Buffer[] = [];
    const onData = (chunk: Buffer): void => {
      chunks.push(chunk);
      const joined = Buffer.concat(chunks);
      if (joined.length < SIZE_BYTES) return;
      const expected = joined.readUInt32LE(0);
      if (joined.length < SIZE_BYTES + expected) return;
      const frame = joined.subarray(SIZE_BYTES, SIZE_BYTES + expected);
      const [nextState, response, shouldStop] = getDaemonReply(box.state, frame);
      box.state = nextState;
      socket.end(getFrame(response), () => {
        if (shouldStop) {
          server.close();
          tryUnlink(SOCK_PATH);
          process.exit(0);
        }
      });
    };
    socket.on("data", onData);
  });
  server.listen(SOCK_PATH);
  process.on("SIGINT", () => {
    server.close();
    tryUnlink(SOCK_PATH);
    process.exit(0);
  });
  process.on("SIGTERM", () => {
    server.close();
    tryUnlink(SOCK_PATH);
    process.exit(0);
  });
};

// Socket client helpers
const trySendOnce = (payload: Uint8Array): Promise<Uint8Array | undefined> =>
  new Promise((resolvePromise) => {
    const socket = createConnection(SOCK_PATH);
    const chunks: Buffer[] = [];
    socket.on("error", () => resolvePromise(undefined));
    socket.on("connect", () => socket.write(getFrame(payload)));
    socket.on("data", (chunk: Buffer) => chunks.push(chunk));
    socket.on("end", () => {
      const joined = Buffer.concat(chunks);
      if (joined.length < SIZE_BYTES) {
        resolvePromise(undefined);
        return;
      }
      const len = joined.readUInt32LE(0);
      resolvePromise(joined.subarray(SIZE_BYTES, SIZE_BYTES + len));
    });
  });

const getWaitedReply = async (payload: Uint8Array, deadline: number): Promise<Uint8Array> => {
  const reply = await trySendOnce(payload);
  if (reply !== undefined) return reply;
  if (Date.now() >= deadline) throw Error(`demand daemon did not answer on ${SOCK_PATH}`);
  await Bun.sleep(DAEMON_POLL_MS);
  return getWaitedReply(payload, deadline);
};

const getReply = async (payload: Uint8Array, wasmPath: string, entryPath: string, autoStart = true): Promise<Uint8Array> => {
  const direct = await trySendOnce(payload);
  if (direct !== undefined) return direct;
  if (!autoStart) throw Error(`no demand daemon running on ${SOCK_PATH}`);
  if (!existsSync(wasmPath)) throw Error(`demand wasm not found at ${wasmPath} (pass --wasm or set BEND_DEMAND_WASM)`);
  Bun.spawn([process.execPath, import.meta.filename, "--daemon", "--wasm", wasmPath, "--entry", entryPath], {
    stdin: "ignore",
    stdout: "ignore",
    stderr: "ignore",
    detached: true,
  }).unref();
  return getWaitedReply(payload, Date.now() + DAEMON_WAIT_MS);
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
  const entryPath = resolve(flags.get("entry-file") ?? flags.get("entry") ?? DEFAULT_ENTRY);
  if (flags.get("daemon") === "true") {
    runDaemon(wasmPath, entryPath);
    return;
  }
  const [cmd = "", ...rest] = positionals;
  const t0 = performance.now();

  if (cmd === "status") {
    const reply = await getReply(Uint8Array.of(IPC_STATUS), wasmPath, entryPath, false);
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
    const file = resolve(rest[0] ?? DEFAULT_ENTRY);
    const reply = await getReply(Buffer.concat([Uint8Array.of(IPC_LOAD_ENTRY), Buffer.from(file, "utf8")]), wasmPath, file);
    failIfError(reply);
    const rev = new DataView(reply.buffer, reply.byteOffset).getUint32(1, true);
    console.log(`loaded ${file} (rev=${rev}) in ${(performance.now() - t0).toFixed(1)} ms`);
    return;
  }

  if (cmd === "edit") {
    const path = realpathSync(rest[0] ?? "");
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
    const payload = Buffer.concat([Uint8Array.of(IPC_COMPILE, 67), getU32LE(fuel), getLPText(entryName)]);
    const reply = await getReply(payload, wasmPath, entryPath);
    failIfError(reply);
    const wasm = reply.subarray(1);
    const outPath = flags.get("out");
    if (outPath !== undefined) writeFileSync(outPath, wasm);
    console.log(`compiled ${entryName} (${wasm.length} bytes)${outPath ? ` -> ${outPath}` : ""} in ${(performance.now() - t0).toFixed(1)} ms`);
    return;
  }

  if (cmd === "check") {
    const scopeName = flags.get("scope") ?? "def";
    const scopeByte = SCOPE_BYTE[scopeName];
    if (scopeByte === undefined) throw Error(`unknown scope: ${scopeName}`);
    const fuel = Number(flags.get("fuel") ?? DEFAULT_FUEL);
    const target = scopeName === "file" ? realpathSync(rest[0] ?? "") : (rest[0] ?? "");
    const payload = Buffer.concat([Uint8Array.of(IPC_RAW, 75, scopeByte), getU32LE(fuel), getLPText(target)]);
    const reply = await getReply(payload, wasmPath, entryPath);
    failIfError(reply);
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
    const elapsed = performance.now() - t0;
    if (reply[0] === 82) printCheckReply(reply, "next (check)", elapsed);
    else if (reply[0] === 83) printSynthReply(reply, elapsed);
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
      const kind = reply[pos] === 84 ? "?TODO" : "law";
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
    const path = realpathSync(rest[0] ?? "");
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
    const coneDefs = view.getUint32(5, true);
    const coneBytes = view.getUint32(9, true);
    const cCount = view.getUint32(13, true);
    const [costRows, p1] = getMany(cCount, 17, (pos) => {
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
    console.log(`cost ${target || "(all)"}: own_steps=${ownSteps} cone_defs=${coneDefs} cone_bytes=${coneBytes} in ${(performance.now() - t0).toFixed(1)} ms`);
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
    const inputPath = flags.get("input");
    const inputBytes: Bytes = inputPath !== undefined ? new Uint8Array(readFileSync(inputPath)) : new Uint8Array();
    const payload = Buffer.concat([Uint8Array.of(IPC_COMPILE, 67), getU32LE(fuel), getLPText(entryName)]);
    const reply = await getReply(payload, wasmPath, entryPath);
    failIfError(reply);
    const wasmBytes = reply.slice(1) as Bytes;
    // Observer rule: exact counts from instrumented copy; wall time ONLY from separate plain runs
    const counted = getCounted(wasmBytes);
    const inst = new WebAssembly.Instance(new WebAssembly.Module(counted.wasm), {});
    const exports = inst.exports as Session;
    const addr = exports.alloc(inputBytes.length) >>> 0;
    new Uint8Array(exports.memory.buffer).set(inputBytes, addr);
    exports.run(addr, inputBytes.length);
    const hits = getCounts(inst, counted);
    const byFn = counted.runs.reduce<
      ReadonlyMap<number, { readonly instrs: number; readonly words: number; readonly records: number; readonly closures: number; readonly frames: number }>
    >((map, run, idx) => {
      const n = hits[idx] ?? 0;
      if (n === 0) return map;
      const prev = map.get(run.fn) ?? { instrs: 0, words: 0, records: 0, closures: 0, frames: 0 };
      return new Map([
        ...map,
        [
          run.fn,
          {
            instrs: prev.instrs + n * run.all,
            words: prev.words + n * run.words,
            records: prev.records + n * run.cells.record,
            closures: prev.closures + n * run.cells.closure,
            frames: prev.frames + n * run.cells.frame,
          },
        ],
      ]);
    }, new Map());
    const totals = [...byFn.values()].reduce(
      (acc, cur) => ({
        instrs: acc.instrs + cur.instrs,
        words: acc.words + cur.words,
        records: acc.records + cur.records,
        closures: acc.closures + cur.closures,
        frames: acc.frames + cur.frames,
      }),
      { instrs: 0, words: 0, records: 0, closures: 0, frames: 0 },
    );
    const topFns = [...byFn.entries()].sort(([, a], [, b]) => b.instrs - a.instrs).slice(0, 15);
    console.log("=== Exact Counts (instrumented copy; wall time NEVER measured here) ===");
    console.log(`instructions: ${totals.instrs}  words: ${totals.words}  cells: records=${totals.records} closures=${totals.closures} frames=${totals.frames}`);
    topFns.forEach(([fn, stat]) => {
      const pct = totals.instrs === 0 ? "0.0" : ((100 * stat.instrs) / totals.instrs).toFixed(1);
      console.log(`  ${pct.padStart(5)}%  ${String(stat.instrs).padStart(12)} instrs  ${String(stat.words).padStart(10)} words  ${counted.names.get(fn) ?? `fn#${fn}`}`);
    });
    const plainMod = new WebAssembly.Module(wasmBytes);
    const times = Array.from({ length: Math.max(runs, 1) }, () => {
      const s = getSession(plainMod);
      const runT0 = performance.now();
      getStop(s, inputBytes);
      return performance.now() - runT0;
    }).sort((a, b) => a - b);
    const median = times[Math.floor(times.length / 2)] ?? 0;
    console.log(`=== Plain-Module Wall Time (${times.length} separate uninstrumented runs) ===`);
    console.log(`median: ${median.toFixed(2)} ms  (min=${(times[0] ?? 0).toFixed(2)} ms, max=${(times.at(-1) ?? 0).toFixed(2)} ms)`);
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
