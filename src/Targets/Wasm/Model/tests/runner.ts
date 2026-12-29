// The host of runner.bend's session for WasmTests.lean, in bun's engine: reads actions from stdin,
// and writes to stdout what the model gives for each. Each of them comes after its length in 4
// bytes, the lowest first. The action 0 starts a session with no instance, and gives no bytes. When
// the module traps or gives no request, the reply is 254 and the reason, which the harness takes as
// a run that got stuck, and a new session starts, which has none of the instances.
//
//   bun src/Targets/Wasm/Model/tests/runner.ts RUNNER.wasm

// imports

import { readFileSync, readSync, writeSync } from "node:fs";
import { getSession, getTurn, type Session } from "../../../../Session/host.ts";
import { getArgs } from "../../../../Shared/shared.ts";

// constants

const NEW = 0;
const BROKEN = 254;
const [STDIN, STDOUT] = [0, 1];

// functions

// the next size bytes of stdin, or fewer at its end
const getInput = (size: number): Buffer => {
  const bytes = Buffer.alloc(size);
  const got = readSync(STDIN, bytes, 0, size, null);
  if (got === 0 || got === size) return bytes.subarray(0, got);
  return Buffer.concat([bytes.subarray(0, got), getInput(size - got)]);
};

const writeAll = (bytes: Uint8Array): void => {
  const written = writeSync(STDOUT, bytes);
  if (written < bytes.length) writeAll(bytes.subarray(written));
};

const writeReply = (reply: Uint8Array): void => {
  const size = Buffer.alloc(4);
  size.writeUInt32LE(reply.length);
  writeAll(Buffer.concat([size, reply]));
};

// the actions from here on, up to the end of stdin
const serve = (module: WebAssembly.Module, session: Session): void => {
  const size = getInput(4);
  if (size.length === 0) return;
  const action = getInput(size.readUInt32LE());
  const isNew = action[0] === NEW;
  try {
    writeReply(isNew ? new Uint8Array() : getTurn(session, action));
    setImmediate(serve, module, isNew ? getSession(module) : session);
  } catch (error) {
    writeReply(Buffer.concat([Buffer.of(BROKEN), Buffer.from(String(error))]));
    setImmediate(serve, module, getSession(module));
  }
};

// side effects

const [wasm] = getArgs("RUNNER.wasm");
const module = new WebAssembly.Module(readFileSync(wasm));
serve(module, getSession(module));
