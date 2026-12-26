// The host of runner.bend's session for WasmTests.lean, in bun's engine: reads actions from stdin,
// and writes to stdout what the model gives for each. Each of them comes after its length in 4
// bytes, the lowest first. The action N starts a session with no instance, and gives no bytes. When
// the module traps or gives no request, the reply is 254 and the reason, which the harness takes as
// a run that got stuck, and a new session starts, which has none of the instances.
//
//   bun src/Wasm/tests/runner.ts RUNNER.wasm

// imports

import { readFileSync, readSync, writeSync } from "node:fs";
import { getArgs } from "../../Shared/shared.ts";
import { getSession, getTurn, type Session } from "../../Session/host.ts";

// constants

const NEW = "N".charCodeAt(0);
const BROKEN = 254;
const [STDIN, STDOUT] = [0, 1];

// functions

// the next size bytes of stdin; none at its end
const getInput = (size: number): Uint8Array | undefined => {
  const bytes = new Uint8Array(size);
  let at = 0;
  while (at < size) {
    const got = readSync(STDIN, bytes, at, size - at, null);
    if (got === 0) return undefined;
    at += got;
  }
  return bytes;
};

const writeReply = (bytes: Uint8Array): void => {
  const reply = new Uint8Array(4 + bytes.length);
  new DataView(reply.buffer).setUint32(0, bytes.length, true);
  reply.set(bytes, 4);
  let at = 0;
  while (at < reply.length) at += writeSync(STDOUT, reply, at);
};

// what the session gives for the action, or why it gives nothing
const tryTurn = (session: Session, action: Uint8Array): Uint8Array | Error => {
  try {
    return getTurn(session, action);
  } catch (error) {
    return error instanceof Error ? error : Error(String(error));
  }
};

// side effects

const [wasm] = getArgs("RUNNER.wasm");
const module = new WebAssembly.Module(readFileSync(wasm));
let session = getSession(module);
while (true) {
  const size = getInput(4);
  const action = size && getInput(new DataView(size.buffer).getUint32(0, true));
  if (action === undefined) break;
  if (action[0] === NEW) {
    session = getSession(module);
    writeReply(new Uint8Array());
    continue;
  }
  const reply = tryTurn(session, action);
  if (reply instanceof Error) {
    session = getSession(module);
    writeReply(Buffer.concat([Uint8Array.of(BROKEN), Buffer.from(reply.message)]));
  } else writeReply(reply);
}
