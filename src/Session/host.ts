// imports

import type { ProfileSpan, SpanKind } from "./flamegraph.ts";

// types

export type SessionExports = {
  readonly memory: WebAssembly.Memory;
  readonly alloc: (len: number) => number;
  readonly run: (ptr: number, len: number) => number;
};

export type SessionStatus = "halt" | "out_of_memory" | "no_result" | "do" | "unknown";

export type TurnResult = {
  readonly status: SessionStatus;
  readonly statusCode: number;
  readonly payload: Uint8Array;
  readonly span: ProfileSpan;
};

export type SessionRunResult = {
  readonly status: SessionStatus;
  readonly requests: readonly Uint8Array[];
  readonly finalOutput: Uint8Array;
  readonly spans: readonly ProfileSpan[];
};

export type AgentTurnRequest = {
  readonly agentId: number;
  readonly originId: number;
  readonly kind: SpanKind;
  readonly payload: Uint8Array;
};

// constants

const STATUS_HALT = 0;
const STATUS_OOM = 1;
const STATUS_NO_RESULT = 2;
const STATUS_DO = 3;

// functions

// Instantiates a compiled Bend2 Wasm 3.0 session module exposing the 3-export
// ABI (`memory`, `alloc`, `run` with status 0..3).
export const getSessionInstance = (wasmBytes: Uint8Array): SessionExports => {
  const mod = new WebAssembly.Module(new Uint8Array(wasmBytes));
  const inst = new WebAssembly.Instance(mod);
  return {
    memory: inst.exports.memory as WebAssembly.Memory,
    alloc: inst.exports.alloc as (len: number) => number,
    run: inst.exports.run as (ptr: number, len: number) => number,
  };
};

// Runs a single turn (`alloc` + copy input + `run` + read `(ptr, len)` at
// `mem[0..8]`) against a live Wasm session instance, preserving resident heap
// state and capturing a flamegraph `ProfileSpan`.
export const getSessionTurn = (
  exports: SessionExports,
  input: Uint8Array,
  agentId = 0,
  spanId = 0,
  originId = 0,
  kind: SpanKind = 0,
): TurnResult => {
  const memBefore = exports.memory.buffer.byteLength;
  const t0 = performance.now();
  const ptr = exports.alloc(input.length);
  if (input.length > 0 && ptr === 0) {
    const ticks = Math.max(1, Math.round((performance.now() - t0) * 1000));
    return {
      status: "out_of_memory",
      statusCode: STATUS_OOM,
      payload: new Uint8Array(0),
      span: { agentId, spanId, parentSpan: 0, originId, kind, ticks, allocBytes: 0 },
    };
  }
  if (input.length > 0) {
    new Uint8Array(exports.memory.buffer, ptr, input.length).set(input);
  }
  const statusCode = exports.run(ptr, input.length);
  const ticks = Math.max(1, Math.round((performance.now() - t0) * 1000));
  const memAfter = exports.memory.buffer.byteLength;
  const view = new DataView(exports.memory.buffer);
  const outPtr = view.getUint32(0, true);
  const outLen = view.getUint32(4, true);
  const status: SessionStatus =
    statusCode === STATUS_HALT
      ? "halt"
      : statusCode === STATUS_OOM
        ? "out_of_memory"
        : statusCode === STATUS_NO_RESULT
          ? "no_result"
          : statusCode === STATUS_DO
            ? "do"
            : "unknown";
  const payload =
    status === "halt" || status === "do"
      ? new Uint8Array(exports.memory.buffer.slice(outPtr, outPtr + outLen))
      : new Uint8Array(0);
  return {
    status,
    statusCode,
    payload,
    span: {
      agentId,
      spanId,
      parentSpan: 0,
      originId,
      kind,
      ticks,
      allocBytes: Math.max(0, memAfter - memBefore),
    },
  };
};

// Executes a full interactive `status = 3` (`Do` / `Halt`) session loop from
// an initial input until `Halt`, error, or `maxTurns`, keeping the Wasm heap
// resident across every turn and returning the complete trace and profile spans.
export const getSessionRun = (
  wasmBytes: Uint8Array,
  initialInput: Uint8Array,
  getReply: (request: Uint8Array, turn: number) => Uint8Array | undefined,
  agentId = 0,
  maxTurns = 10_000,
): SessionRunResult => {
  const exports = getSessionInstance(wasmBytes);
  const step = (
    input: Uint8Array,
    turn: number,
    requests: readonly Uint8Array[],
    spans: readonly ProfileSpan[],
  ): SessionRunResult => {
    const res = getSessionTurn(exports, input, agentId, turn, 0, 0);
    const nextSpans = [...spans, res.span];
    if (res.status !== "do") {
      return { status: res.status, requests, finalOutput: res.payload, spans: nextSpans };
    }
    const nextRequests = [...requests, res.payload];
    if (turn + 1 >= maxTurns) {
      return { status: "do", requests: nextRequests, finalOutput: res.payload, spans: nextSpans };
    }
    const reply = getReply(res.payload, turn);
    return reply === undefined
      ? { status: "do", requests: nextRequests, finalOutput: res.payload, spans: nextSpans }
      : step(reply, turn + 1, nextRequests, nextSpans);
  };
  return step(initialInput, 0, [], []);
};

// Multiplexes turns from multiple concurrent agent streams through one shared
// live Wasm session instance, tagging each turn's `ProfileSpan` with its agent.
export const getMultiAgentSession = (
  wasmBytes: Uint8Array,
  turns: readonly AgentTurnRequest[],
): readonly TurnResult[] => {
  const exports = getSessionInstance(wasmBytes);
  return turns.map((turn, idx) =>
    getSessionTurn(exports, turn.payload, turn.agentId, idx, turn.originId, turn.kind),
  );
};
