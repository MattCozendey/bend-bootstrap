// The host of a pair. raw.bend beside this file says what each operation does, and this file does the same with real machines.

// imports

import { type Choice, WAIT_PER_RUN } from "./choice.ts";
import { getFieldBytes, getFields } from "./fields.ts";
import type { Bytes, End, Machine } from "./machine.ts";

// types

// roles: what makes the machine of each slot. ordinary: the same for the program of the replay. ask: sends a request to the
// user, and gives the response, or undefined when there is none
export type Plan = {
  readonly coordinator: () => Machine;
  readonly roles: readonly (() => Machine)[];
  readonly ordinary: () => Machine;
  readonly input: Bytes;
  readonly ask: (request: Uint8Array) => Bytes | undefined;
  readonly choose: Choice;
  // gets the end of a coordinator that ended without a result, before the ordinary program runs in its place
  readonly onFall?: (end: End["kind"]) => void;
};

// how a run ends
export type Outcome =
  { readonly kind: "halt"; readonly bytes: Bytes } | { readonly kind: Exclude<End["kind"], "halt" | "reply" | "lost"> | "yield" | "not_done" };

// one request that was sent, and its response
type Asked = { readonly request: Uint8Array; readonly response: Bytes | undefined };

// state: new until its first step, whose end makes its memory readable. started: when its last step started. ran: how long its
// earlier steps took, up to the wait for each one, in ms
type Slot = { readonly machine: Machine; state: "new" | "idle" | "busy" | "over"; started: number; ran: number };

type Host = {
  readonly plan: Plan;
  readonly slots: Map<number, Slot>;
  readonly held: Map<number, Bytes>;
  readonly asked: Asked[];
  // by the mark of each offer: how long each slot had run at that time, in ms
  readonly marks: ReadonlyMap<number, number>[];
  // how the last replay ended, and how many requests had been sent then
  replayed: { readonly count: number; readonly end: Outcome } | undefined;
  top: number;
  input: Uint8Array[];
  // the bytes after the last part of the input, which become one part
  bytes: number[];
};

// constants

// how many numbers each operation has, by its own number
const SIZES: readonly number[] = [1, 1, 3, 1, 1, 3, 1, 1, 3, 0, 1, 1, 3];
// how a program stopped, by its number
export const STOPS = ["reply", "halt", "out_of_memory", "out_of_stack", "refused", "no_result", "trap", "not_done", "yield", "lost"] as const;
const UNSUPPORTED = { kind: "unsupported" } as const;

// functions

const getTaken = ({ held }: Host, handle: number, at: number, size: number): Bytes | undefined => {
  const bytes = held.get(handle);
  return bytes !== undefined && at + size <= bytes.length ? bytes.subarray(at, at + size) : undefined;
};

const hold = (host: Host, bytes: Bytes): void => {
  host.held.set(host.top, bytes);
  host.top += 1;
};

// what an end answers. The bytes of a result get a new handle
const getStop = (host: Host, end: End | Outcome): readonly number[] | undefined => {
  if (end.kind === "unsupported") return undefined;
  if (end.kind === "halt") hold(host, end.bytes);
  const stop = STOPS.indexOf(end.kind);
  return "bytes" in end ? (end.kind === "halt" ? [stop, end.bytes.length] : [stop, end.bytes.length, ...end.bytes]) : [stop];
};

// sends the request, and gives the response
const getResponse = (plan: Plan, asked: Asked[], request: Uint8Array): Bytes | undefined => {
  const response = plan.ask(request);
  asked.push({ request, response });
  return response;
};

// ends the run without an outcome, since the loss of a machine that has no other in its place says nothing about the program
const failLost = (text: string): never => {
  throw Error(`a lost machine: ${text}`);
};

const getReplay = ({ plan, asked }: Host): Outcome => {
  const old = [...asked];
  const machine = plan.ordinary();
  try {
    let input = plan.input;
    for (let count = 0; ; count += 1) {
      machine.step([input]);
      const end = machine.collect();
      const saved = old[count];
      if (end.kind === "halt" && saved !== undefined) return UNSUPPORTED;
      if (end.kind === "lost") return failLost(end.text);
      if (end.kind !== "reply") return end;
      if (saved !== undefined && Buffer.compare(saved.request, end.bytes) !== 0) return UNSUPPORTED;
      const response = saved === undefined ? getResponse(plan, asked, end.bytes) : saved.response;
      if (response === undefined) return count + 1 < old.length ? UNSUPPORTED : { kind: "yield" };
      input = response;
    }
  } finally {
    machine.stop();
  }
};

// the end of the ordinary program. After a replay it is the same as long as nobody sent a request
const getOrdinaryEnd = (host: Host): Outcome => {
  if (host.replayed?.count !== host.asked.length) {
    const end = getReplay(host);
    host.replayed = { count: host.asked.length, end };
  }
  return host.replayed!.end;
};

const flushBytes = (host: Host): void => {
  if (host.bytes.length > 0) host.input.push(Uint8Array.from(host.bytes));
  host.bytes = [];
};

const getSlot = ({ slots }: Host, slot: number, ...states: readonly Slot["state"][]): Slot | undefined => {
  const found = slots.get(slot);
  return found !== undefined && states.includes(found.state) ? found : undefined;
};

const stop = (slot: Slot): void => {
  if (slot.state !== "over") slot.machine.stop();
  slot.state = "over";
};

// by the number of each operation: what it answers, or undefined when it has no meaning
const OPERATIONS: readonly ((host: Host, a: number, b: number, c: number) => readonly number[] | undefined)[] = [
  // open
  ({ plan, slots }, slot) => {
    if (slots.has(slot)) return undefined;
    const machine = plan.roles[slot]?.();
    if (machine === undefined) return [0];
    if (!machine.isOpen()) {
      machine.stop();
      return [0];
    }
    slots.set(slot, { machine, state: "new", started: 0, ran: 0 });
    return [1];
  },
  // byte
  ({ bytes }, byte) => {
    if (byte >= 256) return undefined;
    bytes.push(byte);
    return [];
  },
  // part
  (host, handle, at, size) => {
    const bytes = getTaken(host, handle, at, size);
    if (bytes === undefined) return undefined;
    flushBytes(host);
    host.input.push(bytes);
    return [];
  },
  // run
  (host, slot) => {
    const found = getSlot(host, slot, "new", "idle");
    if (found === undefined) return undefined;
    found.state = "busy";
    found.started = performance.now();
    flushBytes(host);
    found.machine.step(host.input);
    host.input = [];
    return [];
  },
  // wait
  (host, slot) => {
    const found = getSlot(host, slot, "busy");
    if (found === undefined) return undefined;
    const end = found.machine.collect();
    found.ran += performance.now() - found.started;
    found.state = "idle";
    if (end.kind !== "reply") stop(found);
    return getStop(host, end);
  },
  // copy: the one place where values leave a machine
  (host, slot, at, size) => {
    const [bytes] = getSlot(host, slot, "idle")?.machine.read([{ at, size }]) ?? [];
    if (bytes === undefined) return undefined;
    hold(host, bytes);
    return [];
  },
  // free
  ({ held }, handle) => (held.delete(handle) ? [] : undefined),
  // close
  (host, slot) => {
    const found = getSlot(host, slot, "new", "idle", "busy", "over");
    if (found === undefined) return undefined;
    stop(found);
    return [];
  },
  // ask
  (host, handle, at, size) => {
    const request = getTaken(host, handle, at, size);
    if (request === undefined) return undefined;
    const response = getResponse(host.plan, host.asked, request);
    if (response === undefined) return [0];
    hold(host, response);
    return [1, response.length];
  },
  // replay
  (host) => getStop(host, getOrdinaryEnd(host)),
  // offer
  ({ plan, slots, marks }, slot) => {
    marks.push(new Map(Array.from(slots, ([other, { ran }]) => [other, ran])));
    return [plan.choose(slot) ? 1 : 0, marks.length - 1];
  },
  // ended
  (host, slot) => [getSlot(host, slot, "busy")?.machine.isDone(0) ? 1 : 0],
  // until
  (host, slot, main, mark) => {
    const limit = Math.max(0, (host.slots.get(main)?.ran ?? 0) - (host.marks[mark]?.get(main) ?? 0)) * WAIT_PER_RUN;
    return [getSlot(host, slot, "busy")?.machine.isDone(limit) ? 1 : 0];
  },
];

// does the operations of a request, and gives their answers
const getAnswers = (host: Host, numbers: readonly number[] | undefined): readonly number[] | undefined => {
  if (numbers === undefined) return undefined;
  const out: number[] = [];
  for (let at = 0; at < numbers.length; ) {
    const [which = 0, a = 0, b = 0, c = 0] = numbers.slice(at, at + 4);
    const size = SIZES[which];
    if (size === undefined || at + size >= numbers.length) return undefined;
    const answers = OPERATIONS[which]!(host, a, b, c);
    if (answers === undefined) return undefined;
    // one by one, since a request of a program may have more bytes than a call has room for
    answers.forEach((n) => out.push(n));
    at += 1 + size;
  }
  return out;
};

const getEnd = (host: Host, numbers: readonly number[] | undefined): Outcome => {
  const [which = 0, handle = 0, at = 0, size = 0] = numbers ?? [];
  const kind = STOPS[which];
  if (kind === "halt" && numbers?.length === 4) {
    const bytes = getTaken(host, handle, at, size);
    return bytes === undefined ? UNSUPPORTED : { kind, bytes };
  }
  return numbers?.length !== 1 || kind === undefined || kind === "halt" || kind === "reply" || kind === "lost" ? UNSUPPORTED : { kind };
};

// the end of the run with the coordinator, or nothing when that ended without a result. All machines are gone then, and all values
const getCoordinated = (host: Host): Outcome | undefined => {
  const { plan } = host;
  const coordinator = plan.coordinator();
  try {
    let answers: readonly number[] | undefined = [plan.input.length];
    while (answers !== undefined) {
      coordinator.step([getFieldBytes(answers)]);
      const end = coordinator.collect();
      if (end.kind === "halt") return getEnd(host, getFields(end.bytes));
      if (end.kind === "lost") return failLost(end.text);
      if (end.kind !== "reply") {
        plan.onFall?.(end.kind);
        return undefined;
      }
      answers = getAnswers(host, getFields(end.bytes));
    }
    return UNSUPPORTED;
  } finally {
    coordinator.stop();
    host.slots.forEach(stop);
    host.held.clear();
  }
};

// runs the pair, and gives how it ended
export const getOutcome = (plan: Plan): Outcome => {
  const host: Host = { plan, slots: new Map(), held: new Map([[0, plan.input]]), asked: [], marks: [], replayed: undefined, top: 1, input: [], bytes: [] };
  const end = getCoordinated(host);
  if (end !== undefined) return end;
  const last = host.asked.at(-1);
  return last !== undefined && last.response === undefined ? { kind: "yield" } : getOrdinaryEnd(host);
};
