// The coordinator and the machines for many.bend: the bytes between a role and its coordinator (role.bend), and how many steps
// and requests a number of calls takes.

// imports

import { getFieldBytes, getFields } from "../Model/fields.ts";
import type { Bytes, Machine } from "../Model/machine.ts";
import { BYTE, COPY, FREE, getScripted, HALT, OPEN, PART, REPLY, RUN, WAIT } from "./coordinator.ts";

// types

// a value in the memory of a role, by the key of its block
type Site = { readonly at: number; readonly size: number };

// a call or its answer, by its ticket
type Note = { readonly ticket: number; readonly key: number };

type Message = { readonly notes: readonly Note[]; readonly sites: ReadonlyMap<number, Site> };

// steps: of each role. requests: of the coordinator to its host
export type Work = { readonly steps: [number, number]; requests: number };

// constants

const [MAIN, HELPER] = [0, 1] as const;
// the last words, the notes and the commands of role.bend that many.bend knows
const [GO, WAITING] = [7, 3] as const;
const [FORK, READY] = [2, 4] as const;
const [BEGIN, SUBMIT, VALUE] = [1, 3, 7] as const;
const PAGE = 65536;
const MOST_PAGES = 4096;

// functions

// the first number of some bytes, and those after it
const cutField = (bytes: Uint8Array): readonly [number, Uint8Array] => {
  const size = bytes.findIndex((byte) => byte < 128) + 1;
  const [number] = getFields(bytes.subarray(0, size)) ?? [];
  if (number === undefined) throw Error("a role sent no number");
  return [number, bytes.subarray(size)];
};

const cutSized = (bytes: Uint8Array): readonly [Uint8Array, Uint8Array] => {
  const [size, rest] = cutField(bytes);
  if (size > rest.length) throw Error("a role sent too few bytes");
  return [rest.subarray(0, size), rest.subarray(size)];
};

// the entries of a message, which are its bytes after the head: address, size, and the numbers of its own head
const getEntries = (bytes: Uint8Array): readonly (readonly [number, number, readonly number[]])[] => {
  const entries: (readonly [number, number, readonly number[]])[] = [];
  for (let rest = bytes; rest.length > 0; ) {
    const [at, afterAt] = cutField(rest);
    const [size, afterSize] = cutField(afterAt);
    const [head, end] = cutSized(afterSize);
    entries.push([at, size, getFields(head) ?? []]);
    rest = end;
  }
  return entries;
};

// where the bytes are in the memory of a machine
const findBytes = (machine: Machine, bytes: Uint8Array): number => {
  for (let pages = 1; pages <= MOST_PAGES; pages *= 2) {
    const [memory] = machine.read([{ at: 0, size: pages * PAGE }]) ?? [];
    const at = memory === undefined ? -1 : Buffer.from(memory.buffer).indexOf(bytes);
    if (at >= 0) return at;
  }
  throw Error("the message of a role is not in its memory");
};

// a machine for a role of many.bend: its messages without the values after them, and with the addresses of those
export const getPlaced = (machine: Machine): Machine => ({
  ...machine,
  collect: () => {
    const end = machine.collect();
    if (end.kind !== "reply") return end;
    const [message, values] = cutSized(end.bytes);
    const from = values.length === 0 ? 0 : findBytes(machine, end.bytes) + end.bytes.length - values.length;
    const [head, entries] = cutSized(message);
    const placed = getEntries(entries).flatMap(([at, size, numbers]) => [from + at, size, getFieldBytes(numbers).length, ...numbers]);
    return { kind: "reply", bytes: new Uint8Array(Buffer.concat([getFieldBytes([head.length]), head, getFieldBytes(placed)])) };
  },
});

// a message whose last word and notes must be these
const readMessage = (bytes: Uint8Array, last: number, tag: number): Message => {
  const [head, entries] = cutSized(bytes);
  const [first, ...rest] = getFields(head) ?? [];
  // a wait says how many calls it waits for, and many.bend waits for any
  const numbers = last === WAITING ? rest.slice(1) : rest;
  const notes = Array.from({ length: numbers.length / 3 }, (_, k) => numbers.slice(3 * k, 3 * k + 3) as [number, number, number]);
  if (first !== last || notes.some(([word]) => word !== tag)) throw Error("a role of many.bend sent another message");
  return {
    notes: notes.map(([, ticket, key]) => ({ ticket, key })),
    sites: new Map(getEntries(entries).map(([at, size, [key = -1]]) => [key, { at, size }])),
  };
};

const getByteOperations = (numbers: readonly number[]): readonly number[] => Array.from(getFieldBytes(numbers)).flatMap((byte) => [BYTE, byte]);

// The coordinator of both roles of many.bend: the helper gets at most so many calls in a step, and main all the answers of a step at
// once
export const getManyCoordinator = (most: number, work: Work): Machine =>
  getScripted(function* (inputSize) {
    let top = 1;
    const ask = function* (operations: readonly number[]): Generator<readonly number[], readonly number[], readonly number[]> {
      work.requests += 1;
      return yield operations;
    };
    const getRun = (role: number): readonly number[] => {
      work.steps[role] = work.steps[role]! + 1;
      return [RUN, role, WAIT, role];
    };
    // the operations that copy the values of a message out of a role, and their handles
    const getCopies = (role: number, { notes, sites }: Message): { readonly copies: readonly number[]; readonly handles: readonly number[] } => {
      const handles = notes.map((_, k) => top + k);
      top += notes.length;
      return {
        copies: notes.flatMap(({ key }) => {
          const { at, size } = sites.get(key)!;
          return [COPY, role, at, size];
        }),
        handles,
      };
    };
    // a row of commands with these values, which nobody needs after it
    const getRow = (role: number, tag: number, notes: readonly Note[], handles: readonly number[]): readonly number[] => [
      ...notes.flatMap(({ ticket }, k) => [...getByteOperations([tag, ticket, ticket, 1, ticket, 0, 8]), PART, handles[k]!, 0, 8]),
      ...getByteOperations([0]),
      ...handles.flatMap((handle) => [FREE, handle]),
      ...getRun(role),
    ];
    const read = ([stop, size, ...bytes]: readonly number[], last: number, tag: number): Message => {
      if (stop !== REPLY || bytes.length !== size) throw Error(`a role of many.bend stopped with ${stop}`);
      return readMessage(Uint8Array.from(bytes), last, tag);
    };
    const [, , ...begun] = yield* ask([
      ...[OPEN, MAIN, OPEN, HELPER],
      ...getByteOperations([MAIN, BEGIN, inputSize]),
      ...[PART, 0, 0, inputSize],
      ...getRun(MAIN),
    ]);
    const offers = read(begun, WAITING, FORK);
    const calls = getCopies(MAIN, offers);
    // the first input of the helper starts with its role
    let before = [...calls.copies, ...getByteOperations([HELPER])];
    for (let at = 0; at < offers.notes.length; at += most) {
      const row = getRow(HELPER, SUBMIT, offers.notes.slice(at, at + most), calls.handles.slice(at, at + most));
      const answers = read(yield* ask([...before, ...row]), GO, READY);
      before = [];
      const values = getCopies(HELPER, answers);
      const [stop, size = 0, ...bytes] = yield* ask([...values.copies, ...getRow(MAIN, VALUE, answers.notes, values.handles)]);
      if (stop === HALT) return [HALT, top, 0, size];
      read([stop ?? -1, size, ...bytes], WAITING, FORK);
    }
    throw Error("main of many.bend waits for nothing");
  });
