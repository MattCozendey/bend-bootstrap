// Coordinators for the tests of the host of a pair (Model/raw.ts), written by hand. The real one is a program that our compiler
// makes. Each of them is a machine that sends the numbers of Model/raw.bend.

// imports

import { getFieldBytes, getFields } from "../Model/fields.ts";
import type { End, Machine } from "../Model/machine.ts";
import { STOPS } from "../Model/raw.ts";

// types

// gives requests, gets their answers, and returns the end of the run
type Script = Generator<readonly number[], readonly number[], readonly number[]>;

// helpers: how many slots after that of main have a machine. isPatient: waits for the end of each call at its join
export type Options = { readonly helpers: number; readonly isPatient: boolean };

// what a coordinator saw: offers that a helper started, their results that main got, why the others fell, and whether it ran the
// ordinary program
export type Seen = { started: number; delivered: number; readonly falls: string[]; replays: number };

type Open = { readonly slot: number; readonly mark: number };

// constants

// the numbers of the operations of raw.bend
export const [OPEN, BYTE, PART, RUN, WAIT, COPY, FREE, CLOSE, ASK, REPLAY, OFFER, ENDED, UNTIL] = [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
] as const;
export const [REPLY, HALT] = [0, 1] as const;
const YIELD = 8;
// what a request of split.bend is, by its first byte
const [USER, CALL] = [0, 1] as const;

const MAIN = 0;

// functions

// the machine that runs a script. The script gets the size of the input first
export const getScripted = (script: (size: number) => Script): Machine => {
  let run: Script | undefined;
  let end: End = { kind: "trap" };
  return {
    isOpen: () => true,
    step: ([bytes = new Uint8Array()]) => {
      const numbers = getFields(bytes) ?? [];
      const isFirst = run === undefined;
      run ??= script(numbers[0] ?? 0);
      const { done, value } = isFirst ? run.next() : run.next(numbers);
      end = { kind: done ? "halt" : "reply", bytes: getFieldBytes(value) };
    },
    isDone: () => true,
    collect: () => end,
    read: () => undefined,
    stop: () => {},
  };
};

// a machine for main, whose requests become the first byte, and the address and the size of the rest, as the programs of a real
// pair do it by themselves
export const getPacketed = (machine: Machine): Machine => ({
  ...machine,
  collect: () => {
    const end = machine.collect();
    if (end.kind !== "reply") return end;
    // where a WASM module says that its request is
    const [from = 0] = new Uint32Array(machine.read([{ at: 0, size: 4 }])![0]!.buffer);
    return { kind: "reply", bytes: getFieldBytes([end.bytes[0]!, from + 1, end.bytes.length - 1]) };
  },
});

// the coordinator of split.bend in slot 0. The helper of each offer has a slot of its own, since work.bend ends after one call
export const getCoordinator = ({ helpers, isPatient }: Options, seen: Seen): Machine =>
  getScripted(function* (inputSize) {
    let top = 1;
    let next = 1;
    let open: Open | undefined;
    const fall = (why: string): void => {
      seen.falls.push(why);
      // a helper that a machine refused or lost is never replaced
      if (why !== "slow") next = helpers + 1;
    };
    const [, ...first] = yield [OPEN, MAIN, PART, 0, 0, inputSize, RUN, MAIN, WAIT, MAIN];
    let main: readonly number[] = first;
    for (;;) {
      const [stop = 0, size = 0, ...bytes] = main;
      if (stop === HALT) return [HALT, top, 0, size];
      if (stop !== REPLY) {
        seen.replays += 1;
        const [how = 0, length = 0] = yield [REPLAY];
        return how === HALT ? [HALT, top, 0, length] : [how];
      }
      const [tag, at = 0, length = 0] = getFields(Uint8Array.from(bytes)) ?? [];
      if (tag === USER) {
        const [has, answer = 0] = yield [COPY, MAIN, at, length, ASK, top, 0, length, FREE, top];
        if (has === 0) return [YIELD];
        main = yield [PART, top + 1, 0, answer, RUN, MAIN, FREE, top + 1, WAIT, MAIN];
        top += 2;
      } else if (tag === CALL) {
        const [yes, mark = 0] = yield [COPY, MAIN, at, length, OFFER, next];
        const argument = top;
        top += 1;
        const [isOpen] = yes === 1 && next <= helpers ? yield [OPEN, next] : [];
        if (isOpen === 0) fall("no machine");
        open = isOpen === 1 ? { slot: next, mark } : undefined;
        if (open !== undefined) {
          seen.started += 1;
          next += 1;
        }
        const launch = open === undefined ? [] : [PART, argument, 0, length, RUN, open.slot];
        main = yield [...launch, FREE, argument, RUN, MAIN, WAIT, MAIN];
      } else if (open === undefined) main = yield [RUN, MAIN, WAIT, MAIN];
      else {
        const { slot, mark } = open;
        open = undefined;
        const [isDone] = isPatient ? [1] : yield [UNTIL, slot, MAIN, mark];
        const [how = 0, value = 0] = isDone === 1 ? yield [WAIT, slot] : [];
        if (isDone === 1 && how === HALT) {
          seen.delivered += 1;
          main = yield [PART, top, 0, value, RUN, MAIN, FREE, top, CLOSE, slot, WAIT, MAIN];
          top += 1;
        } else {
          fall(isDone === 1 ? (STOPS[how] ?? `${how}`) : "slow");
          main = yield [CLOSE, slot, RUN, MAIN, WAIT, MAIN];
        }
      }
    }
  });
