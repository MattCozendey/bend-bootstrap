// raw.ts: what the host of a pair does with operations that have a meaning and with those that have none, as Model/raw.bend says
// it. It needs no program and no GPU.
//
//   bun src/Targets/Pair/tests/raw.ts

// imports

import { chooseAll } from "../Model/choice.ts";
import type { End, Machine } from "../Model/machine.ts";
import { getOutcome, type Outcome, type Plan } from "../Model/raw.ts";
import { ASK, BYTE, CLOSE, COPY, FREE, getScripted, OPEN, PART, REPLAY, RUN, WAIT } from "./coordinator.ts";
import { getFixed } from "./modules.ts";

// types

type Test = {
  readonly label: string;
  // the requests of the coordinator, and the end that it gives after them
  readonly requests: readonly (readonly number[])[];
  readonly end: readonly number[];
  // the bytes of a result as text, or the name of another end
  readonly want: string;
  readonly ordinary?: readonly End[];
  // the requests that the user must have got
  readonly said?: readonly string[];
};

// constants

const INPUT = new Uint8Array(Buffer.from("input"));
const MEMORY = new Uint8Array(Buffer.from("memory"));
const ALL = [1, 0, 0, INPUT.length];
const STARTED = [OPEN, 0, RUN, 0, WAIT, 0];
const NONE = "unsupported";

const getReply = (text: string): End => ({ kind: "reply", bytes: new Uint8Array(Buffer.from(text)) });

const TESTS: readonly Test[] = [
  { label: "the input is handle 0", requests: [], end: ALL, want: "input" },
  { label: "a part of a handle", requests: [], end: [1, 0, 1, 3], want: "npu" },
  { label: "a copy, and the handle after a free of another one", requests: [[...STARTED, COPY, 0, 1, 4, FREE, 0]], end: [1, 1, 0, 4], want: "emor" },
  { label: "a copy stays after the end of its machine", requests: [[...STARTED, COPY, 0, 0, 6, RUN, 0, WAIT, 0, CLOSE, 0]], end: [1, 1, 0, 6], want: "memory" },
  { label: "each new handle is one more, after a free too", requests: [[...STARTED, COPY, 0, 0, 1, FREE, 1, COPY, 0, 1, 1]], end: [1, 2, 0, 1], want: "e" },
  { label: "a slot that nobody waits for", requests: [[OPEN, 1, RUN, 1]], end: ALL, want: "input" },
  { label: "a request of main to the user", requests: [[ASK, 0, 0, 2]], end: [1, 1, 0, 3], want: "re:", said: ["in"] },
  { label: "an end by its number", requests: [], end: [5], want: "no_result" },
  { label: "free of an unknown handle", requests: [[FREE, 1]], end: ALL, want: NONE },
  { label: "free twice", requests: [[FREE, 0], [FREE, 0]], end: [5], want: NONE },
  { label: "a part after free", requests: [[FREE, 0, PART, 0, 0, 1]], end: [5], want: NONE },
  { label: "a result after free", requests: [[FREE, 0]], end: ALL, want: NONE },
  { label: "a part after its end", requests: [[PART, 0, 3, 3]], end: ALL, want: NONE },
  { label: "a result after its end", requests: [], end: [1, 0, 0, 6], want: NONE },
  { label: "a request to the user after its end", requests: [[ASK, 0, 5, 1]], end: ALL, want: NONE, said: [] },
  { label: "no byte", requests: [[BYTE, 256]], end: ALL, want: NONE },
  { label: "open twice", requests: [[OPEN, 0, OPEN, 0]], end: ALL, want: NONE },
  { label: "open after close", requests: [[OPEN, 0, CLOSE, 0, OPEN, 0]], end: ALL, want: NONE },
  { label: "run before open", requests: [[RUN, 0]], end: ALL, want: NONE },
  { label: "run twice", requests: [[OPEN, 0, RUN, 0, RUN, 0]], end: ALL, want: NONE },
  { label: "wait without a step", requests: [[OPEN, 0, WAIT, 0]], end: ALL, want: NONE },
  { label: "close before open", requests: [[CLOSE, 0]], end: ALL, want: NONE },
  { label: "a copy before the first step", requests: [[OPEN, 0, COPY, 0, 0, 1]], end: ALL, want: NONE },
  { label: "a copy while the step runs", requests: [[OPEN, 0, RUN, 0, COPY, 0, 0, 1]], end: ALL, want: NONE },
  { label: "a copy after the end of the memory", requests: [[...STARTED, COPY, 0, 6, 1]], end: ALL, want: NONE },
  { label: "a copy from a machine that ended", requests: [[...STARTED, RUN, 0, WAIT, 0, COPY, 0, 0, 1]], end: ALL, want: NONE },
  { label: "an operation that is not there", requests: [[13, 0, 0, 0]], end: ALL, want: NONE },
  { label: "an operation without its numbers", requests: [[PART, 0, 0]], end: ALL, want: NONE },
  { label: "the end of a lost machine", requests: [], end: [9], want: NONE },
  { label: "no end", requests: [], end: [], want: NONE },
  { label: "a replay with a result", requests: [[REPLAY]], end: [1, 1, 0, 2], want: "ok", ordinary: [{ kind: "halt", bytes: new Uint8Array(Buffer.from("ok")) }], said: [] },
  {
    label: "a replay sends old requests only once",
    requests: [[ASK, 0, 0, 2], [REPLAY]],
    end: [1, 2, 0, 2],
    want: "ok",
    ordinary: [getReply("in"), getReply("new"), { kind: "halt", bytes: new Uint8Array(Buffer.from("ok")) }],
    said: ["in", "new"],
  },
  {
    label: "a replay with another old request",
    requests: [[ASK, 0, 0, 2], [REPLAY]],
    end: ALL,
    want: NONE,
    ordinary: [getReply("no")],
    said: ["in"],
  },
  {
    label: "a replay that ends before the old requests",
    requests: [[ASK, 0, 0, 2], [REPLAY]],
    end: ALL,
    want: NONE,
    ordinary: [{ kind: "halt", bytes: INPUT }],
    said: ["in"],
  },
];

// functions

const getText = (outcome: Outcome): string => (outcome.kind === "halt" ? Buffer.from(outcome.bytes).toString() : outcome.kind);

// a machine with one good step
const getMachine = (): Machine => ({
  ...getFixed([getReply("x"), { kind: "trap" }]),
  read: (sites) => (sites.every(({ at, size }) => at + size <= MEMORY.length) ? sites.map(({ at, size }) => MEMORY.slice(at, at + size)) : undefined),
});

const getFailure = ({ label, requests, end, want, ordinary = [], said }: Test): readonly string[] => {
  const sent: string[] = [];
  const plan: Plan = {
    coordinator: () =>
      getScripted(function* () {
        for (const request of requests) yield request;
        return end;
      }),
    roles: [getMachine, () => getFixed([{ kind: "unsupported" }])],
    ordinary: () => getFixed(ordinary),
    input: INPUT,
    ask: (request) => {
      sent.push(Buffer.from(request).toString());
      return new Uint8Array(Buffer.from("re:"));
    },
    choose: chooseAll,
  };
  const got = getText(getOutcome(plan));
  return got === want && (said === undefined || said.join() === sent.join()) ? [] : [`FAIL ${label}: ${got}, sent ${sent.join()}`];
};

// side effects

const failures = TESTS.flatMap(getFailure);
failures.forEach((line) => console.error(line));
console.log(`${TESTS.length} cases of the raw host; ${failures.length} failures`);
process.exit(failures.length === 0 ? 0 : 1);
