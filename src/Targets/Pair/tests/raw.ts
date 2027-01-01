// raw.ts: what the host of a pair does with operations that have a meaning and with those that have none, as Model/raw.bend says
// it. It needs no program and no GPU.
//
//   bun src/Targets/Pair/tests/raw.ts

// imports

import { chooseAll } from "../Model/choice.ts";
import type { End, Machine } from "../Model/machine.ts";
import { getOutcome, type Outcome, type Plan } from "../Model/raw.ts";
import { ASK, BYTE, CLOSE, COPY, FREE, getScripted, OPEN, PART, REPLAY, RUN, WAIT } from "./coordinator.ts";
import { getFailing, getFixed } from "./modules.ts";

// types

type Test = {
  readonly label: string;
  // the requests of the coordinator, and the end that it gives after them
  readonly requests: readonly (readonly number[])[];
  readonly end: readonly number[];
  // the bytes of a result as text, the name of another end, or the text of an error of the host
  readonly want: string;
  readonly ordinary?: readonly End[];
  // the coordinator ends without memory after its requests, in place of the end
  readonly falls?: boolean;
  // how many responses the user has
  readonly responses?: number;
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

const OK: End = { kind: "halt", bytes: new Uint8Array(Buffer.from("ok")) };

const TESTS: readonly Test[] = [
  { label: "the input is handle 0", requests: [], end: ALL, want: "input" },
  { label: "a part of a handle", requests: [], end: [1, 0, 1, 3], want: "npu" },
  { label: "a copy, and the handle after a free of another one", requests: [[...STARTED, COPY, 0, 1, 4, FREE, 0]], end: [1, 1, 0, 4], want: "emor" },
  { label: "a copy stays after the end of its machine", requests: [[...STARTED, COPY, 0, 0, 6, RUN, 0, WAIT, 0, CLOSE, 0]], end: [1, 1, 0, 6], want: "memory" },
  { label: "each new handle is one more, after a free too", requests: [[...STARTED, COPY, 0, 0, 1, FREE, 1, COPY, 0, 1, 1]], end: [1, 2, 0, 1], want: "e" },
  { label: "a slot that nobody waits for", requests: [[OPEN, 1, RUN, 1]], end: ALL, want: "input" },
  { label: "a request of main to the user", requests: [[ASK, 0, 0, 2]], end: [1, 1, 0, 3], want: "re1", said: ["in"] },
  { label: "an end by its number", requests: [], end: [5], want: "no_result" },
  { label: "free of an unknown handle", requests: [[FREE, 1]], end: ALL, want: NONE },
  { label: "free twice", requests: [[FREE, 0], [FREE, 0]], end: [5], want: NONE },
  { label: "a part after free", requests: [[FREE, 0, PART, 0, 0, 1]], end: [5], want: NONE },
  { label: "a result after free", requests: [[FREE, 0]], end: ALL, want: NONE },
  { label: "a part after its end", requests: [[PART, 0, 3, 3]], end: ALL, want: NONE },
  { label: "a result after its end", requests: [], end: [1, 0, 0, 6], want: NONE },
  { label: "a request to the user after its end", requests: [[ASK, 0, 5, 1]], end: ALL, want: NONE, said: [] },
  { label: "bytes and parts in one input", requests: [[OPEN, 2, BYTE, 97, BYTE, 98, PART, 0, 1, 3, BYTE, 99, RUN, 2, WAIT, 2]], end: [1, 1, 0, 6], want: "abnpuc" },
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
  { label: "a replay with a result", requests: [[REPLAY]], end: [1, 1, 0, 2], want: "ok", ordinary: [OK], said: [] },
  {
    label: "a replay sends old requests only once",
    requests: [[ASK, 0, 0, 2], [REPLAY]],
    end: [1, 2, 0, 2],
    want: "ok",
    ordinary: [getReply("in"), getReply("new"), OK],
    said: ["in", "new"],
  },
  {
    label: "a request after a replay gets the response after those of the replay",
    requests: [[ASK, 0, 0, 2], [REPLAY], [ASK, 0, 2, 1]],
    end: [1, 3, 0, 3],
    want: "re3",
    ordinary: [getReply("in"), getReply("new"), OK],
    said: ["in", "new", "p"],
  },
  { label: "a fall before the first request", requests: [], end: [], falls: true, want: "ok", ordinary: [OK], said: [] },
  {
    label: "a fall between two requests",
    requests: [[OPEN, 0, OPEN, 1, RUN, 1, ASK, 0, 0, 2]],
    end: [],
    falls: true,
    want: "ok",
    ordinary: [getReply("in"), getReply("new"), OK],
    said: ["in", "new"],
  },
  { label: "a fall after a request without a response", requests: [[ASK, 0, 0, 2]], end: [], falls: true, responses: 0, want: "yield", said: ["in"] },
  { label: "a fall after a replay, which does not run again", requests: [[REPLAY]], end: [], falls: true, want: "no_result", ordinary: [getReply("new"), { kind: "no_result" }], said: ["new"] },
  { label: "a number that the host cannot hold", requests: [[FREE, 2 ** 53]], end: ALL, want: "error: a number of 2^53 or more" },
  {
    label: "a machine that gets lost in a replay",
    requests: [[REPLAY]],
    end: ALL,
    want: "error: a lost machine: gone",
    ordinary: [getReply("in"), { kind: "lost", text: "gone" }],
    said: ["in"],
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

const tryText = (plan: Plan): string => {
  try {
    return getText(getOutcome(plan));
  } catch (error) {
    return `error: ${error instanceof Error ? error.message : error}`;
  }
};

// a machine with one good step
const getMachine = (): Machine => ({
  ...getFixed([getReply("x"), { kind: "trap" }]),
  read: (sites) => (sites.every(({ at, size }) => at + size <= MEMORY.length) ? sites.map(({ at, size }) => MEMORY.slice(at, at + size)) : undefined),
});

// a machine whose result is its input
const getEcho = (): Machine => {
  let bytes = new Uint8Array();
  return { ...getFixed([]), step: (parts) => (bytes = new Uint8Array(Buffer.concat(parts))), collect: () => ({ kind: "halt", bytes }) };
};

const getFailure = ({ label, requests, end, want, ordinary = [], falls = false, responses = Infinity, said }: Test): readonly string[] => {
  const sent: string[] = [];
  const faults: string[] = [];
  let [alive, runs] = [0, 0];
  // counts the machine until its one stop
  const getCounted = (machine: Machine): Machine => {
    alive += 1;
    return { ...machine, stop: () => (alive -= 1) };
  };
  const script = (): Machine =>
    getScripted(function* () {
      for (const request of requests) yield request;
      return end;
    });
  const plan: Plan = {
    coordinator: () => getCounted(falls ? getFailing(script(), requests.length, { kind: "out_of_memory" }) : script()),
    roles: [getMachine, () => getFixed([{ kind: "unsupported" }]), getEcho].map((getRole) => () => getCounted(getRole())),
    ordinary: () => {
      runs += 1;
      if (runs > 1) faults.push("the ordinary program runs twice");
      if (falls && requests.every(([first]) => first !== REPLAY) && alive > 0) faults.push(`${alive} machines are there in the fall`);
      return getCounted(getFixed(ordinary));
    },
    input: INPUT,
    ask: (request) => {
      sent.push(Buffer.from(request).toString());
      return sent.length > responses ? undefined : new Uint8Array(Buffer.from(`re${sent.length}`));
    },
    choose: chooseAll,
  };
  const got = tryText(plan);
  if (alive !== 0) faults.push(`${alive} machines are left`);
  const isRight = got === want && faults.length === 0 && (said === undefined || said.join() === sent.join());
  return isRight ? [] : [`FAIL ${label}: ${[got, `sent ${sent.join()}`, ...faults].join(", ")}`];
};

// side effects

const failures = TESTS.flatMap(getFailure);
failures.forEach((line) => console.error(line));
console.log(`${TESTS.length} cases of the raw host; ${failures.length} failures`);
process.exit(failures.length === 0 ? 0 : 1);
