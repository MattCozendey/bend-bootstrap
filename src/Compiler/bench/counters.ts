// Exact counts of what a module of our backend does. getCounted puts a counter into a copy of the
// module for each straight run of instructions: when its first one runs, all that count do. So a
// count has no noise, and the same module gives the same counts on each machine.
//
// It knows the instructions that the backend writes, and stops at any other. It goes through a
// function by tail calls, so it needs bun: node keeps a frame for each of them.

// types

type Bytes = Uint8Array<ArrayBuffer>;

type Section = { readonly id: number; readonly body: Bytes };

// where a run leaves its function to: the index of another, or a function that only the call knows
export type Target = number | "unknown";

// what a cell is for: a record, a list or a pair; a function with the values that it knows, or a
// value that waits; and a frame: what a function saves to go on with after a call
type Use = "record" | "closure" | "frame";

// a straight run of instructions, in the function of the index fn. all: how many there are,
// without those that only mark a block; words: the words of 8 bytes that they store; cells: how
// many of these go to new cells, by their use; calls: the functions that they call; to: the one
// that they leave to, in tail position
export type Run = {
  readonly fn: number;
  readonly all: number;
  readonly words: number;
  readonly cells: Readonly<Record<Use, number>>;
  readonly calls: readonly Target[];
  readonly to: Target | undefined;
};

// a run while its instructions are read: where it starts, and the size of the last header in it
type Open = Run & { readonly from: number; readonly size: number };

// names: of the functions, by their indices
export type Counted = {
  readonly wasm: Bytes;
  readonly runs: readonly Run[];
  readonly names: ReadonlyMap<number, string>;
};

// constants

// the ids of sections, and the bytes before the first one
const CUSTOM = 0;
const MEMORIES = 5;
const EXPORTS = 7;
const CODE = 10;
const HEAD = 8;
// in the section of names, the part with those of functions
const FUNCTIONS = 1;

const PAGE = 65536;
const IS_MEMORY = 2;
const COUNTS = "counts";

// the instructions that this file reads or writes
const [I32_CONST, I64_CONST, I64_ADD] = [0x41, 0x42, 0x7c] as const;
const [LOAD, STORE] = [0x29, 0x37] as const;
const [CALL, CALL_UNKNOWN, LEAVE, LEAVE_UNKNOWN] = [0x10, 0x11, 0x12, 0x13] as const;
// a function starts itself again with this one
const BRANCH = 0x0c;
// block, loop, else and end: they do no work
const MARKS = [0x02, 0x03, 0x05, 0x0b];
// if, br_if, unreachable, br, return and the calls in tail position: what follows may not run
const FORKS = [0x04, 0x0d, 0x00, BRANCH, 0x0f, LEAVE, LEAVE_UNKNOWN];

// the instructions by how many numbers follow each. All from FIRST_PLAIN to LAST_PLAIN have none.
const NUMBERS: readonly (readonly number[])[] = [
  [0x00, 0x01, 0x05, 0x0b, 0x0f, 0x1a, 0x1b],
  [0x02, 0x03, 0x04, 0x0c, 0x0d, 0x10, 0x12, 0x20, 0x21, 0x22, 0x23, 0x24, 0x3f, 0x40, 0x41, 0x42],
  [0x11, 0x13],
];
const [FIRST_PLAIN, LAST_PLAIN] = [0x45, 0xc4];
// the words of the backend (src/Compiler/Wasm/Emit/impl.bend): the kind of a word is in its bits from
// KIND on. A cell of n words that are not all values has a header, whose kind is HEADER + SIZE *
// n; the pointer to a new cell is a constant that is added to an address, with the bit IS_POINTER,
// and in the bits of FIELDS the size of a cell without a header.
const KIND = 38n;
const [HEADER, SIZE] = [15n, 128n] as const;
const [IS_POINTER, FIELDS, FLAGS] = [32n, 15n, 32n] as const;
const [FUNCTION, WAITS, FRAME] = [10n, 11n, 12n] as const;

// a load or a store has an alignment and an offset, and with this bit in the first, a memory
// between
const [FIRST_ACCESS, LAST_ACCESS] = [0x28, 0x3e];
const HAS_MEMORY = 64;
const ALIGNED = 3;

// functions

// the number at the place at, and the place after it
const getNumber = (code: Bytes, at: number): readonly [number, number] => {
  const byte = code[at] ?? 0;
  if (byte < 128) return [byte, at + 1];
  const [rest, next] = getNumber(code, at + 1);
  return [byte - 128 + rest * 128, next];
};

// the same for a constant of 64 bits, with its sign
const getLong = (code: Bytes, at: number): bigint => {
  const byte = BigInt(code[at] ?? 0);
  if (byte < 128n) return byte < 64n ? byte : byte - 128n;
  return byte - 128n + getLong(code, at + 1) * 128n;
};

const getSkipped = (code: Bytes, at: number, numbers: number): number =>
  numbers === 0 ? at : getSkipped(code, getNumber(code, at)[1], numbers - 1);

const getEncoded = (n: number): readonly number[] =>
  n < 128 ? [n] : [(n % 128) + 128, ...getEncoded(Math.floor(n / 128))];

const getSized = (body: Uint8Array): Uint8Array =>
  Buffer.concat([Uint8Array.from(getEncoded(body.length)), body]);

// the place after the instruction at the place at
const getNext = (code: Bytes, at: number): number => {
  const op = code[at] ?? 0;
  if (op >= FIRST_PLAIN && op <= LAST_PLAIN) return at + 1;
  if (op >= FIRST_ACCESS && op <= LAST_ACCESS)
    return getSkipped(code, at + 1, (code[at + 1] ?? 0) >= HAS_MEMORY ? 3 : 2);
  const numbers = NUMBERS.findIndex((ops) => ops.includes(op));
  if (numbers < 0) throw Error(`counters.ts does not know the instruction 0x${op.toString(16)}`);
  return getSkipped(code, at + 1, numbers);
};

const getOpen = (fn: number, from: number): Open => ({
  fn,
  from,
  size: 0,
  all: 0,
  words: 0,
  cells: { record: 0, closure: 0, frame: 0 },
  calls: [],
  to: undefined,
});

// the run with the constant of 64 bits at the place at, after which comes the place next
const getWithLong = (code: Bytes, at: number, next: number, run: Open): Open => {
  const word = BigInt.asUintN(64, getLong(code, at + 1));
  const kind = word >> KIND;
  const flags = word >> FLAGS;
  if (code[next] !== I64_ADD || (flags & IS_POINTER) === 0n)
    return kind % SIZE === HEADER && kind > SIZE ? { ...run, size: Number(kind / SIZE) } : run;
  const use = kind === FRAME ? "frame" : kind === FUNCTION || kind === WAITS ? "closure" : "record";
  const size = use === "record" ? Number(flags & FIELDS) : run.size;
  return { ...run, cells: { ...run.cells, [use]: run.cells[use] + size } };
};

// the run with the instruction at the place at, after which comes the place next
const getWith = (code: Bytes, at: number, next: number, run: Open): Open => {
  const op = code[at] ?? 0;
  if (MARKS.includes(op)) return run;
  const more = { ...run, all: run.all + 1 };
  switch (op) {
    case STORE:
      return { ...more, words: run.words + 1 };
    case CALL:
      return { ...more, calls: [...run.calls, getNumber(code, at + 1)[0]] };
    case CALL_UNKNOWN:
      return { ...more, calls: [...run.calls, "unknown"] };
    case BRANCH:
      return { ...more, to: run.fn };
    case LEAVE:
      return { ...more, to: getNumber(code, at + 1)[0] };
    case LEAVE_UNKNOWN:
      return { ...more, to: "unknown" };
    case I64_CONST:
      return getWithLong(code, at, next, more);
    default:
      return more;
  }
};

// the runs of a function from the place at on, which is in the run open; done: those before it
const getRuns = (code: Bytes, at: number, open: Open, done: readonly Open[]): readonly Open[] => {
  if (at >= code.length) return done;
  const op = code[at] ?? 0;
  const next = getNext(code, at);
  const run = getWith(code, at, next, open);
  return MARKS.includes(op) || FORKS.includes(op)
    ? getRuns(code, next, getOpen(open.fn, next), [...done, run])
    : getRuns(code, next, run, done);
};

// n things from the place at on, each with its size before it
const getItems = (code: Bytes, at: number, n: number, done: readonly Bytes[]): readonly Bytes[] => {
  if (n === 0) return done;
  const [size, from] = getNumber(code, at);
  return getItems(code, from + size, n - 1, [...done, code.subarray(from, from + size)]);
};

const getSections = (wasm: Bytes, at: number, done: readonly Section[]): readonly Section[] => {
  if (at >= wasm.length) return done;
  const [size, from] = getNumber(wasm, at + 1);
  const section = { id: wasm[at] ?? 0, body: wasm.subarray(from, from + size) };
  return getSections(wasm, from + size, [...done, section]);
};

// n names from the place at on, each after the index of its function
const getNames = (
  body: Bytes,
  at: number,
  n: number,
  done: readonly (readonly [number, string])[],
): readonly (readonly [number, string])[] => {
  if (n === 0) return done;
  const [fn, sized] = getNumber(body, at);
  const [size, from] = getNumber(body, sized);
  const name = Buffer.from(body.subarray(from, from + size)).toString();
  return getNames(body, from + size, n - 1, [...done, [fn, name]]);
};

const getFunctionNames = (sections: readonly Section[]): ReadonlyMap<number, string> => {
  const body = sections.findLast(({ id }) => id === CUSTOM)?.body;
  if (body === undefined) throw Error("the module has no names");
  const [size, from] = getNumber(body, 0);
  const at = from + size;
  if (body[at] !== FUNCTIONS) throw Error("the module has no names of functions");
  const [n, first] = getNumber(body, getNumber(body, at + 1)[1]);
  return new Map(getNames(body, first, n, []));
};

// adds 1 to the counter of the run of the index i, in the memory of this index
const getCounter = (i: number, memory: number): readonly number[] => {
  const place = [ALIGNED + HAS_MEMORY, memory, ...getEncoded(8 * i)];
  return [I32_CONST, 0, I32_CONST, 0, LOAD, ...place, I64_CONST, 1, I64_ADD, STORE, ...place];
};

// a section that is a list, with one more thing at its end
const getLonger = (body: Bytes, more: readonly number[]): Uint8Array => {
  const [n, at] = getNumber(body, 0);
  return Buffer.concat([
    Uint8Array.from(getEncoded(n + 1)),
    body.subarray(at),
    Uint8Array.from(more),
  ]);
};

// the module with its counters, which it exports
export const getCounted = (wasm: Bytes): Counted => {
  const sections = getSections(wasm, HEAD, []);
  const getBody = (id: number): Bytes =>
    sections.find((section) => section.id === id)?.body ??
    ((): never => {
      throw Error(`the module has no section ${id}`);
    })();
  const [memory] = getNumber(getBody(MEMORIES), 0);
  const [n, start] = getNumber(getBody(CODE), 0);
  const functions = getItems(getBody(CODE), start, n, []).map((code, fn) => {
    const [groups, at] = getNumber(code, 0);
    // a group of locals is a count and a type
    const from = getSkipped(code, at, 2 * groups);
    return { code, from, runs: getRuns(code, from, getOpen(fn, from), []) };
  });
  const runs = functions.flatMap((one) => one.runs);
  const firsts = functions.reduce<readonly number[]>(
    (done, one) => [...done, (done.at(-1) ?? 0) + one.runs.length],
    [0],
  );
  const bodies = functions.map((one, fn) =>
    getSized(
      Buffer.concat([
        one.code.subarray(0, one.from),
        ...one.runs.flatMap(({ from, all }, k) => [
          Uint8Array.from(all === 0 ? [] : getCounter((firsts[fn] ?? 0) + k, memory)),
          one.code.subarray(from, one.runs[k + 1]?.from),
        ]),
      ]),
    ),
  );
  const pages = Math.ceil((8 * runs.length) / PAGE);
  const getChanged = ({ id, body }: Section): Uint8Array => {
    if (id === MEMORIES) return getLonger(body, [0, ...getEncoded(pages)]);
    if (id === EXPORTS)
      return getLonger(body, [COUNTS.length, ...Buffer.from(COUNTS), IS_MEMORY, memory]);
    if (id !== CODE) return body;
    return Buffer.concat([Uint8Array.from(getEncoded(n)), ...bodies]);
  };
  return {
    wasm: Uint8Array.from(
      Buffer.concat([
        wasm.subarray(0, HEAD),
        ...sections.flatMap((one) => [Uint8Array.of(one.id), getSized(getChanged(one))]),
      ]),
    ),
    runs,
    names: getFunctionNames(sections),
  };
};

// how many times each run ran in an instance of the module with counters
export const getCounts = (instance: WebAssembly.Instance, { runs }: Counted): readonly number[] => {
  const memory = instance.exports[COUNTS] as WebAssembly.Memory;
  return Array.from(new BigUint64Array(memory.buffer, 0, runs.length), Number);
};
