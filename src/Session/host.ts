// The host of a session (README 1.3), which runs the turns of its module, and saves the session
// between two turns and restores it; and the host of the compile server (Server/impl.bend), which
// keeps the module that the server compiled. The server sends that module in pieces
// (src/Targets/Wasm/Link/impl.bend, Patches), and after an edit only the pieces that changed. getModule
// joins them, as Host.join of src/Incremental/Engine/spec.bend does: the laws there and in
// Server/spec.bend say that this gives the module of a fresh compile.

// types

type Bytes = Uint8Array<ArrayBuffer>;

// what a compiled module exports to its host (src/Targets/Wasm/Model/impl.bend, Host): save and load move its
// registers into the memory and back
export type Session = {
  readonly memory: WebAssembly.Memory;
  // the memory of arrays
  readonly flat: WebAssembly.Memory;
  readonly alloc: (size: number) => number;
  readonly run: (address: number, size: number) => number;
  readonly save: (address: number) => number;
  readonly load: (address: number) => number;
};

// what a turn stops at: the bytes of its request, or of its end
export type Stop = { readonly isEnd: boolean; readonly bytes: Bytes };

type Piece = { readonly kind: string; readonly index: number; readonly bytes: Bytes };

// BLOCK pieces of one kind, one after the other, and their bytes joined. A piece that never came is
// empty
type Block = { readonly pieces: readonly Bytes[]; readonly bytes: Bytes };

// all pieces of one kind that came, in blocks by their index, and how many of them the module has
type Row = { readonly count: number; readonly blocks: ReadonlyMap<number, Block> };

// the pieces of a module by their kinds, in the order that they have in the module
export type Pieces = ReadonlyMap<string, Row>;

// a side of a def that the last compile made: c for its calls, v for its value and t for its plain
// code; how many functions it has, the bytes of their code, and how many calls the optimizer
// decided on
export type Made = {
  readonly side: string;
  readonly def: string;
  readonly functions: number;
  readonly bytes: number;
  readonly calls: number;
};

// constants

// what alloc gives when the input does not fit, and what each status of run says
const NO_ROOM = 0xffffffff;
const STATUS: Record<number, string> = { 0: "end", 1: "out of memory", 2: "no result", 3: "do" };

const PAGE = 65536;
// 8 words that the runtime never uses (src/Compiler/Runtime/impl.bend), for the registers
const REGISTERS = 8128;
// where save puts the address of the end of the old space (Reg.top of src/Compiler/Native/impl.bend)
const TOP = REGISTERS + 8 * 4;
// the head of a snapshot: the pages of the memory, those of the memory of arrays, and how many
// bytes of the latter follow, of 8 bytes each
const HEAD = 8 * 3;

// A: all before the types; T: the types of the functions of a part; E: the tables; X: the entries
// of a part; C: the head of the code; F: a function; H: the head of the names; M: those of a part
const KINDS = "ATEXCFHM";
// the kind whose index says how many pieces of this kind the module has. Of the others it has one
const COUNTS: Record<string, string> = { F: "N", T: "P", X: "P", M: "P" };

// of 16 to 256 pieces in a block, about this many gave the least time for an edit
const BLOCK = 32;
const NONE = new Uint8Array();
const NO_BLOCK: Block = { pieces: Array.from({ length: BLOCK }, () => NONE), bytes: NONE };

const COMPILE = Buffer.from("C");
const NEXT = Buffer.from("N");
const WORK = Buffer.from("W");
// the first byte of a reply with a part of the module that has others after it, and of the last one
const [PART, LAST] = [84, 77];

// functions

// The items from this place on, and the place after them: getItem gives the one at a place, and the
// place of the next one. There are at most 2^depth of them before the end. The first half comes
// before the second one, so that the stack stays small.
const getItems = <T>(
  getItem: (at: number) => readonly [T, number],
  at: number,
  end: number,
  depth = 32,
): readonly [readonly T[], number] => {
  if (at >= end) return [[], at];
  if (depth === 0) {
    const [item, next] = getItem(at);
    return [[item], next];
  }
  const [first, middle] = getItems(getItem, at, end, depth - 1);
  if (middle >= end) return [first, middle];
  const [second, last] = getItems(getItem, middle, end, depth - 1);
  return [[...first, ...second], last];
};

// a session of the module: a new one, or the one that the snapshot is of
export const getSession = (module: WebAssembly.Module, snapshot?: Uint8Array): Session => {
  const session = new WebAssembly.Instance(module, {}).exports as Session;
  if (snapshot === undefined) return session;
  const { memory, flat, load } = session;
  const view = new DataView(snapshot.buffer);
  const [pages = 0, flats = 0, size = 0] = [0, 8, 16].map((at) => Number(view.getBigUint64(at, true)));
  memory.grow(pages - memory.buffer.byteLength / PAGE);
  flat.grow(flats - flat.buffer.byteLength / PAGE);
  new Uint8Array(flat.buffer).set(snapshot.subarray(HEAD, HEAD + size));
  new Uint8Array(memory.buffer).set(snapshot.subarray(HEAD + size));
  load(REGISTERS);
  return session;
};

// the session between two turns: HEAD, its memory of arrays up to the first free word, whose number
// is in its word 0 (Room.code of the runtime), and its memory up to the end of the old space. A
// room for no bytes comes first: the runtime collects for it as at the start of a turn, and then
// each cell that the session needs lies before that end (the nursery is empty). The words past the
// two ends are free, and the runtime writes a free word before it reads it. Without the memory for
// that collection, it throws
export const getSnapshot = ({ memory, flat, alloc, save }: Session): Bytes => {
  if (alloc(0) >>> 0 === NO_ROOM) throw Error(STATUS[1]);
  save(REGISTERS);
  const used = Number(new DataView(memory.buffer).getBigUint64(TOP, true));
  const size = 8 * Number(new DataView(flat.buffer).getBigUint64(0, true));
  const snapshot = new Uint8Array(HEAD + size + used);
  const view = new DataView(snapshot.buffer);
  [memory.buffer.byteLength / PAGE, flat.buffer.byteLength / PAGE, size].forEach((n, i) =>
    view.setBigUint64(8 * i, BigInt(n), true),
  );
  snapshot.set(new Uint8Array(flat.buffer, 0, size), HEAD);
  snapshot.set(new Uint8Array(memory.buffer, 0, used), HEAD + size);
  return snapshot;
};

// the turn of the session on this input. When it stops at no bytes, it throws
export const getStop = ({ memory, alloc, run }: Session, input: Uint8Array): Stop => {
  const address = alloc(input.length) >>> 0;
  if (address === NO_ROOM) throw Error(STATUS[1]);
  new Uint8Array(memory.buffer).set(input, address);
  const status = run(address, input.length) >>> 0;
  if (status !== 0 && status !== 3) throw Error(STATUS[status] ?? `status ${status}`);
  const [from = 0, size] = new Uint32Array(memory.buffer, 0, 2);
  return { isEnd: status === 0, bytes: new Uint8Array(memory.buffer, from, size).slice() };
};

// the same, for a host that knows from the bytes whether they are the end
export const getTurn = (session: Session, input: Uint8Array): Bytes => getStop(session, input).bytes;

// no module yet
export const getPieces = (): Pieces =>
  new Map(Array.from(KINDS, (kind) => [kind, { count: 1, blocks: new Map() }]));

// the pieces in a reply of the server: after its first byte, each one has its kind, its index and
// its size, of 4 bytes each, and its bytes
const getSent = (reply: Bytes): readonly Piece[] => {
  const view = new DataView(reply.buffer);
  const [sent] = getItems(
    (at) => {
      const end = at + 9 + view.getUint32(at + 5, true);
      const kind = String.fromCharCode(view.getUint8(at));
      const index = view.getUint32(at + 1, true);
      return [{ kind, index, bytes: reply.slice(at + 9, end) }, end];
    },
    1,
    reply.length,
  );
  return sent;
};

// has the server compile its book: the pieces with those that it sends, and how many bytes it sent
export const compile = (
  session: Session,
  pieces: Pieces,
): { readonly pieces: Pieces; readonly size: number } => {
  const [replies] = getItems(
    (at) => {
      const reply = getTurn(session, at === 0 ? COMPILE : NEXT);
      if (reply[0] !== PART && reply[0] !== LAST) throw Error(`reply ${reply[0]}`);
      return [reply, reply[0] === LAST ? Infinity : at + 1];
    },
    0,
    Infinity,
  );
  const sent = Map.groupBy(replies.flatMap(getSent), ({ kind }) => kind);
  const rows = [...pieces].map(([kind, row]) => {
    const count = sent.get(COUNTS[kind] ?? "")?.at(-1)?.index ?? row.count;
    const changed = Map.groupBy(sent.get(kind) ?? [], ({ index }) => Math.floor(index / BLOCK));
    if (changed.size === 0) return [kind, { ...row, count }] as const;
    const blocks = [...changed].map(([k, news]) => {
      const { pieces: old } = row.blocks.get(k) ?? NO_BLOCK;
      const all = news.reduce((all, { index, bytes }) => all.with(index % BLOCK, bytes), old);
      return [k, { pieces: all, bytes: Buffer.concat(all) }] as const;
    });
    return [kind, { count, blocks: new Map([...row.blocks, ...blocks]) }] as const;
  });
  return { pieces: new Map(rows), size: replies.reduce((size, reply) => size + reply.length, 0) };
};

// the bytes of the module
export const getModule = (pieces: Pieces): Bytes =>
  Buffer.concat(
    [...pieces.values()].flatMap(({ count, blocks }) =>
      Array.from({ length: Math.ceil(count / BLOCK) }, (_, k) => {
        const { pieces: some, bytes } = blocks.get(k) ?? NO_BLOCK;
        const size = count - k * BLOCK;
        return size < BLOCK ? Buffer.concat(some.slice(0, size)) : bytes;
      }),
    ),
  );

// the sides that the last compile of the server made, the first one first: after the first byte of
// the reply, each has its letter, its numbers and the size of its def's name, of 4 bytes each, and
// the name
export const getMade = (session: Session): readonly Made[] => {
  const reply = getTurn(session, WORK);
  const view = new DataView(reply.buffer);
  const [made] = getItems(
    (at) => {
      const end = at + 17 + view.getUint32(at + 13, true);
      const side = String.fromCharCode(view.getUint8(at));
      const def = new TextDecoder().decode(reply.subarray(at + 17, end));
      const functions = view.getUint32(at + 1, true);
      const bytes = view.getUint32(at + 5, true);
      return [{ side, def, functions, bytes, calls: view.getUint32(at + 9, true) }, end];
    },
    1,
    reply.length,
  );
  return made;
};
