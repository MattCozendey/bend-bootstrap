// The compact bytes of a book (src/Solver/Program/compact.bend), from the bytes that write gives, one def after the other.
// It writes what pack writes (src/Solver/Compact.lean), byte for byte: Judge.lean makes those bytes too and compares them.
//
// The parts are those of pack, with the same two walks.
//
// This file has mutation for speed: our own book has 300 MB of bytes.

// constants

const BEGIN = 253;
const END = 254;
const REF = 255;
const ROOM = 2 ** 23;
const MIN_NAME = 3;
const MIN_TERM = 7;
// the tokens of DataForm.lean
const TOKEN = { zero: 3, succ: 4, word: 5, letter: 6, names: 8, defs: 12, def: 13, var: 14, ref: 15, lab: 27 } as const;
const [FIRST_TERM, LAST_TERM] = [14, 32];
// how many items each tag from 0 to 32 takes off the stack (src/Book/impl.bend)
const POPS = Int8Array.from([0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 2, 4, 1, 1, 2, 3, 1, 2, 3, 2, 3, 3, 3, 1, 1, 1, 3, 0, 3, 0, 3]);
const NONE = -1;
// the kinds of items, in the low bits of their keys
const [TERM, NAME, NAT, LEAF] = [0, 1, 2, 3];
// what see learned of a name or a term: not met, met once, met again
const SEEN = { no: 0, once: 1, again: 2 } as const;

// functions

const getHash = (a: number, b: number, c: number, d: number): number => {
  let h = Math.imul(a ^ 0x9e3779b9, 0x85ebca6b) ^ Math.imul(b + 0x632be5ab, 0xc2b2ae35);
  h = Math.imul(h ^ (h >>> 13), 0x27d4eb2f) ^ Math.imul(c + 0x165667b1, 0x9e3779b1) ^ Math.imul(d + 0x7f4a7c15, 0x85ebca77);
  return h ^ (h >>> 16);
};

// a table of keys of four numbers and their numbers, made as they come. A slot is eight numbers in a row, the number of the
// key first (NONE when the slot is free): one line of the cache
const getTable = (): ((a: number, b: number, c: number, d: number) => number) => {
  let size = 2 ** 23;
  let slots = new Int32Array(8 * size).fill(NONE);
  let count = 0;
  const slot = (a: number, b: number, c: number, d: number): number => {
    const mask = size - 1;
    for (let h = getHash(a, b, c, d) & mask; ; h = (h + 1) & mask) {
      const k = 8 * h;
      if (slots[k] === NONE || (slots[k + 1] === a && slots[k + 2] === b && slots[k + 3] === c && slots[k + 4] === d)) return k;
    }
  };
  const grow = (): void => {
    const old = slots;
    size *= 2;
    slots = new Int32Array(8 * size).fill(NONE);
    for (let k = 0; k < old.length; k += 8) {
      if (old[k] === NONE) continue;
      slots.set(old.subarray(k, k + 5), slot(old[k + 1] ?? 0, old[k + 2] ?? 0, old[k + 3] ?? 0, old[k + 4] ?? 0));
    }
  };
  return (a, b, c, d) => {
    let k = slot(a, b, c, d);
    if (slots[k] !== NONE) return slots[k] ?? NONE;
    if (2 * count >= size) {
      grow();
      k = slot(a, b, c, d);
    }
    slots[k] = count;
    slots[k + 1] = a;
    slots[k + 2] = b;
    slots[k + 3] = c;
    slots[k + 4] = d;
    return count++;
  };
};

// the names by their bytes, each with a number, made as they come
const getNames = (): ((bytes: Uint8Array, from: number, to: number) => number) => {
  let size = 2 ** 16;
  let ids = new Int32Array(size).fill(NONE);
  let hashes = new Int32Array(size);
  let store = new Uint8Array(2 ** 20);
  let used = 0;
  const starts: number[] = [];
  const ends: number[] = [];
  const isSame = (id: number, bytes: Uint8Array, from: number, to: number): boolean => {
    const start = starts[id] ?? 0;
    if ((ends[id] ?? 0) - start !== to - from) return false;
    for (let i = 0; i < to - from; i++) if (store[start + i] !== bytes[from + i]) return false;
    return true;
  };
  const grow = (): void => {
    const [oldIds, oldHashes] = [ids, hashes];
    size *= 2;
    ids = new Int32Array(size).fill(NONE);
    hashes = new Int32Array(size);
    for (let i = 0; i < oldIds.length; i++) {
      const id = oldIds[i] ?? NONE;
      if (id === NONE) continue;
      let h = (oldHashes[i] ?? 0) & (size - 1);
      while (ids[h] !== NONE) h = (h + 1) & (size - 1);
      ids[h] = id;
      hashes[h] = oldHashes[i] ?? 0;
    }
  };
  // bytes from to to: every second byte is a letter
  return (bytes, from, to) => {
    let hash = 0x811c9dc5;
    for (let i = from; i < to; i++) hash = Math.imul(hash ^ (bytes[i] ?? 0), 0x01000193);
    for (let h = hash & (size - 1); ; h = (h + 1) & (size - 1)) {
      const id = ids[h] ?? NONE;
      if (id === NONE) {
        if (2 * starts.length >= size) {
          grow();
          return getNamesAgain(bytes, from, to, hash);
        }
        return add(h, hash, bytes, from, to);
      }
      if (hashes[h] === hash && isSame(id, bytes, from, to)) return id;
    }
  };
  function add(h: number, hash: number, bytes: Uint8Array, from: number, to: number): number {
    while (used + to - from > store.length) {
      const more = new Uint8Array(2 * store.length);
      more.set(store);
      store = more;
    }
    store.set(bytes.subarray(from, to), used);
    starts.push(used);
    used += to - from;
    ends.push(used);
    ids[h] = starts.length - 1;
    hashes[h] = hash;
    return starts.length - 1;
  }
  function getNamesAgain(bytes: Uint8Array, from: number, to: number, hash: number): number {
    let h = hash & (size - 1);
    while (ids[h] !== NONE) h = (h + 1) & (size - 1);
    return add(h, hash, bytes, from, to);
  }
};

// the packer of the defs of one book, in the order of its bytes. see takes each def once, in that order, to learn which
// names and terms come again; then pack gives the compact bytes of each def, in the same order
export const getPacker = (): { readonly see: (def: Uint8Array) => void; readonly pack: (def: Uint8Array) => Uint8Array } => {
  const findTerm = getTable();
  const findName = getNames();
  // the number of the part of each term and each name, or NONE
  let termParts = new Int32Array(2 ** 20).fill(NONE);
  let nameParts = new Int32Array(2 ** 16).fill(NONE);
  // what see learned of each term and each name: one of SEEN
  let termSeen = new Uint8Array(2 ** 20);
  let nameSeen = new Uint8Array(2 ** 16);
  let [begunSeen, begun, ended] = [0, 0, 0];
  let out = new Uint8Array(2 ** 16);
  let size = 0;
  // for each item of a def: its key, its first and last token, the first of its parts and how many
  let keys = new Int32Array(2 ** 16);
  let firsts = new Int32Array(2 ** 16);
  let lasts = new Int32Array(2 ** 16);
  let kids = new Int32Array(3 * 2 ** 16);
  let todo = new Int32Array(4 * 2 ** 16);
  let stack = new Int32Array(2 ** 16);
  // how many letters come before each token
  let letters = new Int32Array(2 ** 16);
  let items = 0;
  const reserve = (count: number): void => {
    if (count < keys.length) return;
    const room = 2 ** Math.ceil(Math.log2(count + 1));
    [keys, firsts, lasts, kids, todo, stack, letters] = [new Int32Array(room), new Int32Array(room), new Int32Array(room), new Int32Array(3 * room),
      new Int32Array(4 * room), new Int32Array(room), new Int32Array(room)];
  };
  const grown = <T extends Int32Array<ArrayBuffer> | Uint8Array<ArrayBuffer>>(table: T, id: number, empty: number): T => {
    if (id < table.length) return table;
    const more = (table instanceof Int32Array ? new Int32Array(2 ** Math.ceil(Math.log2(id + 1))) : new Uint8Array(2 ** Math.ceil(Math.log2(id + 1)))).fill(empty) as T;
    more.set(table);
    return more;
  };
  const room = (more: number): void => {
    if (size + more <= out.length) return;
    const bigger = new Uint8Array(2 * (size + more));
    bigger.set(out.subarray(0, size));
    out = bigger;
  };
  // the tags of the tokens, and the letter of each letter
  const putTokens = (def: Uint8Array, first: number, last: number): void => {
    room(2 * (last - first + 1));
    for (let i = first; i <= last; i++) {
      const tag = def[2 * i] ?? 0;
      out[size++] = tag;
      if (tag === TOKEN.letter) out[size++] = def[2 * i + 1] ?? 0;
    }
  };
  const putRef = (part: number): void => {
    room(4);
    out[size] = REF;
    out[size + 1] = part >>> 16;
    out[size + 2] = (part >>> 8) & 255;
    out[size + 3] = part & 255;
    size += 4;
  };
  const putByte = (byte: number): void => {
    room(1);
    out[size++] = byte;
  };
  // the items, one for each whole name, nat and term, and the others
  const readItems = (def: Uint8Array): void => {
    const count = def.length / 2;
    reserve(count);
    items = 0;
    let height = 0;
    letters[0] = 0;
    for (let i = 0; i < count; i++) letters[i + 1] = (letters[i] ?? 0) + (def[2 * i] === TOKEN.letter ? 1 : 0);
    // the last token puts the def into the list of the book, which is not in these bytes
    for (let i = 0; i < count - 1; i++) {
      const tag = def[2 * i] ?? 0;
      const item = items++;
      firsts[item] = i;
      if (tag === TOKEN.word) {
        let j = i;
        while (j + 1 < count - 1 && def[2 * (j + 1)] === TOKEN.letter) j++;
        keys[item] = 4 * findName(def, 2 * i, 2 * j + 2) + NAME;
        lasts[item] = j;
        i = j;
      } else if (tag === TOKEN.zero) {
        let j = i;
        while (j + 1 < count - 1 && def[2 * (j + 1)] === TOKEN.succ) j++;
        keys[item] = 4 * (j - i) + NAT;
        lasts[item] = j;
        i = j;
      } else {
        const pops = POPS[tag] ?? 0;
        const top = height - pops;
        const k0 = pops > 0 ? (stack[top] ?? 0) : NONE;
        const k1 = pops > 1 ? (stack[top + 1] ?? 0) : NONE;
        const k2 = pops > 2 ? (stack[top + 2] ?? 0) : NONE;
        kids[3 * item] = k0;
        kids[3 * item + 1] = k1;
        kids[3 * item + 2] = k2;
        // a Def has a fourth part, its flag, which is the last token before it
        const key0 = k0 === NONE ? NONE : (keys[k0] ?? 0);
        // a Var, a Ref and a Lab have their numbers from their one part, with no look in the table
        if (tag === TOKEN.var || tag === TOKEN.ref || tag === TOKEN.lab) keys[item] = 4 * (4 * (key0 >>> 2) + (tag === TOKEN.var ? 1 : tag === TOKEN.ref ? 2 : 3)) + TERM;
        else
          keys[item] = pops === 0 ? -4 * (tag + 2) + LEAF
            : 4 * (4 * findTerm(tag, key0, k1 === NONE ? NONE : (keys[k1] ?? 0), k2 === NONE ? NONE : (keys[k2] ?? 0))) +
              (tag >= FIRST_TERM && tag <= LAST_TERM ? TERM : LEAF);
        if (pops > 0) firsts[item] = firsts[k0] ?? i;
        lasts[item] = i;
        height = top;
      }
      stack[height++] = item;
    }
  };
  // whether the item can be a part: a name of at least MIN_NAME letters, or a term of at least MIN_TERM compact bytes
  const isPart = (at: number): boolean => {
    const kind = (keys[at] ?? 0) & 3;
    const [first, last] = [firsts[at] ?? 0, lasts[at] ?? 0];
    return kind === NAME ? last - first >= MIN_NAME : kind === TERM && last - first + 1 + (letters[last + 1] ?? 0) - (letters[first] ?? 0) >= MIN_TERM;
  };
  // the parts of the item, the first one last on the list
  const putKids = (def: Uint8Array, at: number): void => {
    if ((def[2 * (lasts[at] ?? 0)] ?? 0) === TOKEN.def) todo[tops++] = at - 1;
    for (let j = 2; j >= 0; j--) {
      const kid = kids[3 * at + j] ?? NONE;
      if (kid !== NONE) todo[tops++] = kid;
    }
  };
  // whether the item is one token or a run of tokens with no parts
  const isFlat = (at: number): boolean => {
    const kind = (keys[at] ?? 0) & 3;
    return kind === NAME || kind === NAT || (kind === LEAF && firsts[at] === lasts[at]);
  };
  let tops = 0;
  const see = (def: Uint8Array): void => {
    readItems(def);
    tops = 0;
    todo[tops++] = items - 1;
    while (tops > 0) {
      const at = todo[--tops] ?? 0;
      if (isPart(at)) {
        const key = keys[at] ?? 0;
        const id = key >>> 2;
        const isName = (key & 3) === NAME;
        if (isName) nameSeen = grown(nameSeen, id, SEEN.no);
        else termSeen = grown(termSeen, id, SEEN.no);
        const seen = isName ? nameSeen : termSeen;
        if (seen[id] !== SEEN.no) {
          seen[id] = SEEN.again;
          continue;
        }
        if (begunSeen < ROOM) {
          begunSeen++;
          seen[id] = SEEN.once;
        }
      }
      if (!isFlat(at)) putKids(def, at);
    }
  };
  const pack = (def: Uint8Array): Uint8Array => {
    readItems(def);
    const count = def.length / 2;
    size = 0;
    // a part ends at -1 - item; the own token of the item at count + item
    tops = 0;
    todo[tops++] = items - 1;
    while (tops > 0) {
      const at = todo[--tops] ?? 0;
      if (at < 0) {
        const key = keys[-1 - at] ?? 0;
        putByte(END);
        if ((key & 3) === NAME) nameParts[key >>> 2] = ended++;
        else termParts[key >>> 2] = ended++;
        continue;
      }
      if (at >= count) {
        const last = lasts[at - count] ?? 0;
        putTokens(def, last, last);
        continue;
      }
      if (isPart(at)) {
        const key = keys[at] ?? 0;
        const id = key >>> 2;
        const isName = (key & 3) === NAME;
        if (isName) nameParts = grown(nameParts, id, NONE);
        else termParts = grown(termParts, id, NONE);
        const part = (isName ? nameParts : termParts)[id] ?? NONE;
        if (part !== NONE) {
          putRef(part);
          continue;
        }
        if ((isName ? nameSeen : termSeen)[id] === SEEN.again && begun < ROOM) {
          begun++;
          putByte(BEGIN);
          todo[tops++] = -1 - at;
        }
      }
      if (isFlat(at)) {
        putTokens(def, firsts[at] ?? 0, lasts[at] ?? 0);
        continue;
      }
      todo[tops++] = count + at;
      putKids(def, at);
    }
    putTokens(def, count - 1, count - 1);
    return out.slice(0, size);
  };
  return { see, pack };
};

// the compact bytes of a book from its bytes: the first token, then the defs, each up to the token that puts it into the list
export const getCompact = (book: Uint8Array): Uint8Array => {
  const ends: number[] = [];
  for (let i = 2; i < book.length; i += 2) if (book[i] === TOKEN.defs) ends.push(i + 2);
  const defs = ends.map((end, i) => book.subarray(ends[i - 1] ?? 2, end));
  const { see, pack } = getPacker();
  for (const def of defs) see(def);
  return Buffer.concat([Uint8Array.of(book[0] ?? 0), ...defs.map(pack)]);
};
