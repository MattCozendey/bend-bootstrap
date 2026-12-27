// The compact bytes of a book (src/Solver/Program/compact.bend), from the bytes that write gives, one def after the other.
// It writes what pack writes (src/Solver/Compact.lean), byte for byte: Judge.lean makes those bytes too and compares them.
//
// Each name of at least MIN_NAME bytes, and each term of at least MIN_TERM tokens, is a part where it first comes; where
// it comes again, the number of its part. At most ROOM parts begin.
//
// This file has mutation for speed: our own book has 300 MB of bytes.

// constants

const BEGIN = 253;
const END = 254;
const REF = 255;
const ROOM = 2 ** 23;
const MIN_NAME = 2;
const MIN_TERM = 6;
// the tokens of DataForm.lean
const WORD = 5;
const LETTER = 6;
const [FIRST_TERM, LAST_TERM] = [14, 32];
// how many items each tag from 0 to 32 takes off the stack (src/Book/impl.bend)
const POPS = [0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 2, 4, 1, 1, 2, 3, 1, 2, 3, 2, 3, 3, 3, 1, 1, 1, 3, 0, 3, 0, 3];
const NONE = -1;

// functions

// a table of the keys (tag and argument, and the numbers of up to four parts) and their numbers, made as they come
const getFinder = (): ((head: number, a: number, b: number, c: number, d: number) => number) => {
  let size = 2 ** 22;
  let keys = new Int32Array(5 * size);
  let ids = new Int32Array(size).fill(NONE);
  let count = 0;
  const slot = (head: number, a: number, b: number, c: number, d: number): number => {
    let h = Math.imul(head, 0x9e3779b1) ^ Math.imul(a + 1, 0x85ebca77) ^ Math.imul(b + 1, 0xc2b2ae3d) ^ Math.imul(c + 1, 0x27d4eb2f) ^ Math.imul(d + 1, 0x165667b1);
    h = (h ^ (h >>> 15)) & (size - 1);
    for (;;) {
      const k = 5 * h;
      if (ids[h] === NONE || (keys[k] === head && keys[k + 1] === a && keys[k + 2] === b && keys[k + 3] === c && keys[k + 4] === d)) return h;
      h = (h + 1) & (size - 1);
    }
  };
  const grow = (): void => {
    const [oldKeys, oldIds] = [keys, ids];
    size *= 2;
    keys = new Int32Array(5 * size);
    ids = new Int32Array(size).fill(NONE);
    for (let i = 0; i < oldIds.length; i++) {
      if (oldIds[i] === NONE) continue;
      const k = 5 * i;
      const h = slot(oldKeys[k] ?? 0, oldKeys[k + 1] ?? 0, oldKeys[k + 2] ?? 0, oldKeys[k + 3] ?? 0, oldKeys[k + 4] ?? 0);
      keys.set(oldKeys.subarray(k, k + 5), 5 * h);
      ids[h] = oldIds[i] ?? NONE;
    }
  };
  return (head, a, b, c, d) => {
    const found = slot(head, a, b, c, d);
    if (ids[found] !== NONE) return ids[found] ?? NONE;
    if (2 * count >= size) grow();
    const h = slot(head, a, b, c, d);
    keys.set([head, a, b, c, d], 5 * h);
    ids[h] = count;
    return count++;
  };
};

// the packer of the defs of one book, in the order of its bytes: each call gives the compact bytes of the next def
export const getPacker = (): ((def: Uint8Array) => Uint8Array) => {
  const find = getFinder();
  // the number of the part of each key, or NONE
  let parts = new Int32Array(2 ** 20).fill(NONE);
  let [begun, ended] = [0, 0];
  let out = new Uint8Array(2 ** 16);
  let size = 0;
  const put = (byte: number): void => {
    if (size === out.length) {
      const more = new Uint8Array(2 * out.length);
      more.set(out);
      out = more;
    }
    out[size++] = byte;
  };
  const getPart = (id: number): number => (id < parts.length ? (parts[id] ?? NONE) : NONE);
  const setPart = (id: number, part: number): void => {
    while (id >= parts.length) {
      const more = new Int32Array(2 * parts.length).fill(NONE);
      more.set(parts);
      parts = more;
    }
    parts[id] = part;
  };
  return (def) => {
    const count = def.length / 2;
    // for each token: the key of its item, where its item begins, its parts (the first one, and how many), and whether it
    // is a whole name
    const keys = new Int32Array(count);
    const starts = new Int32Array(count);
    const kids = new Int32Array(4 * count);
    const stack: number[] = [];
    // the last token puts the def into the list of the book, which is not in these bytes
    for (let i = 0; i < count - 1; i++) {
      const tag = def[2 * i] ?? 0;
      const arg = def[2 * i + 1] ?? 0;
      const pops = POPS[tag] ?? 0;
      const top = stack.length - pops;
      const ks = [NONE, NONE, NONE, NONE];
      for (let j = 0; j < pops; j++) {
        const kid = stack[top + j] ?? 0;
        kids[4 * i + j] = kid;
        ks[j] = keys[kid] ?? 0;
      }
      for (let j = pops; j < 4; j++) kids[4 * i + j] = NONE;
      keys[i] = find(tag | (arg << 8), ks[0] ?? NONE, ks[1] ?? NONE, ks[2] ?? NONE, ks[3] ?? NONE);
      starts[i] = pops === 0 ? i : (starts[stack[top] ?? 0] ?? i);
      stack.length = top;
      stack.push(i);
    }
    size = 0;
    // the item of the token i, from the top: its parts, then its token. A name is whole when the token after it is no letter
    const emit = (root: number): void => {
      // a token to do, or its own token once its parts are done (its number + count)
      const todo = [root];
      while (todo.length > 0) {
        const at = todo.pop() ?? 0;
        if (at >= count) {
          const i = at - count;
          put(def[2 * i] ?? 0);
          put(def[2 * i + 1] ?? 0);
          continue;
        }
        if (at < 0) {
          // the end of a part: -1 - the token whose item it is
          const i = -1 - at;
          put(END);
          setPart(keys[i] ?? 0, ended++);
          continue;
        }
        const tag = def[2 * at] ?? 0;
        const isWhole = (tag === WORD || tag === LETTER) && def[2 * (at + 1)] !== LETTER;
        const length = at - (starts[at] ?? at) + 1;
        const isPart = isWhole ? length >= MIN_NAME + 1 : tag >= FIRST_TERM && tag <= LAST_TERM && length >= MIN_TERM;
        if (isPart) {
          const part = getPart(keys[at] ?? 0);
          if (part !== NONE) {
            put(REF);
            put(part >>> 24);
            put((part >>> 16) & 255);
            put((part >>> 8) & 255);
            put(part & 255);
            continue;
          }
          if (begun < ROOM) {
            begun++;
            put(BEGIN);
            todo.push(-1 - at);
          }
        }
        todo.push(count + at);
        for (let j = 3; j >= 0; j--) {
          const kid = kids[4 * at + j] ?? NONE;
          if (kid !== NONE) todo.push(kid);
        }
      }
    };
    // the def's own tokens, after its four parts: Def, then the token that puts it into the list
    emit(count - 2);
    put(def[2 * (count - 1)] ?? 0);
    put(def[2 * (count - 1) + 1] ?? 0);
    return out.slice(0, size);
  };
};
