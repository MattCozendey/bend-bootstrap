// Machines and modules that end badly at a chosen place, for the gate of a pair.

// imports

import type { Bytes, End, Machine } from "../Model/machine.ts";

// constants

// the first bytes of a module before its sections, and the number of the section of the memories
const HEAD = 8;
const MEMORIES = 5;
// the bit of the flags of a memory that says that it has a maximum
const HAS_MAXIMUM = 1;

// functions

const getLeb = (n: number): readonly number[] => (n < 128 ? [n] : [128 + (n % 128), ...getLeb(Math.floor(n / 128))]);

// a number at a place, and the place after it
const readLeb = (bytes: Uint8Array, at: number): readonly [number, number] => {
  const byte = bytes[at]!;
  if (byte < 128) return [byte, at + 1];
  const [rest, end] = readLeb(bytes, at + 1);
  return [byte - 128 + 128 * rest, end];
};

// the place of a section: that of its number, of its content, and the end
const getSection = (module: Uint8Array, at: number): readonly [number, number, number] => {
  const [size, from] = readLeb(module, at + 1);
  return module[at] === MEMORIES ? [at, from, from + size] : getSection(module, from + size);
};

// the module with a first memory that never has more pages than this
export const getLimited = (module: Uint8Array, pages: number): Bytes => {
  const [at, from, end] = getSection(module, HEAD);
  const [count, flagsAt] = readLeb(module, from);
  const flags = module[flagsAt]!;
  const [least, after] = readLeb(module, flagsAt + 1);
  const rest = flags & HAS_MAXIMUM ? readLeb(module, after)[1] : after;
  const content = [...getLeb(count), flags | HAS_MAXIMUM, ...getLeb(Math.min(least, pages)), ...getLeb(pages), ...module.subarray(rest, end)];
  return Uint8Array.from([...module.subarray(0, at), MEMORIES, ...getLeb(content.length), ...content, ...module.subarray(end)]);
};

// a machine whose steps end in this way after so many good ones
export const getFailing = (machine: Machine, steps: number, end: End): Machine => {
  let left = steps;
  return {
    ...machine,
    collect: () => {
      const good = machine.collect();
      left -= 1;
      return left < 0 ? end : good;
    },
  };
};

// a machine whose steps end like this list, one after the other
export const getFixed = (ends: readonly End[]): Machine => {
  const rest = ends.values();
  return { isOpen: () => true, step: () => {}, isDone: () => true, collect: () => rest.next().value ?? { kind: "trap" }, read: () => undefined, stop: () => {} };
};
