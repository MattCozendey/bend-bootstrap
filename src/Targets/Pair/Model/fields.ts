// Lists of numbers as bytes, as Field.put and Field.read of impl.bend beside this file: base 128, the low part first, and 128
// more in each byte but the last one of a number.

// imports

import type { Bytes } from "./machine.ts";

// functions

const putNumber = (out: number[], n: number): void => {
  let rest = n;
  for (; rest >= 128; rest = Math.floor(rest / 128)) out.push(128 + (rest % 128));
  out.push(rest);
};

export const getFieldBytes = (numbers: readonly number[]): Bytes => {
  const out: number[] = [];
  numbers.forEach((n) => putNumber(out, n));
  return Uint8Array.from(out);
};

// undefined when the bytes are not such a list. A number that is not exact here is no fault of the program that sent it, so it is
// an error
export const getFields = (bytes: Uint8Array): readonly number[] | undefined => {
  const out: number[] = [];
  let [sum, unit] = [0, 1];
  for (const byte of bytes) {
    // a last part of 0 after others: Field.read takes only the shortest form
    if (byte === 0 && unit > 1) return undefined;
    const part = byte % 128;
    if (part > 0) sum += part * unit;
    if (!Number.isSafeInteger(sum)) throw Error("a number of 2^53 or more");
    if (byte >= 128) unit *= 128;
    else {
      out.push(sum);
      [sum, unit] = [0, 1];
    }
  }
  return unit === 1 ? out : undefined;
};
