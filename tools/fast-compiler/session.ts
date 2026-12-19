// Binary transport only. The Wasm compiler owns all edit and lookup semantics.
export type Edit = { kind: "insert" | "replace" | "delete"; definition: Uint8Array };
export type Batch = { fuel: number; edits: readonly Edit[] };

export function encodeSession(initial: Uint8Array, batches: readonly Batch[]): Buffer {
  if (!batches.length) throw Error("a session needs at least one publication");
  const op = { insert: 1, replace: 2, delete: 3 };
  const end = Buffer.from([255, 0]);
  const parts: Uint8Array[] = [];
  for (const [i, { fuel, edits }] of batches.entries()) {
    if (!Number.isInteger(fuel) || fuel < 0 || fuel > 255) throw RangeError("fuel must be a byte");
    parts.push(Buffer.from([fuel]));
    for (const { kind, definition } of edits) {
      if (!Object.hasOwn(op, kind)) throw Error("invalid edit kind");
      parts.push(Buffer.from([op[kind]]), definition, end);
    }
    parts.push(Buffer.from([i + 1 === batches.length ? 4 : 0]));
  }
  parts.push(initial);
  return Buffer.concat(parts);
}

export function decodeSession(bytes: Buffer, expected: number): Buffer[] {
  const modules = [];
  for (let at = 0; at < bytes.length;) {
    const n = bytes.readUInt32LE(at);
    at += 4;
    if (!n || n > bytes.length - at) throw Error("invalid module length");
    modules.push(bytes.subarray(at, at + n));
    at += n;
  }
  if (!expected || modules.length !== expected) throw Error("incomplete session");
  return modules;
}
