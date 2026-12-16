// lower.ts
// ========
//
// Writes the BendTT lowering (bend/bend2/safe.ts, as `bend -o` does) of a .bend
// file whose book bend2 checks but for its holes (?TODO): each hole is read as
// a call of its own def, so that the defs that name a hole stay in the output.
// Only the defs with a hole, and the proofs that call them, differ from what
// `bend -o` will write once the holes are filled; from its output,
// src/Shared/scripts/Defs.lean writes Lean versions of only the defs and types
// that name no hole (src/Joining/Generated/Trusted.lean).
// Temporary: once no hole is left, delete this file, and `getLower` becomes `getBend` on
// `main.bend`.
//
//   cd src && bun Shared/lower.ts main.bend out.bendtt

import * as Bend from "../../bend/bend2/bend.ts";
import * as Safe from "../../bend/bend2/safe.ts";
import { getArgs } from "./shared.ts";

const [file, out] = getArgs("FILE", "OUT");
const book = Bend.book_nil();
await Bend.book_load(book, file, "", new Map<string, string | null>());
Bend.book_valid(book, 0);
let holes = 0;
const fill = (x: any, self: string, seen: Set<any>): any => {
  if (x === null || typeof x !== "object") return x;
  if (x.$ === "Hol") {
    holes += 1;
    return { $: "Ref", k: self };
  }
  if (seen.has(x)) return x;
  seen.add(x);
  for (const k of Object.keys(x)) {
    if (k !== "s") x[k] = fill(x[k], self, seen);
  }
  return x;
};
for (const k in book.tlds) {
  const t: any = book.tlds[k];
  if (t.$ === "Def" && t.e) t.e = fill(t.e, k, new Set());
}
const oos = Safe.safe_emit(book, out);
console.log(`${holes} holes read as calls`);
if (oos.length !== 0) console.log("out of scope:\n" + oos.join(""));
