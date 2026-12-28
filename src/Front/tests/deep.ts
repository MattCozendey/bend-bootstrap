// deep.ts BOOK.bendtt ..: a test that no def of these books has a match on a Nat literal deeper than Succ.deep
// (../Emit/impl.bend), where our parser lowers it in its own form. Below it, the form is bend -o's, which src/Front/tests/run.ts
// compares body for body; src/main.bend is too large for that test, so CI gives its book here. It prints each such def, and
// exits with 1 when there is one.

// imports

import { readFileSync } from "node:fs";
import { getBook, getDefs } from "../../Solver/scripts/bytes.ts";
import { readBook, type Term } from "../../Solver/scripts/protocol.ts";

// functions

const isTerm = (part: unknown): part is Term => Array.isArray(part);

const getParts = (term: Term): readonly Term[] => (term[0] === "Enu" ? [] : term.slice(1).filter(isTerm));

// the end of λ{(): λx => .. m(l)}, after the units and the variables that ride: a match applied to the field l of a Succ
const isHeld = (term: Term): boolean =>
  (term[0] === "Mat" && term[1] === "()" && term[3][0] === "Efq") || term[0] === "Lam"
    ? isHeld(term[2])
    : term[0] === "App" && term[3][0] === "Var" && (term[2][0] === "Prj" || term[2][0] === "Mat" || term[2][0] === "Efq");

// whether the term has a Succ whose field a match takes after the units that wait (Chain.succ of ../Emit/impl.bend)
const isDeep = (term: Term): boolean =>
  (term[0] === "Mat" && term[1] === "Succ" && term[2][0] === "Prj" && term[2][1][0] === "Lam" && isHeld(term[2][1][2])) ||
  getParts(term).some(isDeep);

// side effects

const deep = process.argv
  .slice(2)
  .flatMap((file) => readBook(getBook(getDefs(readFileSync(file)))).filter((def) => isDeep(def.type) || isDeep(def.body)).map((def) => `${file}: ${def.name}`));
deep.forEach((line) => console.log(line));
console.log(`${deep.length} defs with a match deeper than Succ.deep`);
process.exit(deep.length > 0 ? 1 : 0);
