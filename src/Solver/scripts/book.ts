// Writes the bytes of the whole book of a .bendtt file, for the development loop (bytes.ts says who else makes them).
//
//   bun src/Solver/scripts/book.ts prog.bendtt prog.book

// imports

import { readFileSync, writeFileSync } from "node:fs";
import { getArgs } from "../../Shared/shared.ts";
import { getBook, getDefs } from "./bytes.ts";

// side effects

const [source, target] = getArgs("<prog.bendtt>", "<prog.book>");
writeFileSync(target, getBook(getDefs(readFileSync(source))));
