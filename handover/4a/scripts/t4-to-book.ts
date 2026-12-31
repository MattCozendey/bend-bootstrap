// usage: bun t4-to-book.ts IN.bendtt OUT.book, in a folder with src/Solver/scripts: the bytes of a text book
import { readFileSync, writeFileSync } from "node:fs";
import { getBook, getDefs } from "../../src/Solver/scripts/bytes.ts";
writeFileSync(process.argv[3]!, getBook(getDefs(readFileSync(process.argv[2]!))));
