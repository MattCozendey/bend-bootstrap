// the names in work/main.bendtt of the defs that a Lean copy has, without the ones that the book no longer has
import { readFileSync } from "node:fs";
const book = readFileSync(process.env.BOOK_AT ?? "work/main.bendtt", "utf8");
const has = new Set([...book.matchAll(/^(?:opaque )?(\S+) : /gm)].map(([, name]) => name));
const names = [...readFileSync(process.argv[2]!, "utf8").matchAll(/^def «\w+?\.([^»]+)» : Def/gm)].map(([, name]) => name!);
const at = (name: string) => ["", "Shared_2f_shared_3a_", "Book_2f_impl_3a_", "Eval_2f_impl_3a_", "Program_2f_impl_3a_"].map((p) => p + name).find((n) => has.has(n));
console.error("dropped:", names.filter((n) => at(n) === undefined).join(" "));
console.log(names.flatMap((n) => at(n) ?? []).join(","));
