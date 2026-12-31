import { compile, readFileSync } from "./helper.ts";
const g = readFileSync("wbook.wasm");
for (const b of ["work","keep","share"]) console.log(b, [0,1,3,2].map(m => compile(g, m, readFileSync(b + ".book")).length));
