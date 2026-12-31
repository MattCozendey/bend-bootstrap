import { writeFileSync, existsSync } from "node:fs";
import { runModule } from "../../src/Shared/shared.ts";
import { LARGE, PROGS, SMALL } from "./cases.ts";
const D = `${import.meta.dir}/`;
for (const p of PROGS) for (const [c, n] of [["spirv", "one"], ["group", "group"]]) if (n === "group" || !existsSync(`${D}${p}.one.spirv`) || process.env.ALL) runModule(`${D}${c}-compile.wasm`, `${D}${p}.book`, `${D}${p}.${n}.spirv`);
for (const [n, c] of Object.entries({ ...SMALL, ...LARGE })) { writeFileSync(`${D}${n}.in`, c.input); writeFileSync(`${D}${n}.want`, c.want); }
