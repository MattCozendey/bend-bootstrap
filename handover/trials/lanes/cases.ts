// cases.ts ROOT OUT: the inputs and the wanted outputs of the programs, in the folder OUT
import { writeFileSync } from "node:fs"; import { join, resolve } from "node:path";
const [root, out] = process.argv.slice(2) as [string, string], g = await import(resolve(root, "src/Targets/shared/tests/gates.ts"));
const cases = { work_even: g.getWorkCase("even", 5, 60, 11), work_chain: g.getWorkCase("chain", 30, 60, 12), work_four: g.getWorkCase("four", 3, 60, 16), work8: g.getWorkCase("even", 8, 890, 7), keep: g.getKeepCase(8, 6, 17), keep11: g.getKeepCase(11, 40, 22) };
for (const [k, c] of Object.entries(cases)) { writeFileSync(join(out, `${k}.in`), c.input); writeFileSync(join(out, `${k}.want`), c.want) }
