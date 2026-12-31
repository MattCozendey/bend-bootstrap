// The constants and the ids of the two dispatch modules, for src/Targets/Spirv/Machine/proofs/group_ok.bend. In the repo root:
//   mkdir -p .cache/t && bun tools/compile.ts handover/tools/lane_constants.bend .cache/t/probe.wasm && bun handover/tools/lane_constants.ts
// With --write behind the second command it also puts the numbers of the group module into group_ids.bend and group_lanes.bend; nothing else rests on them.
// It says for each: how many variables, the last id before the code (Wide), whether ok and the labels hold, and the constants.
import { readFileSync, writeFileSync } from "node:fs";
import { runModule } from "../../src/Shared/shared.ts";
const PROOFS = "src/Targets/Spirv/Machine/proofs/";
// f(0), .., f(n - 1) and then end, as nested pairs
const getPairs = (n: number, item: string, end: string): string => `(${item}, `.repeat(n) + end + ")".repeat(n);
const getLines = (ks: number[]): string => ks.join(", ").replace(/(.{1,150})(, |$)/g, "    $1,\n").trim().replace(/,$/, "");
const writeProofs = (vars: number, count: number, ks: number[]): void => {
  writeFileSync(`${PROOFS}group_ids.bend`, `import Base

# The numbers of the lane machine
# ===============================
#
# Made by handover/tools/lane_constants.ts from ../group.bend. ./group_ok.bend says that they are the ones of the shader; all proofs on its module take them from here.

# its variables
def Count() -> U32:
  ${vars}

def Vars() -> Nat:
  ${vars}n

# the id behind its constants
def Base() -> U32:
  ${18 + count}

def Constants() -> List<&2, U32>:
  [${getLines(ks)}]
`);
  const e = "{==}";
  const bodies: Record<string, string> = {
    ready: getPairs(2 * vars, e, "Unit{}"),
    consts: getPairs(count, `(${e}, ${e})`, "Unit{}"),
    vars: getPairs(vars + 2, `(${e}, ${e})`, "Unit{}"),
    seen: `(${getPairs(vars + 2, e, "Unit{}")}, ${e})`,
  };
  const file = `${PROOFS}group_lanes.bend`;
  const text = Object.entries(bodies).reduce((t, [name, body]) => t.replace(new RegExp(`(^def ${name}\\([^\\n]*:\\n)[^\\n]*`, "m"), (_, head: string) => `${head}  ${body}`), readFileSync(file, "utf8"));
  writeFileSync(file, text);
};
for (const [n, b] of [["wait", []], ["group", [1]]] as const) {
  writeFileSync(`.cache/t/${n}.in`, new Uint8Array(b));
  const t = performance.now();
  runModule(".cache/t/probe.wasm", `.cache/t/${n}.in`, `.cache/t/${n}.out`);
  const o = readFileSync(`.cache/t/${n}.out`);
  const w = Array.from({ length: o.length / 4 }, (_, i) => o.readUInt32LE(4 * i));
  console.log(n, `${(performance.now() - t).toFixed(0)} ms, vars ${w[0]} id ${w[1]} ok ${w[2]} fresh ${w[3]} words ${w[4]} ks ${w[5]}`);
  console.log(w.slice(6).join(", "));
  if (n === "group" && process.argv.includes("--write")) writeProofs(w[0]!, w[5]!, w.slice(6));
}
