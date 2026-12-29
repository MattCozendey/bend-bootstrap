// The real programs of census.ts, in two groups. The compiler is tuned on the open ones. The
// closed ones are for a merge only, and nobody looks into them to find what to do next: a change
// that helps the open ones much more than the closed ones fits the benchmarks, and not the
// language.
//
// Most are of the untrusted compiler (bend/bench/runtime), each at the small size that its file
// gives with the checksum. The others are ours. Of that folder, histogram is missing, because its
// arrays are unsafe.

// imports

import { readFileSync } from "node:fs";
import { join } from "node:path";
import { REPO } from "../../Shared/shared.ts";
import { getRandom, getWork } from "./programs.ts";

// types

type Bytes = Uint8Array<ArrayBuffer>;

// file: its .bend file; text: what is written to it first; expect: its output, where we know it
export type Real = {
  readonly name: string;
  readonly file: string;
  readonly text?: string;
  readonly input: Bytes;
  readonly expect?: Bytes;
};

// functions

// how call's checksum becomes the output of a program
const getMain = (call: string): string => `def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  S.u32_bytes(${call})
`;

// a program of the untrusted compiler: call gives its checksum, where M is its main.bend
const getTheirs = (name: string, call: string, checksum: number, from = "bench/runtime"): Real => ({
  name,
  file: getWork(`real_${name}.bend`),
  text: `import Base
import ../../src/Compiler/bench/shared.bend as S
import ../../bend/${from}/${name}/main.bend as M

${getMain(call)}`,
  input: new Uint8Array(0),
  expect: new Uint8Array(Uint32Array.of(checksum).buffer),
});

// the same for one with floats, where call is a call in its main.bend. The operations of F32 are
// opaque in a book of `bend -o`, so it calls the defs that a module has in their place
const getFloats = (name: string, call: string, checksum: number): Real => ({
  ...getTheirs(name, call, checksum),
  text: readFileSync(join(REPO, "bend/bench/runtime", name, "main.bend"), "utf8")
    .replace(/^def main[^]*$/m, getMain(call))
    .replace(/\b(?:F32\.\w+|U32\.to_f32)(?=\()/g, "Fl.Host.$&")
    .replace(
      /^import Base\r?\n/m,
      `import Base
import ../../src/Compiler/bench/shared.bend as S
import ../../src/Front/Host/float.bend as Fl
`,
    ),
});

// a program of progs/, on this many bytes
const getOurs = (name: string, size: number): Real => ({
  name,
  file: join(import.meta.dirname, "progs", `${name}.bend`),
  input: getRandom(size),
});

export const getOpen = (): readonly Real[] => [
  getTheirs("editdist", "M.batch(2n, 0)", 2065873279),
  getTheirs("gameoflife", "M.cfin(M.batch(1n, 0, 2n))", 2601177279),
  getTheirs("kmeans", "M.rbatch(6n, 0, 7n)", 4219097976),
  getTheirs("lexer", "M.batch(8n, 0)", 1822208108),
  getTheirs("mandelbrot", "M.rend(2n, 7n)", 887240761),
  getTheirs(
    "merkle",
    "M.mrk(M.audit(M.build(4n, 0)), M.pverify(M.pgen(4n, 13, 0), M.leafh(13)))",
    524568222,
  ),
  getFloats("nbody", "run(7n, st())", 2215450620),
  getTheirs("queens", "M.run(10n, 5, 625)", 774553824),
  getFloats("raytrace", "rowf(6n, 0, 63, 80, U32.to_f32(40), U32.to_f32(32))", 402971),
  getTheirs("symreg", "M.run(6n, 42, 32n, 16n)", 2490246820),
  getTheirs("tree-bitonic", "M.stat_out(M.scan(M.bsort(8n, False{}, 0)))", 971629740),
  getTheirs("tree-radix", "M.chk_out(M.chk(M.sort(M.gen(8n, 0))))", 366571299),
  getOurs("rev", 20_000),
  getOurs("inc", 5_000),
  getOurs("count", 2_000),
  getOurs("deep", 20_000),
  getOurs("sort", 200),
  getOurs("word", 20),
  getOurs("tree", 2_000),
  getOurs("text", 1_000),
];

export const getClosed = (): readonly Real[] => [
  getTheirs("bfs", "M.batch(4n, 0)", 512822161),
  getTheirs("hashmap", "M.batch(2n, 0, 256n)", 4206244792),
  getTheirs(
    "pure_par_sort",
    "M.pick(U32, M.ascending(9n, 0n, M.sort(9n, True{}, M.gen(9n, 0n))), 1, 0)",
    1,
    "demos",
  ),
  getTheirs("terrain", "M.batch(4n, 0, 5n)", 4236200168),
  getTheirs("tree-matmul", "M.batch(2n, 0, 3, 3, 3n)", 4292995302),
];
