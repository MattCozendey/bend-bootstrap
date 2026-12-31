// check.ts FILE.bend ..: our own solver checks each file, together with all that it imports. It says which defs it does not find, and how many it
// finds, and it exits with 1 when one is missing or when there is no book.
//
// A law without its proof has no place in a book. So the book of a file also gets the files that prove the laws in it, wherever they are in src.
// Not checked: a template that nothing in the book uses. The check of all of src/main.bend stays the one that counts (tools/verdict.ts).

// imports

import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join, posix, relative, resolve } from "node:path";
import { getPosixPath, REPO } from "../src/Shared/shared.ts";

// types

// names: the files that it imports by their names in it. laws: those that it states
type Source = { readonly names: ReadonlyMap<string, string>; readonly laws: readonly string[]; readonly defs: readonly string[] };
type Sources = ReadonlyMap<string, Source>;
// the files that prove a law, by the file and the name of the law
type Proofs = ReadonlyMap<string, readonly string[]>;

// constants

const MAIN = "src/main.bend";
const IMPORT = /^import (\.\S+) as (\w+)/gm;
const LAW = /^law ([\w.~]+)/gm;
const DEF = /^def ([\w.]+)/gm;

// functions

const getSource = (path: string): Source => {
  const text = readFileSync(join(REPO, path), "utf8");
  return {
    names: new Map([...text.matchAll(IMPORT)].map(([, to = "", name = ""]) => [name, posix.join(posix.dirname(path), to)])),
    laws: [...text.matchAll(LAW)].map(([, name = ""]) => name),
    defs: [...text.matchAll(DEF)].map(([, name = ""]) => name),
  };
};

const getKey = (path: string, law: string): string => `${path}:${law}`;

const getProofs = (sources: Sources): Proofs => {
  const laws = new Set([...sources].flatMap(([path, { laws }]) => laws.map((law) => getKey(path, law))));
  const proofs = [...sources].flatMap(([path, { names, defs }]) =>
    defs.flatMap((def) => {
      const [name = "", ...rest] = def.split(".");
      const from = names.get(name);
      return [getKey(path, def), ...(from === undefined ? [] : [getKey(from, rest.join("."))])].filter((key) => laws.has(key)).map((key) => [key, path] as const);
    }),
  );
  return new Map([...Map.groupBy(proofs, ([key]) => key)].map(([key, found]) => [key, found.map(([, path]) => path)]));
};

// seen, with the files and all that they import
const getReach = (sources: Sources, paths: readonly string[], seen: ReadonlySet<string>): ReadonlySet<string> =>
  paths.reduce((found, path) => {
    const source = sources.get(path);
    return source === undefined || found.has(path) ? found : getReach(sources, [...source.names.values()], new Set([...found, path]));
  }, seen);

// roots, and the files that prove what is still open in their book. A file that src/main.bend has goes first
const getClosed = (sources: Sources, proofs: Proofs, main: ReadonlySet<string>, roots: readonly string[]): readonly string[] => {
  const seen = getReach(sources, roots, new Set());
  const open = [...seen]
    .flatMap((path) => (sources.get(path)?.laws ?? []).map((law) => proofs.get(getKey(path, law)) ?? []))
    .find((found) => found.length > 0 && !found.some((path) => seen.has(path)));
  const proof = open?.find((path) => main.has(path)) ?? open?.[0];
  return proof === undefined ? roots : getClosed(sources, proofs, main, [...roots, proof]);
};

const run = (args: readonly string[], env: Readonly<Record<string, string>>): { readonly isOk: boolean; readonly said: string } => {
  const { success, stdout, stderr } = Bun.spawnSync(["bun", ...args], { cwd: REPO, env: { ...process.env, ...env } });
  return { isOk: success, said: `${stdout}${stderr}` };
};

const isFound = (roots: readonly string[], folder: string): boolean => {
  const [root, book, bytes, log] = ["root.bend", "book.bendtt", "book.bytes", "log"].map((name) => join(folder, name)) as [string, string, string, string];
  writeFileSync(root, ["import Base", ...roots.map((path, i) => `import ${getPosixPath(relative(folder, join(REPO, path)))} as R${i}`), ""].join("\n"));
  const written = run(["tools/compile.ts", root, book], { UNCHECKED: "1" });
  if (!written.isOk) {
    console.log(`  no book: ${written.said.trim()}`);
    return false;
  }
  const { said } = run(["src/Solver/scripts/host.ts", "bin/solver.wasm", book, bytes, log], { FRESH: "1", THREADS: "1" });
  const lines = said.split("\n").filter((line) => /NOT FOUND|the solver finds|rror/.test(line));
  console.log(lines.map((line) => `  ${line}`).join("\n"));
  const [, found, all] = /the solver finds (\d+) of (\d+)/.exec(said) ?? [];
  return found !== undefined && Number(found) > 0 && found === all;
};

// side effects

const files = process.argv.slice(2).map((file) => getPosixPath(relative(REPO, resolve(file))));
if (files.length === 0) {
  console.error("usage: bun run solvercheck FILE.bend ..");
  process.exit(1);
}
const paths = [...new Bun.Glob("src/**/*.bend").scanSync(REPO)].map(getPosixPath).filter((path) => !path.includes("/tests/"));
const sources: Sources = new Map([...new Set([...paths, ...files])].map((path) => [path, getSource(path)]));
const proofs = getProofs(sources);
mkdirSync(join(REPO, ".cache"), { recursive: true });
const main = getReach(sources, [MAIN], new Set());
const results = files.map((file) => {
  const start = performance.now();
  const folder = mkdtempSync(join(REPO, ".cache", "check-"));
  const roots = getClosed(sources, proofs, main, [file]);
  console.log(`${file}, with ${roots.length - 1} files that prove its laws`);
  const isOk = isFound(roots, folder);
  rmSync(folder, { recursive: true });
  console.log(`  ${((performance.now() - start) / 1000).toFixed(0)} s`);
  return isOk;
});
process.exit(results.every(Boolean) ? 0 : 1);
