// progress.ts ARGS…: bend2's CLI (`bend ARGS…`), saying on stderr what it does, which bend2 does
// not, each line after the time in ms: `bend2 load FILE` when it reads a file, `bend2 def I N NAME` when it starts to check the
// I-th of the book's N entries, then, translating the book to BendTT, `bend2 pass` when a pass
// starts and `bend2 tt NAME` when a def of the book has gone out. With CENSUS=1 it also counts
// each unfolding of a def, over the whole run, and every CENSUS_EVERY unfoldings and at the end
// says `bend2 census TOTAL NAME=COUNT…`, the most unfolded first: what the checker spends its
// time on, summed across all defs. It patches bend2's sources as
// Bun loads them, as bend/tools/bend-cache does (AGENTS.md 2.4.2: the submodule stays as it is),
// and stops when a patch no longer matches exactly once. Its output comes from a patched bend2, so it is not
// `bend -o` (AGENTS.md 3.7.3): src/verdict.ts uses it only for a forecast.
//
//   bun src/Shared/progress.ts src/main.bend -o main.bendtt

// imports

import { readFileSync, realpathSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { REPO } from "./shared.ts";

// types

type Hook = (...words: Array<string | number>) => void;

// constants

const BEND2 = realpathSync(join(REPO, "bend", "bend2"));
const CENSUS_EVERY = 50_000_000;
// the most unfolded defs that a census line names
const CENSUS_SHOWN = 60;

// each patched file: each edit replaces its text, which must occur once, with that text and a call
const PATCHES: Record<string, ReadonlyArray<readonly [string, string]>> = {
  "bend.ts": [
    [
      'const text  = fs.readFileSync(real, "utf8");',
      "(globalThis as any).BEND_PROGRESS?.('load', real);",
    ],
    ["const rf: HTerm = tm;", "(globalThis as any).BEND_UNFOLD?.((tm as any).k);"],
    [
      "const fin = last.get(k) === i;",
      "(globalThis as any).BEND_PROGRESS?.('def', i, book.order.length, k);",
    ],
  ],
  "main.ts": [["if (import.meta.main", " || (globalThis as any).BEND_PROGRESS !== undefined"]],
  "safe.ts": [
    ["const g0 = groups.size;", "(globalThis as any).BEND_PROGRESS?.('pass');"],
    ["roots.push([k, ...root_emit(e, k)]);", "(globalThis as any).BEND_PROGRESS?.('tt', k);"],
  ],
};

// functions

const getPatched = (file: string): string =>
  (PATCHES[file] ?? []).reduce((src, [at, call]) => {
    if (src.split(at).length !== 2) {
      console.error(`progress.ts: drift: bend2/${file} no longer has exactly one "${at}"`);
      process.exit(2);
    }
    return src.replace(at, at.endsWith(";") ? `${at} ${call}` : `${at}${call}`);
  }, readFileSync(join(BEND2, file), "utf8"));

// side effects

// each line stamped here, in bend2's process, so that a slow reader can't skew its times
const hook: Hook = (...words) => console.error([Date.now(), "bend2", ...words].join(" "));
Object.assign(globalThis, { BEND_PROGRESS: hook });
if (process.env.CENSUS === "1") {
  // counts in place: a census adds one map update per unfolding, so it stays cheap
  const counts = new Map<string, number>();
  const sayCensus = () =>
    hook(
      "census",
      [...counts.values()].reduce((sum, n) => sum + n, 0),
      ...[...counts.entries()]
        .sort((a, b) => b[1] - a[1])
        .slice(0, CENSUS_SHOWN)
        .map(([name, n]) => `${name}=${n}`),
    );
  let unfolded = 0;
  Object.assign(globalThis, {
    BEND_UNFOLD: (name: string) => {
      counts.set(name, (counts.get(name) ?? 0) + 1);
      unfolded += 1;
      if (unfolded % CENSUS_EVERY === 0) sayCensus();
    },
  });
  process.on("exit", sayCensus);
}
Bun.plugin({
  name: "bend2-progress",
  setup: (build) => {
    build.onLoad({ filter: /[\\/]bend2[\\/](bend|main|safe)\.ts$/ }, ({ path }) => ({
      contents: getPatched(path.replace(/^.*[\\/]/, "")),
      loader: "ts",
    }));
  },
});
await import(pathToFileURL(join(BEND2, "main.ts")).href);
