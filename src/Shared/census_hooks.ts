// What src/Shared/progress.ts calls while bend2 checks a book, for the census of src/Shared/census.ts.
// It counts in place: a census has about 10^8 openings, so each may cost one or two map updates.

// imports

import { mkdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";

// types

// the time in ns, the openings, and the time by proof and by opened def
type Cost = { ns: number; opens: number; proofs: Map<string, number>; defs: Map<string, number> };

// constants

// the owner of what a proof costs before it opens a def of ours
const NONE = "(none)";
// the proofs, or defs, that a line names
const SHOWN = 5;
// a def whose file is a proof, a spec or one of the proofs' kits
const PROOF = /\/proofs\/|(^|\/)(proof|spec):|\/shared\/wasm\//;

// functions

const add = (map: Map<string, number>, key: string, ns: number): void => {
  map.set(key, (map.get(key) ?? 0) + ns);
};

const getCost = (costs: Map<string, Cost>, key: string): Cost => {
  const found = costs.get(key);
  if (found !== undefined) return found;
  const made = { ns: 0, opens: 0, proofs: new Map(), defs: new Map() };
  costs.set(key, made);
  return made;
};

const getMs = (ns: number): string => (ns / 1e6).toFixed(1);

const getTop = (map: ReadonlyMap<string, number>): string =>
  [...map]
    .sort(([, a], [, b]) => b - a)
    .slice(0, SHOWN)
    .map(([name, ns]) => `${name}=${getMs(ns)}`)
    .join(" ");

const getLines = (
  costs: ReadonlyMap<string, Cost>,
  getEnd: (name: string, cost: Cost) => string,
): string =>
  [...costs]
    .sort(([, a], [, b]) => b.ns - a.ns)
    .map(([name, cost]) =>
      [getMs(cost.ns), cost.opens, cost.proofs.size, name, getEnd(name, cost)].join("\t"),
    )
    .join("\n");

// the hooks of a census that goes to the folder dir
export const getCensus = (dir: string) => {
  // by proof, by opened def, and by owner: the def of ours that was opened last
  const proofs = new Map<string, Cost>();
  const defs = new Map<string, Cost>();
  const owners = new Map<string, Cost>();
  let [proof, def, owner] = [NONE, NONE, NONE];
  let last = Bun.nanoseconds();
  // the time since the last call goes to the def that was opened then
  const spend = (): void => {
    const now = Bun.nanoseconds();
    const ns = now - last;
    last = now;
    if (proof === NONE) return;
    const [byProof, byDef, byOwner] = [
      getCost(proofs, proof),
      getCost(defs, def),
      getCost(owners, owner),
    ];
    byProof.ns += ns;
    byDef.ns += ns;
    byOwner.ns += ns;
    add(byProof.defs, def, ns);
    add(byDef.proofs, proof, ns);
    add(byOwner.proofs, proof, ns);
    add(byOwner.defs, def, ns);
  };
  return {
    BEND_PROGRESS: (kind: string, _index: number, _length: number, name: string): void => {
      if (kind !== "def" && kind !== "pass") return;
      spend();
      if (kind === "def") {
        [proof, def, owner] = [name, NONE, NONE];
        return;
      }
      mkdirSync(dir, { recursive: true });
      writeFileSync(
        join(dir, "proofs.tsv"),
        getLines(proofs, (_, cost) => getTop(cost.defs)),
      );
      writeFileSync(
        join(dir, "defs.tsv"),
        getLines(defs, (_, cost) => getTop(cost.proofs)),
      );
      writeFileSync(
        join(dir, "owners.tsv"),
        getLines(owners, (file, cost) =>
          [
            PROOF.test(file) || file === NONE ? "proof" : "program",
            getTop(cost.defs),
            getTop(cost.proofs),
          ].join("\t"),
        ),
      );
      process.exit(0);
    },
    BEND_UNFOLD: (name: string): void => {
      spend();
      def = name;
      getCost(defs, name).opens += 1;
      getCost(proofs, proof).opens += 1;
      // the names of Base have no file before them
      if (!name.includes(":")) return;
      owner = name;
      getCost(owners, name).opens += 1;
    },
  };
};
