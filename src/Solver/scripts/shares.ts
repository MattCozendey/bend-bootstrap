// The shares of the threads of a check (host.ts, and the bench src/Solver/Core/bench/run.ts). A def is found by itself
// (Proven of src/Solver/spec.bend), so any split of the book is right; what differs is the work. The cost of a def is its
// count of bytes.
//
// getShares: the solver of today gives its core a part that holds all that the asked defs rest on, and asks it for each
// def there that it does not know, so the work of a thread is the closure of its share, and not the share. A root is a def
// that nothing rests on; with all roots, the closures have each def. The roots go, the most costly one first,
// to the thread whose closure grows the least by them, among those that stay under a bound. The least bound for which all
// roots fit is found by halves: it is at least the closure of the most costly root, which one thread must check alone. A little
// more than it (SLACK) lets fewer threads do the work. Each def is then asked by the thread with the least work of those whose
// closure has it, where the work counts the bytes of the defs that the thread already asks, too: a core that stays checks its
// closure once, but each asked def is a question of its own.

// imports

import type { Name } from "./protocol.ts";

// types

// a def, the names that it has, and its cost
export type Refs = readonly [Name, Iterable<Name>, number];

// the defs that each thread asks for, and the cost of the closure of each share
export type Shares = { readonly shares: readonly (readonly Name[])[]; readonly costs: readonly number[] };

// constants

// how much over the least bound the work of a thread may be. On the book of src/main.bend (59,919 defs, 4 cores), 1 gives 4
// threads of 227, 227, 227 and 44 MiB, and FRESH=1 host.ts ends in 42 s; 1.02 gives 2 threads, of 234 and 94 MiB, in 55 s
const SLACK = 1;

// functions

export const getShares = (defs: readonly Refs[], count: number): Shares => {
  const size = defs.length;
  const index = new Map(defs.map(([name], i) => [name, i]));
  const cost = Float64Array.from(defs, ([, , bytes]) => bytes);
  const deps = defs.map(([, refs]) => Int32Array.from([...refs].flatMap((ref) => index.get(ref) ?? [])));
  const used = new Uint8Array(size);
  for (const list of deps) for (const dep of list) used[dep] = 1;
  // the closure of each root, as the indices of its defs, and its cost. A cycle that nothing outside it rests on has no
  // root, so a def that no closure has becomes one
  const stamp = new Int32Array(size).fill(-1);
  const seen = new Uint8Array(size);
  const closures: { readonly members: Int32Array; readonly cost: number }[] = [];
  const close = (root: number): void => {
    const members: number[] = [];
    const stack = [root];
    stamp[root] = closures.length;
    let total = 0;
    for (let at = stack.pop(); at !== undefined; at = stack.pop()) {
      members.push(at);
      seen[at] = 1;
      total += cost[at] ?? 0;
      for (const dep of deps[at] ?? []) {
        if (stamp[dep] === closures.length) continue;
        stamp[dep] = closures.length;
        stack.push(dep);
      }
    }
    closures.push({ members: Int32Array.from(members), cost: total });
  };
  for (let i = 0; i < size; i++) if (used[i] === 0) close(i);
  for (let i = size - 1; i >= 0; i--) if (seen[i] === 0) close(i);
  closures.sort((a, b) => b.cost - a.cost);
  const threads = Math.max(1, Math.min(count, closures.length));
  // the thread of each def, -1 for none, and the roots in a bound; undefined when they do not fit
  const getPacked = (bound: number): { readonly has: readonly Uint8Array[]; readonly loads: Float64Array } | undefined => {
    const has = Array.from({ length: threads }, () => new Uint8Array(size));
    const loads = new Float64Array(threads);
    for (const { members } of closures) {
      let [best, least] = [-1, Number.POSITIVE_INFINITY];
      for (let t = 0; t < threads; t++) {
        const mine = has[t] as Uint8Array;
        let more = 0;
        for (const at of members) if (mine[at] === 0) more += cost[at] ?? 0;
        const load = (loads[t] ?? 0) + more;
        if (load <= bound && (more < least || (more === least && load < (loads[best] ?? 0)))) [best, least] = [t, more];
      }
      if (best < 0) return undefined;
      loads[best] = (loads[best] ?? 0) + least;
      const mine = has[best] as Uint8Array;
      for (const at of members) mine[at] = 1;
    }
    return { has, loads };
  };
  let [low, high] = [closures[0]?.cost ?? 0, cost.reduce((a, b) => a + b, 0)];
  while (high - low > high / 1000) {
    const middle = (low + high) / 2;
    if (getPacked(middle) === undefined) low = middle;
    else high = middle;
  }
  const { has, loads } = getPacked(high * SLACK) ?? { has: [], loads: new Float64Array() };
  const shares: Name[][] = Array.from({ length: threads }, () => []);
  const asked = new Float64Array(threads);
  defs.forEach(([name], at) => {
    let [best, least] = [0, Number.POSITIVE_INFINITY];
    has.forEach((mine, t) => {
      const work = (loads[t] ?? 0) + (asked[t] ?? 0);
      if (mine[at] === 1 && work < least) [best, least] = [t, work];
    });
    asked[best] = (asked[best] ?? 0) + (cost[at] ?? 0);
    shares[best]?.push(name);
  });
  const kept = shares.flatMap((share, t) => (share.length > 0 ? [t] : []));
  return { shares: kept.map((t) => shares[t] ?? []), costs: kept.map((t) => loads[t] ?? 0) };
};

// getRuns: the threads get runs of the book of about equal cost, each def counted alone, for a solver that asks its core for
// the share only. A run of the book keeps the defs that rest on each other together
export const getRuns = (defs: readonly Refs[], count: number): Shares => {
  const total = defs.reduce((sum, [, , bytes]) => sum + bytes, 0);
  const threads = Math.max(1, Math.min(count, defs.length));
  const shares: Name[][] = Array.from({ length: threads }, () => []);
  const costs = new Array<number>(threads).fill(0);
  let [t, done] = [0, 0];
  for (const [name, , bytes] of defs) {
    if (t < threads - 1 && done + bytes / 2 > (total * (t + 1)) / threads) t++;
    shares[t]?.push(name);
    costs[t] = (costs[t] ?? 0) + bytes;
    done += bytes;
  }
  const kept = shares.flatMap((share, i) => (share.length > 0 ? [i] : []));
  return { shares: kept.map((i) => shares[i] ?? []), costs: kept.map((i) => costs[i] ?? 0) };
};
