---
name: shared-first-domains
description:
  "Check shared modules first and keep every domain folder strictly domain-specific. Use before
  declaring any new type, container, codec, control-flow helper, proof combinator, or
  target-agnostic pass, and during every refactor or review."
---

# Shared-First Domains

Domain folders exist to express **domain rules**, not to reinvent trees, maps, sets, queues,
codecs, or proof boilerplate. Every general structure that hides inside a domain folder gets
re-implemented and re-proved in every other domain that needs it.

## 1. Scan Shared First

Before declaring ANY `type`, data structure, algorithm, codec, or proof lemma:

1. Check `src/Shared/` (and `src/Shared/proofs/` for proofs).
2. Check the nearest ancestor `shared/` layer (such as `src/Targets/shared/`).
3. Reuse what exists. If an existing shared module is close, generalize it (using compile-time `~`
   parameters for zero runtime cost) instead of adding a domain-local copy.

## 2. The Domain Purity Test

Before putting a `type` or `def` inside a named domain folder (`Compiler/*`, `Targets/<target>/*`,
`Solver/*`, `Front/*`, `Demand/*`, `Incremental/*`, `Session/*`, `Model/*`):

Ask: **"Does this concept intrinsically depend on this domain?"**

- **NO** — it is a tree, bit-tree, leaf tree, trie/map, set, sort, queue/deque, random-access list,
  vector, binary path, pair/entry, wire codec, short-circuiting control-flow helper, generic
  list/bool/nat/word law, or IR-agnostic proof combinator:
  - It **MUST NOT** live in a domain folder. Put it in `src/Shared/` (or `src/Shared/proofs/`).
- **Target-agnostic** — it speaks of an abstract target/backend, never naming WASM, SPIR-V, x86, or
  PTX:
  - Put it in `src/Targets/shared/` (or the relevant ancestor `shared/`), parameterized at compile
    time with `~`.
- **Import direction is one-way:**
  - `src/Shared/` imports ONLY `Base` and `src/Shared/`. Never a compiler, solver, front, or target.
  - `src/Targets/shared/` imports ONLY `Base`, `src/Shared/`, upstream compiler IRs, and
    `src/Targets/shared/`. Never a concrete target.

## 3. One Concept -> One Representation (Including Inside Shared)

- Never add a second container, path, codec, or proof kit beside an existing one unless it earns
  its place with a proven equivalence AND a measured speedup for its access pattern.
- Compress **within** `src/Shared/` too. When a new shared abstraction subsumes an older shared
  type or lemma, unify them and delete the old one in the same change.
- For large sum types (IRs like `Term`, `Code`, `Ins`), build ONE reusable child-view / eliminator
  per IR instead of repeating 30-case `match` blocks across dozens of proof files.

## 4. Layout, Parallelism, Big-O, and No Forced Eagerness

When designing or generalizing a shared module:

- **Data layout first, zero overhead:** Match callers' exact representation via compile-time `~`
  parameters and unboxed constructors. Never force extra wrapper or conversion layers.
- **Parallel-allowing by default:** Prefer associative, order-independent, mergeable structures
  (`Leaf`, `Tree`, `BitTree`, canonical hash tries) over sequential `List` folds or
  insertion-order-dependent trees — even if today's implementation runs sequentially.
- **No hidden `O(n^2)`:** Never linearly scan, sort-insert, or `List.append` inside a loop over a
  growing structure.
- **No forced eagerness:** Never force evaluation of dead branches (such as `Bool.pick`,
  `Bool.and`/`Bool.or`, or `Maybe.default` with non-trivial calls) or require eager full-list
  materialization when a short-circuiting or lazy interface allows skipping work.

## 5. Pre-Flight Checklist

Before keeping any new `type` or helper in a domain file, verify all four:

1. Searched `src/Shared/` and ancestor `shared/` first.
2. Confirmed the type/helper genuinely names concepts of this domain (cannot live in `Shared` or
   `Targets/shared`).
3. Confirmed no sibling domain or `Shared` module already solves the same shape.
4. Confirmed zero regression in runtime, compile time, check time, parallelism, big-O, or laziness.
