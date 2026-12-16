---
name: experimental-bend-spec
description:
  "Experimental. Split a Bend module into a self-contained spec (spec.bend), its proof (impl.bend)
  and the tests it earned (tests.bend). Use with bend2 before you write, review or check a module's
  laws or tests, or code that calls the module."
---

# Bend spec (experimental)

Source: https://github.com/LeeeeT/winning-is-possible

## Why

A law whose expected behavior depends on the code under test is weak: an agent can change an
internal helper and make the law pass while meaning less. A caller bug has one of two causes:

1. The spec is not complete.
2. The caller relies on a property that the spec does not state.

At the same time, Bend type-checks the entire transitive import graph before running a program and
rejects any unfilled `law`. When extrinsic proofs live in `proof.bend` / `proofs/` so runtime
callers do not load them, `impl.bend` must **never** import `spec.bend` — otherwise every runtime
caller pulls in unfilled proof `law`s and fails to run.

The uniform 3-part layout (`impl.bend` + `spec.bend` + `proof.bend` XOR `proofs/`) resolves both
constraints: `spec.bend` imports `./impl.bend` **only** for the public types and operations under
test (the LHS), while every predicate and reference definition (the RHS) lives in `spec.bend`,
`Base`, or a trusted reference/shared module.

## Layout

- `shared.bend` (optional, see feature layout): A self-contained helper module shared across layers.
  It imports only Base and the `shared` of each layer on the path from it up to `src/`. When a
  shared module grows large or has extrinsic proofs, give it its own folder using the same 3-part
  layout (`impl.bend` + `spec.bend` + `proof.bend` XOR `proofs/`) so runtime callers never load its
  laws or proofs.
- `impl.bend`: the runtime types, public operations, and any intrinsic proof witnesses that runtime
  callers consume. It **never** imports `spec.bend`, `proof.bend`, or `proofs/` (neither its own nor
  an ancestor `shared`'s). You can rewrite it freely.
- `spec.bend`: the behavioral contract (claims/laws) for the module's public interface. It imports
  Base, ancestor `shared` modules, any trusted reference model, and `./impl.bend` **strictly for the
  public types and operations under test**. The user owns it.
- `proof.bend` XOR `proofs/` (optional): extrinsic proofs filling every `law` in `spec.bend` (proofs
  that runtime callers never consume). It may import Base, its own `spec.bend` and `impl.bend`,
  ancestor `shared` modules (including their `spec.bend` and `proof.bend` / `proofs/`), and another
  feature's `spec.bend` (plus its `proof.bend` / `proofs/` only to fill its laws). Runtime callers
  never import it; verification entrypoints and higher-level proofs do.
- `tests.bend` (optional): the tests that the module earned (see Tests).
- A runtime caller imports `impl.bend` (never `spec.bend` or `proofs/`) and uses only its public
  types and operations.
- Bend checks the proofs of a file that has or imports foreign or unsafe code, but that file never
  prints ALL PROOFS CHECK. Read its errors: a def that relies on foreign code is not a broken proof.

## spec.bend

- **Public-interface safety rule**: `spec.bend` may reference `./impl.bend` **only** for the public
  types and operations being specified (the LHS of each law). Never reference internal helpers from
  `impl.bend` to define expected behavior, invariants, or postconditions (the RHS):
  - If an agent rewrites an operation in `impl.bend`, it must still satisfy the untouched RHS in
    `spec.bend`.
  - If an agent changes a public type's constructors in `impl.bend`, `spec.bend` fails to type-check
    immediately.
- Name laws verbosely after the exact property they guarantee (e.g.
  `stable_sort_preserves_elements_and_order`, `bounded_search_only_weakens_answers_to_unknown`).
- State each property that a caller relies on. Common misses:
  - one step at a time equals all steps at once;
  - the start value;
  - how text is counted (code points, not UTF-16 units);
  - what happens when an expected part is missing.
- Do not fix a detail that no caller relies on.

## impl.bend

- Keep the public types and operations clear and well-typed; keep internal helpers private by
  convention (never referenced from `spec.bend`).
- Never import `spec.bend` or `proofs/` from `impl.bend`.
- The bend2 rules apply.

## Tests

A test is a yellow flag. It must earn its place. Make the module correct by construction:

1. A type that cannot hold a wrong value.
2. Else, a claim in `spec.bend` that `impl.bend` (or `proof.bend` / `proofs/`) proves. Prove it by structure (induction, symmetry,
   a lemma), not by a case for each value, so that the proof stays small. A case split is fine only
   when the cases are few (two Bools).
3. Only if neither can state the behavior, a test (its kinds: the bend2 skill, Checks).

A test starts with a comment that says why steps 1 and 2 cannot state the behavior. It ends with the
`#|` lines that its run must print.

## Caller

- If a caller relies on a fact that no law states, add the law or remove the reliance.
- Still trusted, not proven: the caller code itself, speed, and the Bend compiler and runtime.

## Folder structure and shared modules

- Establish general guarantees in the appropriate shared layer. Preserve every caller guarantee.
  Keep only genuine domain-specific requirements in domain code. Require extraction to reduce
  total complexity.
- Features are onion-like. For each layer(probably in `src` or `features`), there may be a
  `shared.bend` file XOR a `shared` folder if the utility earns it(file grows too large or has
  effects, for example). A `shared` folder, being a feature, may too contain `shared.bend` XOR a
  nested `shared` folder if needed.
- A module may import any module in the `shared` tree of an ancestor folder, at any depth, unless
  that tree contains the module itself. So a module never imports a sibling or a cousin, and an
  import never makes a cycle. Inside a `shared` folder, the nested `shared` holds what its modules
  share.
- When modules in different layers need one helper, move the helper to the `shared` of their
  nearest common ancestor layer, not higher.
- A module that needs another feature, not one of its helpers, imports that feature's `spec.bend`
  and `impl.bend` (see Layout), never its `shared`. Do not move a feature into a `shared` module to
  get around the rule above.
