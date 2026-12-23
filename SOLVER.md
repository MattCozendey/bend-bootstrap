# SOLVER

The hand-over of the supersolver, for an agent that continues the work. `README.md` reigns, then
`AGENTS.md`. `TODO.md` has the owner's decisions and each measured number; this file does not
repeat them.

## 1. What it is

One part under the Solver Contract (`src/solver_contract/`). It checks, refutes, fills and
suggests. The checker and the synthesizer are facets of it, not parts beside it.

The owner's aims, in his order: fast refutation first; then speed, scale, incrementality and
traceability, with no easy form first; more speed than Bend's JS checker in each case; each
certain answer proven to imply the theory of the Lean kernel (`bend/bend2/bendtt.lean`). Lean
runs only as an optional verdict. Many agents use one supersolver at once, and some of them
are weak: one reply must carry all that they need.

## 2. The laws

Write a law's statement first, then fill its proof. The owner reads statements, not proofs.

| Law | Statement | Proof |
| --- | --- | --- |
| The supersolver meets the contract | `Law.Meets` in `src/Solver/laws.bend` | not written |
| An edit of what represents an instance represents the edited instance | `Law.Edit` in `src/Solver/laws.bend` | not written |
| A proven def is well typed and live in Lean's theory | below, approved by the owner | not written |
| A counterexample means that no proof exists, in Lean's theory | below, approved by the owner | not written |

`Represents` in `laws.bend` has two halves. `Sound`: what the compiled instance has as proven
is proven in the instance's book. `Tracked`: after any edit, what it has as proven, and what
the edit does not give to ask again, is proven in the edited book.

The domain is `src/Solver/spec.bend`. `Proven<ds, k>` asks for a set of defs that holds `k` and
in which each def is good: so a def is proven only with each def that it rests on. `found`
means that some world matches the question; the world of the book's own bodies is the one that
the supersolver uses.

A suggestion (`Solver.fill`) has no law. It is no operation of the solver in the contract's
sense, and a caller takes no verdict from it. Its body becomes a fact only when the caller
sends it as an edit and asks. No suggestion changes the kept book.

The two Lean statements (not in a Lean file yet):

```lean
theorem proven_is_well_typed (hB : Book.WellTyped B ∧ Book.Live B) (hS : Contains B solverVersion)
    (hp : Has B p (provenOf ds k)) :
    ∃ ks d, Book.get (keep ds ks) k = some d ∧
      Book.WellTyped (keep ds ks) ∧ Book.Live (keep ds ks)

theorem counter_has_no_proof (hB : Book.WellTyped B ∧ Book.Live B) (hS : Contains B solverVersion)
    (hp : Has B p (counterOf ds T)) :
    ∃ ks, ∀ C, Book.WellTyped C → Book.Live C →
      (∀ k d, Book.get (keep ds ks) k = some d → Book.get C k = some d) →
      ¬ ∃ q, Has C q T
```

Each `none` on a True claim is to come with a counterexample that the page lists.

Do not change a statement that is proven already (`src/statements.txt`); add only.

## 3. The files

| File | What it has |
| --- | --- |
| `src/solver_contract/` | the contract, copied from `parable`; `proofs/nums.bend` is ours |
| `src/Theory/impl.bend` | the kernel's relations as Bend types: `Par`, `Pars`, `Conv`, `Fits`, `Typed` |
| `src/Theory/live.bend` | the kernel's live check as Bend functions, on the book as a list |
| `src/Theory/proofs/` | the first lemmas on `Par` and `Pars` |
| `src/Solver/spec.bend` | the domain: worlds, `Proven`, `Unrefuted`, `Holds`, `domain()` |
| `src/Solver/laws.bend` | the solver as a `Contract.Solver`, and the laws as types |
| `src/Solver/impl.bend` | the four operations, the proof of a def with all that it rests on, the edit, the trace, the fill |
| `src/Solver/Terms/impl.bend` | the solver's terms: a def is its index, a label is a number |
| `src/Solver/Terms/machine.bend` | the evaluator, the table by index, the log of reads |
| `src/Solver/Terms/conv.bend` | conversion and fitting |
| `src/Solver/Terms/check.bend` | the typing rules |
| `src/Solver/Terms/live.bend` | the live check on the solver's terms |
| `src/Solver/Terms/subst.bend`, `quote.bend` | substitution; a value back to a term |
| `src/Solver/Terms/synth.bend` | the search for a body |
| `src/Solver/Terms/show.bend` | a term as text, in the form of the kernel's printer |
| `src/supersolver.bend` | the session program; its header lists the commands |
| `src/Solver/scripts/` | `WriteAll.lean` writes a whole book; `drive.ts` drives a session and times it |

## 4. How an answer comes

- `found` for "the def is proven": the def's own check passed, and so did the check of each
  def that a check of the proof read. `Prove.go` in `impl.bend` walks them. A check that passed
  before, and whose reads did not change, does not run again.
- `unknown` comes with a hint: the def did not check, a def that it rests on did not, the fuel
  ended, or the supersolver has no way yet. A hint is no fact.
- Each check logs the defs whose type or body it read. A row has its reads. The session keeps,
  for each read, the defs that made it.
- An edit gives the defs to ask again: the def, then each def that rests on it. The own check
  runs again only for the def and for the direct users of what changed.
- A fill searches by the type: λ, split, `{==}`, rewrite with a rule matched to the goal (the
  def itself as the hypothesis of an induction, a variable, a law of the book above the def),
  pair, label, variable. Work is counted. The check accepts or refuses a body with no hole.

## 5. How to build, check and measure

```sh
tools/bend-synth/chk.sh src/Solver/impl.bend           # check the defs of a file, fast
bun run bendcheck src/supersolver.bend                 # Bend's whole check of a file
bun run typecheck                                      # the TypeScript files

# the session program as a module (the Lean writer takes some minutes)
bun bend/bend2/main.ts src/supersolver.bend -o W/ss.bendtt
BOOK=W/ss.bendtt OUTPUT=W/ss.book lake lean src/Book/scripts/Write.lean
bun src/Compiler/tests/host.ts src/main.wasm W/ss.book W/ss.wasm

# a whole book of a Bend file, for the commands B, E and F
bun bend/bend2/main.ts prog.bend -o W/prog.bendtt
BOOK=W/prog.bendtt OUTPUT=W/prog.book lake lean src/Solver/scripts/WriteAll.lean

bun src/Solver/scripts/drive.ts W/ss.wasm B:W/prog.book C E:W/edit.book F:W/hole.book R:name
```

Lean comes with `elan`; `lake build` must pass before the Lean scripts run. Bend's checker
benchmarks are in `bend/bench/checker/`. A book of one def (an edit or a hole) is a `.bendtt`
file with that def alone. A hole is a def with any body. The JS checker alone is timed by a call
of its `book_load` and `book_valid` in one process; `bend -o` runs that check too.

Keep scratch files out of the repository: a hook refuses an untracked file.

## 6. Bend2, as this work met it

- `match` takes only parameters and variables of a pattern, in the order of the binders. A
  computed value goes to a helper def.
- No mutual recursion: a def calls only defs above it. A group becomes one def with a type of
  jobs, and a `Nat` of fuel as its first argument.
- A recursive call takes a smaller part of the first argument that shrinks.
- A variable that is used more than once needs `+`, a pattern variable too. In a λ:
  `x => (+y = x; ...)`.
- No `let` that takes a computed value of several fields apart: write accessors.
- The names of types and of constructors are global: `True` and `Cmp.is_gt` are taken.
- An equation needs its type: `{a == b : T}`.
- A rewrite runs its proof as code: a variable that two rewrites use needs `+` in the statement.

## 7. What is next

In this order. Each step ends with a measurement in `TODO.md`.

1. The proofs. `Law.Meets` first rests on: the meaning of a solver term as a term of the book;
   each function of `Terms/` gives what the meaning gives; the evaluator's steps are
   reductions; conversion, fitting and the typing rules are sound for `src/Theory/impl.bend`.
2. The work limit of a fill as an argument of the caller, in rounds, with a memo of goals.
3. A refutation on small inputs before a search: a counterexample for a false law.
4. The hole as an open def of the instance, with the body as the witness of `found`.
5. A failed check keeps its reads too, so that a def that never passed is asked again when
   what it read changes.
6. Compiled defs in the check, for proofs by computation: the one change that the backend's
   side needs.
7. A tree of summaries over the defs: a hash for each group, so that a book that comes again
   costs the path of what changed.
8. The index of defs by shape, and anti-unification: general code inside domain code.
