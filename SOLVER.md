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
| A proven def is well typed and live in Lean's theory | `proven_is_well_typed_statement` in `src/Solver/scripts/Laws.lean` | not written |
| A counterexample means that no proof exists, in Lean's theory | `counter_has_no_proof_statement` in `src/Solver/scripts/Laws.lean` | not written |

Lemmas that are proven: the laws of the table (`get_none`, `get_set_same`, `get_set_other` in
`src/Solver/Terms/proofs/table.bend`); the meaning of a solver term
(`src/Solver/Terms/meaning.bend`) and that shift, substitution, instantiation, `up` and
`at_pair` commute with it, and that `Tm.is_eq` is sound (`src/Solver/Terms/proofs/subst.bend`).

The plan of the proof of `Law.Meets`, by its parts:

| Part | File | State on 2026-12-23 |
| --- | --- | --- |
| `Law.Meets` from one hypothesis on `Compiled.prove` (the four operations, pages, sessions) | `src/Solver/proofs/meets.bend` | the compile, start and end laws and one tag of a question are proven; the page law is open, and `Law.Meets` is false as stated: see below |
| The fast live check gives what the meaning gives | `src/Solver/Terms/proofs/live.bend` | proven (`live_back`), for names and a book that agree; see below |
| The evaluator's steps are reductions of the theory | `src/Solver/Terms/values.bend`, `src/Solver/Terms/proofs/machine.bend` | 12 step lemmas proven; `run_pars` is open, its statement is a comment at the end of the proofs file; see below |
| Conversion and fitting are sound | after the evaluator's | not started |
| The typing rules are sound | after their rewrite on values | not started |
| The hypothesis on `Compiled.prove`, from the three parts above and the walk of `Prove.go` | | not started |
| `Law.Edit` | | not started |
| The two Lean laws | | not started |

**`Law.Meets` is false as it stands in `laws.bend`.** The proof work found four points, each
with a counterexample. They come before any more proof of the page law.

1. `Represents` does not tie the compiled instance to the instance. `Compiled.of` of an empty
   book has nothing as proven, so it represents every instance; then a question on a def that
   it has no index for gives `found`, and the instance may have that def, and bad. Fix: a
   third half of `Represents`: a name has an index exactly when the book has a def of that
   name, and at that index the compiled instance has the def's name, and a type and a body
   whose meaning (`meaning.bend`) is the def's, and its body unfolds exactly when the def is
   not opaque. The compile law then has real work: the laws of the trie of names, and that
   `Tm.of` gives a term whose meaning is the term that it got.
2. `Covers` is `Empty`, and the contract's page law asks that a page that says done has each
   position covered. Fix: a session covers a position that is below its `next` and at which
   its batch has a question.
3. Two defs of one name. A name's index is its first def, and only that def is checked; but
   `Defs.keep` of `spec.bend` keeps both, so `Proven` asks both to be good. Fix in the code,
   with no change to the domain: a name that two defs have is never found (a hint says why).
   It must hold after an edit too, so it cannot live in the memo of what is proven.
4. An instance with open defs: `found` needs a world in which the filled book is the book.
   The world of the own bodies is one only when no open name has two defs. Same fix as 3.

The hypotheses of `meets.bend` are `Prove.Sound` (a proof of a def keeps what the compiled
instance represents, and when it reports no bad def and did not stop, the def is `Proven`)
and `Represents.Named` (no index means no def), which goes into the third half of point 1.
A function is used once in Bend2, so each hypothesis gives back what it takes and gives a
proof as many times as asked (`Many`); `Sound` and `Tracked` have the same limit and may
need the same shape.

The proof of the evaluator found a defect in `Machine.run`: `Mode.on` gave the arguments
that are left at a leaf of a case tree in the opposite order when two or more were left. It
is fixed, and `on_keeps` in `proofs/machine.bend` is the lemma that failed before the fix.
What the proof needs that is not there yet: `Compiled.of` does not check that a body is
closed, and the machine unfolds a body that is not closed where the theory does not (the
check of a def must ask it, as the kernel's `Def.Typed` does); different labels must have
different names (`Names.Apart`); two lemmas on the kernel's substitution (`e0`, `e1` in the
file); the cases of the walk of a case tree, of the meet, and of the dead let.

`live_back` has three hypotheses. `Labels.Distinct`: two labels have one name only when they
have one number. `Tm.Agrees`: the name of each def index that the body names is the name of
the def at that index of the book, and a name of no def is no def of the book up to the def
itself. `Tm.Applied`: each name of no def is the function of a call. The third one is there
because the two checks differ without it: for a body that is a name of no def alone, the
fast check says live and the meaning says not (`out_differs` proves it). The fix is a case
for `Tm.Out` in `Term.live` of `src/Solver/Terms/live.bend` that gives `Bool.not(top)`; then
`Tm.Applied` and `out_differs` go away. It is not made yet. That the tables of `Compiled.of`
give the first two hypotheses is not proven: it needs the laws of the trie of names.

An open point on the fourth law, for the owner: it may be false as stated. `Counter` types
its arguments in the kept book only, and a typing that holds in a book does not always hold
in a larger one (the kernel's `Fits.typ` has a conversion on the left of an implication). No
counterexample is built. The same law for the kept book itself, and not for each larger
book, does not have this risk.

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

`Laws.lean` is a script and not in the build: the guard of `src/Bootstrap.lean` refuses a
library file that is not imported. It takes the book of the solver's version as a parameter;
its header says how to make that book. `lake env lean src/Solver/scripts/Laws.lean` checks it.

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
| `src/Solver/scripts/` | `WriteAll.lean` writes a whole book; `book.ts` does the same in seconds, for the development loop only; `drive.ts` drives a session and times it; `Laws.lean` has the Lean laws |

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

The Lean writer takes 5 minutes on the session program. For the development loop, write the
book with `book.ts`: then a build takes 9 seconds. Its bytes were the Lean writer's on four
books. A number that goes into `TODO.md` comes from a module of the Lean writer, on a machine
that does nothing else.

```sh
sh -c 'ulimit -s 1953125; BUN_JSC_maxPerThreadStackUsage=2000000000 exec bun src/Solver/scripts/book.ts "$@"' -- W/ss.bendtt W/ss.book

# where the time goes: the module has the names of its defs
bun --cpu-prof --cpu-prof-dir=W/prof src/Solver/scripts/drive.ts W/ss.wasm B:W/prog.book C
```

In a profile, `rt(10)` and `rt(11)` are the collector (`Rt.move`, `Rt.scan` of
`src/Compiler/Runtime/impl.bend`), and `rt(25)` reads the input.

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

## 7. Where the time of a cold check goes

The owner's order of 2026-12-23: speed and scale before the proofs. `TODO.md` has each number.

The typing rules work on values since 2026-12-23 (types as terms cost about a third of the
ask of all defs). After it, one profile of "keep the book, ask all" on `proofs_3200`: the
collector 9.5%, the table by index 9.4%, `Check.go` 8.6%, the hash of names 7.4%, the
runtime's calls `rt(75)` 6.6%, `Val.peel` 4.5%. So no single fix is left on one core. Keeping
the book is about a third of a cold check now, and its time goes to the lookups of names
(29%), the collector (17%) and the read of the input (12%).

Compiled defs for computation are in the session in a first phase (`Solver.owing`,
`Solver.owed`, `Solver.settle` in `impl.bend`; the host's part in `scripts/computehost.ts`
and `computebook.ts`; each `Do` of the session program starts with `=` for a reply or `!`
for a request of comparisons). In this phase the compute book is made by TypeScript, so a
`found` that used a comparison is outside what the laws can cover. The second phase: the
session writes the compute book. `COMPUTE=0` switches the path off.

What can still change a cold check by more than parts: all cores (`scripts/shards.ts`: several sessions, each asks a part); and the check of a
def of a shape that is checked already. For the last one, the names of labels are the hard
point: two defs have one shape only under ONE renaming of the defs and labels of all that
they rest on, so neither a class for each def nor a number for a label by its first place in
the def is enough. A def `(.A, ...) : T` and the same def with a label of another copy of `T`
would get one key, and only one of them is typed.

Open from the rewrite on values: a let whose value shows in the type (the new checker
accepts a def that the kernel's function refuses; show that the theory types it, or keep a
let's variable rigid as the kernel does); the read logs can be smaller than before, since
less is forced; the new defs of `conv.bend` (`Val.peel`, `Val.alike`, `Val.suits`) and
`Val.head` need their own soundness lemmas.

## 8. What is next

In this order. Each step ends with a measurement in `TODO.md`.

1. The proofs. `Law.Meets` first rests on: the meaning of a solver term as a term of the book
   (`src/Solver/Terms/meaning.bend`, with the lemmas on substitution, in work); each function
   of `Terms/` gives what the meaning gives; the evaluator's steps are reductions; conversion,
   fitting and the typing rules are sound for `src/Theory/impl.bend`.
2. The work limit of a fill as an argument of the caller, in rounds, with a memo of goals.
3. A refutation on small inputs before a search: a counterexample for a false law.
4. The hole as an open def of the instance, with the body as the witness of `found`.
5. A failed check keeps its reads too. Today a def whose check did not pass is a user of the
   defs that its type and body name, but not of a def whose body the check unfolded on the way.
6. Compiled defs in the check, for proofs by computation: the one change that the backend's
   side needs.
7. The name of a question without a hash: the def at the position of the question has the
   name in most batches. It needs the table of names to hold a name only for the def that
   has it first.
8. A tree of summaries over the defs: a hash for each group, so that a book that comes again
   costs the path of what changed.
9. The index of defs by shape, and anti-unification: general code inside domain code.
