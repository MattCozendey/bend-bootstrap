# SOLVER: hand-over

You are taking over the supersolver of this repository from another agent. This file is all
that you get from that agent: read it whole before you change anything. The work stopped on
2026-12-23 at the owner's word, with nothing running and everything committed on the branch
`claude/sleepy-dijkstra-ylo2hf`.

Order of truth: `README.md` (human-written, never edit), then `AGENTS.md` (human-written, never
edit; obey it), then this file, then `TODO.md` (the owner's decisions and every measured
number; this file does not repeat the numbers).

## 0. In one page

**What it is.** One part under the Solver Contract (`src/solver_contract/`, copied from the
owner's `parable`). It checks, refutes, fills and suggests. The checker, the refuter and the
synthesizer are facets of it, not parts beside it. It is written in Bend2 and compiled by the
repository's own proven backend.

**What the owner wants.** Faster than Bend's JS checker in each case ("destroy it"); scale,
incrementality and traceability; no easy form first; each certain answer proven to imply the
theory of the Lean kernel (`bend/bend2/bendtt.lean`), with Lean at run time only as an optional
verdict. Many agents, some of them weak, use one supercompiler: one reply must carry all that
they need. A suggestion never changes code: the caller sends an edit or does not.

**Where it stands.**

- Speed, one session, cold, against the JS checker's load and check: ahead about 7 times and
  about 2 times on the two books of proofs by computation; level to slightly ahead on the
  other three. After the first check an edit is hundreds of times faster.
- Proofs: the theory's metatheory, the table, substitution, the live check, the evaluator,
  conversion and fitting are proven. The typing rules are about 60 cases in. **No law is
  proven whole, so no answer is a fact yet.**
- The statements of the laws are written (sections 5). One Lean statement is in doubt.

**What to do next** is section 14, in order.

## 1. The owner's rules and decisions

From `AGENTS.md`, the ones that bite daily: answer the owner in plain short sentences, the
direct answer first; do not edit `README.md` or `AGENTS.md`; ask before you change a `.md`
file (the owner allowed `TODO.md` and this file for this work); ask before you write a test,
a check or an invariant, and propose only properties that matter; never change, update or
rebuild the `bend` submodule; no Bend linter; proofs' quality does not matter, the statements
do; check Bend files with `tools/bend-synth/chk.sh FILE` and never `chkdefs` directly; before
you show changes, do the review sweeps of `AGENTS.md` 2.1.3 (**they are not done for this
branch**). Commit and push your work; do not open a pull request unless asked.

Decisions of the owner in this work (do not ask again):

- The order: speed and scale first, then the proofs. Everything is to be done in this one
  PR: there is no "phase two" and no "next session".
- From 2026-12-23 on: do not ask the owner questions; decide, say what you decided, go on.
- `unknown` is always allowed. A fact is a `found` or a `none` and is proven; a hint comes
  with `unknown` and is not; a suggestion is a change that a caller may take.
- A certain answer implies the kernel's THEORY (`Book.WellTyped`, `Book.Live`), not the
  kernel's function `Book.check`. So the supersolver may accept what the function refuses
  when the theory types it. What goes past the kernel (eta) comes as a hint with a fix.
- The domain has two claims, Proven and True (`Unrefuted`). Each `none` comes with a
  counterexample that the page lists.
- A law may rest on README 1.6 for what compiled code gave: "for a response that is what the
  module gives".
- The second Lean law (section 5): try to prove it for each larger book; if that is false,
  state it for the kept book. Encoding of the Lean statements is free when the meaning is
  the same and Lean checks it.
- When the optional Lean verdict and the supersolver disagree, show both with the reason.
- The backend may change for three things in this PR: compiled code in the check (done), the
  memory of a session (first step done), and facts from the supersolver (first slice done).
- No network front before the parser exists.
- Proven statements (`src/statements.txt`) may gain lines and never change.

## 2. A new machine

```sh
git clone <the repository> && cd bend-bootstrap
git checkout claude/sleepy-dijkstra-ylo2hf
git submodule update --init bend        # the pinned commit; never change it
bun install                              # if node_modules is missing
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
export PATH="$HOME/.elan/bin:$PATH"      # Lean 4.34.0 by the repo's toolchain file
lake build                               # about 4 minutes; never `lake clean`
sh tools/solver-dev/setup.sh             # the work folder, the benchmark books, the module
```

`tools/solver-dev/` has what the last session kept in its scratch folder and what you cannot
make again: the generators of the proofs, the test scripts, the one-def test texts, the small
drivers. The scripts name that session's scratch folder by its full path
(`/tmp/claude-0/s/032191005486/scratchpad`, with `work` under it); `setup.sh` copies them
there and builds the rest, so they run as they are. They are scratch: not reviewed, not in
the style of `AGENTS.md`, and outside the type check. The owner did not ask for them; they
are there only so that you are not blind. Delete the folder when its content has a proper
place or is not needed.

## 3. Where it lives: the session and the server

**A session** is the backend's proven way to run a Bend program that does not end after one
answer (README 1.3 and 2.5; `src/Session/impl.bend`). The program runs until it halts with
bytes or stops with `Do{request, continuation}`; the host gives a response, and the program
goes on. Its memory lives between turns, and a host can save and restore it. The backend's
laws cover it. A session is the whole life of such a program: each turn, from each agent.

**The compile server** exists and is proven (`src/Session/Server/impl.bend`, the program
`src/server.bend`): a compiler that many clients use at once, on one book, one command for
each turn, which sends only the pieces of the module that changed.

**The supersolver is a second session program today**, `src/supersolver.bend`, beside the
server and with its own copy of the book. That was right to build and measure it. It is not
the end shape.

**The end shape is one program, the supercompiler:** the server with three stages on one kept
book.

| Stage | Takes | Gives | Today |
| --- | --- | --- | --- |
| Parser | source text | the kernel book | does not exist; Bend's JS does it outside |
| Supersolver | the book and a question | verdicts, hints, suggestions, facts | `src/supersolver.bend`, a separate program |
| Compiler | the book, with the solver's facts | a module, as the pieces that changed | `src/server.bend`, proven |

They must be one program: the Lean form of the backend's law for facts needs the proof of the
facts and the compiler in ONE book (section 9). To do: the supersolver's commands as commands
of the server, on the server's book, and forks (a caller tries an edit and the book of the
others does not change; a compiled instance is a value that does not change, so a fork is the
old value kept beside the new one). The server keeps its book in its engine's form and the
supersolver in its own terms: the join needs one edit that keeps both in step. Not designed.
The server's command type `Cmd` is pinned by the frozen statements: new commands need a
second command type.

**What is not Bend:** the host. `src/Session/host.ts` is the backend's host library.
`src/Solver/scripts/drive.ts` feeds commands to a session and prints replies;
`computehost.ts` and `computeworker.ts` compile and run a compute book (section 8). There is
no network front. "Several sessions" of `src/Solver/scripts/shards.ts` are several COPIES of
the program, each with its own book, to use all cores for one cold check; they share nothing.

## 4. How an answer comes

- **`found` for "the def is proven":** the def's own check passed, and so did the check of
  each def that a check of the proof read. `Prove.go` in `src/Solver/impl.bend` walks them,
  with a memo of what is proven and of what is not, and why. A check that passed, and whose
  reads did not change, does not run again.
- **`unknown`** comes with a hint: the def did not check; a def that it rests on did not (the
  hint names it); two defs have the name; the fuel ended; the supersolver has no way yet.
- **Reads.** Each check logs the defs whose type (2d) or body (2d+1) it read. A row has its
  reads (the command R shows them). The session keeps, for each read, the defs that made it.
- **An edit** gives the defs to ask again: the def, then each def that rests on it. The own
  check runs again only for the def and for the direct users of what changed.
- **A proof by computation** (`k : {a == b : T} = {==}` with closed sides) is not run by the
  interpreter: the def owes its comparison. The session sends what a command owes to the
  host in one request, and settles from the answers (section 8).
- **A fill** looks for a body by the type: λ, split, `{==}`, rewrite with a rule matched to
  the goal (the def itself as the hypothesis of an induction, a variable, a law of the book
  above the def), pair, label, variable. Work is counted, and the caller can give it. A body
  with no hole counts only when the check accepts it. Else the reply is a body with holes
  and each hole's goal as the statement of a lemma, or a body that the check refuses.
- **A refuter** runs before a fill: small values of a law's variables at which its sides
  differ. The reply names them.

The header of `src/supersolver.bend` lists the commands (B keep a book, C ask all, A ask a
range, E edit, R trace, F and G fill, S fill every def).

## 5. The laws: the statements

The owner reads statements, not proofs. All of these are written and checked for form; none
is proven whole.

| Law | Where | What it says, and its state |
| --- | --- | --- |
| `Law.Meets` | `src/Solver/laws.bend` | The supersolver meets the Solver Contract: each verdict of a page is true in the domain. Corrected on 2026-12-23 after its proof found it false in four points. |
| `Law.Edit` | `src/Solver/laws.bend` | An edit of what represents a book represents the edited book. |
| `Law.Settle` | `src/Solver/laws2.bend` | Settling from compiled answers keeps what the compiled instance represents, when each answer "equal" means that the kernel's evaluation takes both sides to one plain value (`Answers.Given`). The half that ties the host's bytes to that, by README 1.6, is NOT stated: it is a law of the session's trace. |
| `Law.Closed` | `src/Solver/laws2.bend` | The closed check on a solver term gives what the kernel's gives on its meaning. |
| `Law.Fill` | `src/Solver/laws2.bend` | A body that a fill gives is a witness that the contract lists. For code that is NOT built: the compiled instance keeps no open names, and `Witnesses` is `Empty`. |
| `Law.None` | `src/Solver/laws2.bend` | Each `none` comes with counterexamples that the page lists. No page gives `none` today. |
| `Law.Fact` | `src/Solver/laws2.bend` | Each fact for the backend is true. One kind of fact: a set of defs is a book in which each def is typed and live. |
| `Law.NoFact`, `Law.NoWrongResult` | `src/Compiler/Facts/spec.bend` | The compiler's second entry: with no fact it is today's compile; with facts that are true of the book, no wrong result. Not in Lean yet; the twins for sessions and incremental compiles are not stated. |
| `proven_is_well_typed_statement` | `src/Solver/scripts/Laws.lean` | A proven def is well typed and live in Lean's theory. Approved by the owner. |
| `counter_has_no_proof_statement` | same file | A counterexample means that no proof exists. Approved, **and in doubt** for books larger than the kept one: `Counter` types its arguments in the kept book only, and a typing does not always hold in a larger book. Try it for each larger book; if false, state it for the kept book. A larger book is one that the kernel's THEORY accepts; the law does not speak of Bend's JS checker, which accepts more (eta). |

`Represents(c, i)`, the centre of `Law.Meets` and `Law.Edit`, has four halves:

- `Sound`: what the compiled instance has as proven is proven in the book.
- `Tracked`: after any edit, what it has as proven, and what the edit does not give to ask
  again, is proven in the edited book.
- `Tied`: the compiled instance holds the book. A name's index is the place of its first def,
  or none; the count is the book's length; at a name's index it has that def: the name, a
  type and a body whose meaning (`src/Solver/Terms/meaning.bend`) is the def's, each naming
  only what the compiled instance holds, and a body that unfolds exactly when the def is not
  opaque; two label numbers below the count have one name exactly when they are one number.
- `Checked`: a set of defs, each with a kept log, not owing a comparison, with its reads
  inside the set, and each the one def of its name, is a book in which each def is typed and
  live. It rests on "a check reads only what it logs" (section 6).

`Covers(s, at)`: the position is below the session's `next`, and its batch has a question at
it. `Defs.put` of `laws.bend` is what an edit means for a book: the def in the place of the
def of its name, or a new last def; one more def of a name that two defs have already.

The domain is `src/Solver/spec.bend`. `Proven<ds, k>` asks for a set of defs that holds `k`
and in which each def is good: so a def is proven only with each def that it rests on.
`found` means that some world matches the question.

`Laws.lean` is a script and not in the build: the guard of `src/Bootstrap.lean` refuses a
library file that is not imported. It takes the book of the solver's version as a parameter.

**Statements that do not exist yet:**

- In Lean, the one to freeze: for the supersolver's compiled module in a session, a reply
  "found" for the def `k` of the book `ds` means that the kernel's theory has a well typed
  and live book that holds `k`. It joins the backend's law of sessions, `Law.Meets`, and the
  first Lean law.
- In Lean: the Bend copy of the theory IS the kernel's theory, in both directions, for `Par`,
  `Pars`, `Conv`, `Fits`, `Typed`, `Def.Typed`, and the live check, on the data forms of the
  reader and writer. `version_steps` in `src/Eval/EvalSteps.lean` is exactly this for
  evaluation: copy its shape. The two solver laws are then corollaries.
- The half of compiled answers that ties the host's bytes to the kernel's evaluation.

## 6. The proofs

All in Bend2, checked by `bun run bendcheck FILE`. "Generated" means that a script in
`tools/solver-dev/scratchpad/<folder>/` wrote the case-per-constructor part; hand-written
parts are sometimes only in the repository file, so read a generator before you run it over
a file.

| Part | File | State |
| --- | --- | --- |
| The theory's metatheory: laws of shift and substitution; a step is stable under shift and substitution; the diamond property; confluence; `Conv` is transitive, a congruence, stable under substitution | `src/Theory/proofs/subst.bend`, `meta_subst.bend`, `meta_par.bend`, `meta_diamond.bend`, `meta_conv.bend`, `meta_bind.bend`, `meta_fits.bend` (generated: `metaproof`, `fitsproof`) | **proven** (`diamond`, `confluent`, `conv_trans`, `par_subst`, `conv_subst`). The book and some terms must be values, not erased. |
| The laws of the table by index | `src/Solver/Terms/proofs/table.bend` | **proven** |
| The meaning of a solver term; shift, substitution, instantiation agree with the kernel's side; `Tm.is_eq` is sound | `src/Solver/Terms/meaning.bend`, `proofs/subst.bend` | **proven** |
| The fast live check gives what the meaning gives | `proofs/live.bend` (`live_back`; generated: `livegen`) | **proven**, under `Labels.Distinct` and `Tm.Agrees` |
| The evaluator: a run reaches its result by steps of the theory | `src/Solver/Terms/values.bend`, `proofs/machine.bend` (`run_pars`, `force_pars`; generated: `machineproof`) | **proven**, under `Table.Agrees` and `Names.Apart`. Nothing for a run that stops for fuel. |
| A run keeps values well scoped | `proofs/scoped.bend` (generated: `convproof2`) | **proven** |
| Conversion: yes means convertible in the theory | `proofs/conv.bend`, `sound.bend`, `bind.bend` (`same_sound_all`, `alike_sound_all`; generated: `convproof`, `convproof2`, `fitsproof`) | **proven**, for well scoped values |
| Fitting: yes means fits in the theory | `proofs/fits.bend` (`fits_sound`, `suits_sound`) | **proven** |
| A check reads only what it logs | `proofs/reads.bend`, `reads_conv.bend` (generated: `readsproof`) | **proven for the evaluator and the comparisons**: `run_same`, `force_same`, `conv_same`, `qge_same`, `fits_all_same`, `same_same`, `fits_same` (two tables that agree on the log of the run that happened give the same result and log: `Log.Agrees`), and each `…_grows` (the result's log is the start log with reads in front). `Val.peel`, `Val.alike`, `Val.suits` take no table. **Open: `check_same`, `check_grows`** for the checker; the statement is in the comment that ends `reads.bend`; about 250 cases, the design is done and its generator was not saved. By reading, each table read of `check.bend` is logged. Limit: a refusal carries no log, so this law does not cover one; the session covers refusals by the names of the type and body (`Compiled.failed`), which nobody checked. |
| The typing rules on values are sound | `src/Solver/Terms/scopes.bend`, `proofs/check.bend`, `ident.bend`, `labels.bend` (generated: `checkproof`, `checkproof2`) | statements `Check.Sound`, `Infer.Sound` written; about 60 case lemmas proven. The file's "Open" section is the list of what is left. |
| The theory's lemmas on typing: `Typed` under shift, the substitution lemma, context conversion, `Fits` under shift and substitution | none | **not started.** The Lean file has them: `fits_sub` (line 2054), `SubstOk` (2274), `typed_gen` (2289, one induction for renaming and substitution), `substok_up` (2302), `typed_sub` (2319), `typed_inst` (2323), `ctx_par` (2510), `split_inst` (2534). |
| The tables of `Compiled.of` give `Tied` | none | not started: the laws of the trie of names (`src/Compiler/Names/impl.bend`), and that `Tm.of` gives a term whose meaning is the term that it got |
| A proof of a def keeps what the compiled instance represents (`Prove.Sound` of `meets.bend`) | none | not started; it joins the rows above with the walk of `Prove.go` |
| `Law.Meets` | `src/Solver/proofs/meets.bend` | the compile, start and end laws and one tag of a question are proven, from named hypotheses (`Compiled.Tied`, `Compiled.Checked`, `Represents.Named`, `Prove.Sound`); the page law is open |
| `Law.Edit`, `Law.Settle`, `Law.Closed`, the laws of `src/Compiler/Facts/spec.bend` | none | not started |
| Everything in Lean (section 5) | none | not started |

What the proofs taught, and what the next proofs must respect:

- **A function is used once in Bend2.** A hypothesis that a proof uses many times is a
  template parameter (`~h`) or comes as `Many(n, P)` (as many copies as the fuel). A
  derivation that must be used twice needs a `Data` copy of its relation (`Step` for `Par`
  in `meta_par.bend`, `Run` for `Pars` in `meta_fits.bend`). `Typed` has no `Data` copy,
  because `Fits.typ` holds a function: a substitution lemma for typing may have to take a
  count and that many copies of the value's typing.
- **Conversion is sound only for well scoped values** (`V.Val.Scoped`).
- **Hypotheses that do not yet connect to `Tied`:** `Names.Apart` (of `run_pars`) is false of
  each real compiled instance as stated, since a label number from the count on reads as the
  newest label's name: it must speak only of numbers below the count. `Table.Agrees` must
  speak only of what a state names, or the table must hold only closed first defs.
  `live_back` connects by an induction that is not written.
- **For typing:** `Fits.typ` in Bend quantifies over lists of terms where Lean's quantifies
  over any substitution; lists are not closed under composition or shift, so `Fits` under
  shift and substitution needs a bound on the free variables and a lemma that a substitution
  reads only the variables below the bound. Weakening needs an insert at any place of the
  context. Context conversion can take a plain `Th.Conv`, kept as two `Run`s.
- **For a let:** let a scope with a let mean a context plus a substitution of the let's
  value; then `Typed.lett` needs only `Typed` under shift and as many copies of the value's
  derivation as the fuel.
- **The checker's proof still needs:** two equations of substitution for the type of a
  match's body (`Cod.At`: `inst(inst(shift(B,1,1), Tup{r, up X, Var 0}), Y) == inst(B, Tup{r,
  X, Y})`, and the same for `at_pair` under one binder; Lean's `split_inst` is the first);
  `Heads` (what `Val.head` gives is a well scoped value that the type reduces to); then
  rewrites, the pick case, a λ at quantity 2, lets, and the induction on the fuel.
- Reading each case of `Check.go` against `Typed` found no case that the theory has no rule
  for. That is a reading until the induction is done.

## 7. Defects: what the laws and proofs found

Fixed on 2026-12-23, each found by a law or a proof and not by a test: what "proven" means (a
def with all that it rests on); the table's set past the index 2^64; the evaluator's order of
the arguments that are left at a leaf (`on_keeps` in `proofs/machine.bend` is the lemma that
failed); the fast live check on a name of no def; a body or type with a loose variable
(`Tm.is_closed` in `Def.check`); a name that two defs have (never found, `Hint.two`); the
slow edit of a type's own definition.

Known and not fixed:

| Defect | Fix |
| --- | --- |
| A `let` whose variable shows in a type: the checker refuses `!x1 = x0; (M x1)` at a type that names `x1`, where the theory types it. Incomplete, not unsound. (The other way round is settled: the theory types the def that the kernel's function refuses, by `Typed.lett` with a constant motive.) | keep the value of a let's variable where a match needs it |
| The log of reads can be smaller than before the checker worked on values, since less is forced | settle it with the proof that a check reads only what it logs |
| A def whose check did not pass is a user of the defs that its type and body name, but not of a def whose body the check unfolded on the way | a failed check keeps its reads too |
| With the compiled path on, the trace R of a law shows what its sides can reach, not what a run read | decide what the trace should show |
| A def named `main` or `Compute.…`, or a body with a name of no def, does not run compiled | interpreter; fine, but not tested |

## 8. Compiled code in the check

Once for a kept book, a compute book is compiled with the backend: each def that the batch
reaches, and a `main` that is a stack machine with a comparer for each type. A request builds
the two closed terms and names the type; the answer is one byte. A term with a variable, a λ,
a dead argument, or a type with no comparer goes to the interpreter, and so does a request
with no response. A def is proven only with each def that its sides and its type can reach,
since the backend promises nothing for a def that is not good.

The session writes the compute book and each request itself, in Bend
(`src/Solver/Terms/compute.bend`; `Solver.compute`, `Solver.owing`, `Solver.settle` in
`impl.bend`). The host only compiles the bytes of a book that it gets, runs the module on the
input that it gets, and gives the output back (`src/Solver/scripts/computehost.ts`,
`computeworker.ts`), in a worker with a time limit (`COMPUTE_MS`, 10 seconds by default).
`COMPUTE=0` switches the path off. Each `Do` of the session program starts with `=` for a
reply or `!` for a request to the host: a key, the size and bytes of a book (no bytes when
the host has that key), and the input. No law covers `compute.bend` yet (`Law.Settle`).

## 9. The backend: facts and memory

**How the compiler may change under the frozen statements.** A fingerprint hashes a Lean
statement and each Lean definition that it reaches, never a proof. The Lean laws hold for each
book that the kernel accepts and that has certain defs; those defs are Lean data in
`src/Joining/Generated/`, written by `src/Joining/generate.ts` from the book of
`src/main.bend`. Its `VERSIONS` list is all that is pinned: by full text `Compiler.compile`,
`Bytes.build`, `Bytes.build.of`, `Bytes.are_few`, `Bytes.few.go`, `Own`, the server's `Cmd`,
`Reply`, `Put`, `Live`, and each def of `Session/impl`, `Session/spec`,
`Compiler/Link/numbers`, `Compiler/Build/spec`, `Incremental/Engine/spec`, `Incremental/impl`,
`Session/Server/spec`; by type only the 15 laws and `Compiler.fuel`. All other compiler code
is free. The steps of a change: (1) change or add Bend code outside the pinned list, and add
no def to a pinned file; (2) prove each law again: `FRESH=1 bun src/verdict.ts`; (3)
`src/Joining/scripts/Trusted.lean` checks that the book still has the generated defs; (4)
`bun src/selfhost.ts`: the old binary compiles the new compiler, and the result compiles it
again; (5) `Statements.lean`: a line may be added, never changed. A new Lean law needs a new
`VERSIONS` entry and its own generated file, and nothing new of Base. The compiler module
`src/main.wasm` is the compiler's own compiled binary: a change of the compiler shows in a
build only after the compiler is compiled again.

**Facts.** `src/Compiler/Facts/impl.bend`: a second entry `Compiler.compile(fs, p)`; with no
fact that holds `main` it is today's `Bytes.build`, by definition. A fact is `Fact.good{ks}`.
The added law (stated, not proven) asks that the facts are true of the book AND that `main`
on the input is typed in the book of each fact that holds `main`. First use: with a fact that
holds `main`, a test whose other branch is "no result" is dropped in the code of defs. On the
compiler's own book the module is 11.2% smaller and gives the same bytes; a compile is 2 to
4% faster, inside the noise. So the dropped tests are not where the time is. Open: `Fact`
exists twice (`src/Solver/laws2.bend` and `Facts/impl.bend`) and one file is to own it; facts
are all or nothing for what `main` reaches; the engine needs a twin of its call of
`Bd.Known.made`; the laws of the new entry for sessions and incremental compiles.

**Ownership (design only).** The owner's prize: a value with one owner is updated in place
and freed with no collector. Finding: "bound at quantity 1" does NOT give one owner
(`src/Solver/impl.bend` passes one table twice to `Table.set`). One owner follows from the
type's KIND: `Type`, not `Data`; and `Table` is `Data`. `Table.put` is 2 to 3% of a cold
check; `Table.at`, 6 to 9%, would need flat arrays. The runtime's inner proofs assume that
cells never change; the proof for ownership needs types in the simulation, and its cost is
not in sight. To decide next: ownership by kind, by a pointer bit, or by proven facts.

**Memory of a session.** Measured after "keep, ask all" on `defs_12800` and `proofs_3200`:
the instance holds 217 and 601 MiB; live data is 19.6 and 39.1 MiB. `getSnapshot` in
`src/Session/host.ts` now calls `alloc(0)` first (it collects as the start of a turn does)
and saves memory up to `Reg.top`: a saved session went from 121 to 20.6 MiB and from 332 to
40.1 MiB, and a restore from 40 to 63 ms down to 9 to 12 ms, and from 162 to 189 ms down to
15 to 20 ms. Replies after a restore equal an unsaved session's over 45 and 30 commands. No
session law models a save. Not done: the instance itself still holds the dead memory; the
collector is 14 to 15% of a check; the input's byte list takes 16 bytes for each byte; a
nursery of 2, 4 or 8 MiB gave no gain; a full collection on `alloc(0)` was prototyped (at
most 22.8 MiB held, a save 4 times slower).

## 10. Speed: where it stands and what was learned

`TODO.md` has the numbers. One session, cold, keep the book and ask all, against the JS
checker's load and check: `trees_400` about 0.23 s against 1.63 to 1.71 s; `compute_1600`
about 0.47 s against 1.06 to 1.21 s; `proofs_3200` about 1.66 s against 1.62 to 2.23 s;
`defs_12800` about 0.63 s against 0.63 to 0.94 s; `generics_3200` about 0.90 s against 0.78
to 0.90 s. **These come from modules of the development loop on a loaded machine. The final
table is to come from the reference build (the Lean writer) on a quiet machine: not done.**

What gave the speed, in order: defs as indexes and labels as numbers; the typing rules on
values (a third of the ask); compiled code for proofs by computation (5 to 10 times on those
books); a table with four parts at a node and no closures; no hash for a question's name;
less bookkeeping for each read.

What did not pay (do not try again without a new idea): a lazy index of users alone; a
closure-free walk of the trie of names; lookups with U32 arithmetic; a larger nursery;
removing the closed check (2 to 3% at most); frequent cases first in `Check.go`.

What the last profiles say (`generics_3200`, keep and ask): `Table.at` 14% (by caller:
`Compiled.own` most, then the tables of names, reads and the memo; the checker itself only a
tenth of it; about two thirds of a lookup's time is cache misses), the collector 11 to 15%,
`Check.go` 5%, the hash of names 5%, `Table.put` 5%, the read of the input 5%. Keeping a book
is a third of a cold check and spends 29% in the lookups of names: the labels are hashed
twice (`Labels.term`, then `Tm.of`).

Next for speed, in order of expected gain: build `keys`, `tt` and `all` in one pass in
`Tables.go`, and one pass over a def's terms for labels and names (this changes the shape of
a fresh compiled instance, which `meets.bend` fixes: change both together); flat arrays for
the tables, with the backend; the collector's share, with ownership or fewer cells; all
cores (`shards.ts` works where the parts of a book are independent, and not where each def
rests on the ones before it).

The largest lever that is NOT built: the check of a def of a shape that is checked already
(books with copies, swarms that send near copies). The hard point: two defs have one shape
only under ONE renaming of the defs and labels of all that they rest on. A class for each def
is not enough, and a number for a label by its first place in the def is not enough:
`(.A, ...) : T` and the same def with a label of another copy of `T` would get one key, and
only one of them is typed. The owner warned against fitting the benchmarks; this technique is
general only with a sound key.

## 11. The files

| File | What it has |
| --- | --- |
| `src/solver_contract/` | the contract, copied from `parable`; `proofs/nums.bend` is ours |
| `src/Theory/impl.bend`, `live.bend` | the kernel's relations and live check as Bend types and functions |
| `src/Theory/proofs/` | the metatheory (section 6) |
| `src/Solver/spec.bend` | the domain |
| `src/Solver/laws.bend`, `laws2.bend` | the solver as a `Contract.Solver`, and the laws as types |
| `src/Solver/impl.bend` | the four operations; the proof of a def; the edit; owing and settling; the trace; the fill |
| `src/Solver/proofs/meets.bend` | the proof of `Law.Meets`, in part |
| `src/Solver/Terms/impl.bend` | the solver's terms: a def is its index, a label is a number |
| `src/Solver/Terms/machine.bend` | the evaluator, the table by index, the log of reads |
| `src/Solver/Terms/conv.bend` | conversion and fitting on values |
| `src/Solver/Terms/check.bend` | the typing rules on values |
| `src/Solver/Terms/live.bend` | the live check |
| `src/Solver/Terms/subst.bend`, `quote.bend` | substitution; a value back to a term |
| `src/Solver/Terms/synth.bend`, `refute.bend`, `show.bend` | the search for a body; the search for a counterexample; a term as text |
| `src/Solver/Terms/compute.bend` | the compute book and its requests |
| `src/Solver/Terms/meaning.bend`, `values.bend`, `scopes.bend` | what a solver term, a value, a state of the evaluator and a scope of the checker mean |
| `src/Solver/Terms/proofs/` | section 6 |
| `src/supersolver.bend` | the session program |
| `src/Solver/scripts/` | `drive.ts`, `shards.ts`, `computehost.ts`, `computeworker.ts`, `book.ts` (a fast writer of a whole book, for development only), `WriteAll.lean` (the same by the reference writer), `Laws.lean` |
| `src/Compiler/Facts/` | the compiler's second entry and its laws |
| `tools/solver-dev/` | scratch of the last session, for you (section 2) |

Proofs rest on the existing defs of `machine.bend`, `conv.bend`, `check.bend`, `subst.bend`,
`live.bend`, `meaning.bend`, `values.bend`, `scopes.bend` and on the types `Tm`, `Label`,
`Df`: a change of what one of them does breaks proofs. Add defs beside them, or change the
def and its proofs together. `meets.bend` fixes the shape of `Solver.compile`, `Solver.start`,
`Solver.end`, `Asked.open`, `Open.proved` and of a fresh compiled instance.

## 12. How to build, check and measure

```sh
tools/bend-synth/chk.sh src/Solver/impl.bend           # check the defs of a file, fast
bun run bendcheck src/supersolver.bend                 # Bend's whole check of a file
bun run typecheck                                      # the TypeScript files

# the session program as a module, in about 10 seconds (the development loop);
# tools/solver-dev/scratchpad/work/fast.sh NAME does these three steps
bun bend/bend2/main.ts src/supersolver.bend -o W/ss.bendtt
sh -c 'ulimit -s 1953125; BUN_JSC_maxPerThreadStackUsage=2000000000 exec bun src/Solver/scripts/book.ts "$@"' -- W/ss.bendtt W/ss.book
bun src/Compiler/tests/host.ts src/main.wasm W/ss.book W/ss.wasm

# the same with the reference writer (5 minutes): for a number that is kept
BOOK=W/ss.bendtt OUTPUT=W/ss.book lake lean src/Book/scripts/Write.lean

# a whole book of a Bend file, for the commands B, E, F and G
bun bend/bend2/main.ts prog.bend -o W/prog.bendtt
bun src/Solver/scripts/book.ts W/prog.bendtt W/prog.book

bun src/Solver/scripts/drive.ts W/ss.wasm B:W/prog.book C E:W/edit.book F:W/hole.book R:name
bun --cpu-prof --cpu-prof-dir=W/prof src/Solver/scripts/drive.ts W/ss.wasm B:W/prog.book C
python3 tools/solver-dev/scratchpad/work/prof.py W/prof 30     # the time by def
```

`book.ts` is for development only; its bytes were the Lean writer's on four books. The module
has the names of its defs, so a profile shows them; `rt(10)` and `rt(11)` are the collector,
`rt(25)` reads the input. Bend's checker benchmarks are `bend/bench/checker/<name>/main.bend`.
A book of one def (an edit or a hole) is a `.bendtt` file with that def alone, in the kernel
printer's form (`name : type =` and the body on the next line); a hole is a def with any
body. Keep scratch files out of the repository: a hook refuses an untracked file. The JS
checker alone is timed by a call of its `book_load` and `book_valid` in one process
(`tools/solver-dev/scratchpad/work/jscheck.ts`); `bend -o` runs that check too.

**To test a change of the checker or of the operations** (this is what caught each wrong
verdict so far): against the module before your change, with the compiled path on and off
(`COMPUTE=0`), the same replies on: each def of the five benchmark books (`C`, all `1`); the
380 edits with right and wrong defs and the laws file (`nbe/diff.sh`, `nbe/laws.sh`); the
one-def edits with 60 false comparisons (`compute3/diff.sh`); the doubled names
(`speed2/two/run.sh`); and the edit of the def that 21,168 defs rest on (`drive.ts ...
B:defs_12800.book C E:edits/hot.bad.book E:edits/hot.same.book E:edits/hot.type.book
E:edits/hot.same.book`). All under `tools/solver-dev/scratchpad/`.

**To measure:** compare two modules in the same minute, the least of five runs
(`speed2/bench.sh`). One other job on the machine moves a number by a tenth.

## 13. Bend2, as this work met it

- `match` takes only parameters and variables of a pattern, in the order of the binders, and
  a parameter cannot be matched after a match on a later one. A computed value goes to a
  helper def.
- No mutual recursion: a def calls only defs above it. A group becomes one def with a type
  of jobs, and a `Nat` of fuel as its first argument.
- A recursive call takes a smaller part of the first argument that shrinks; the check wants
  `Con{sub, rest}` with the same `rest`.
- A variable that is used more than once needs `+`, a pattern variable too. In a λ:
  `x => (+y = x; ...)`. A function is used once (section 6). A pair's last component that is
  used more than once fails with "cannot infer": pass it as a `+` parameter of a helper.
- No `let` that takes a computed value of several fields apart: write accessors.
- The names of types and of constructors are global: `True` and `Cmp.is_gt` are taken.
- An equation needs its type: `{a == b : T}`. Literal patterns `1n`, `2n`, `3n` work.
- A rewrite runs its proof as code: a variable that two rewrites use needs `+` in the
  statement. A rewrite in source is a line `%proof : motive-or-type` before the term.
- In a proof, a catch-all case is not split by constructor: write each constructor. A `_`
  case after `3n` is checked at `3n+_`: write `4n+_`. A match on a value with an abstract
  head or spine stays stuck: split on the spine first. Template parameters (`~`) come first.
- A proof with one case for each constructor is best generated by a script from a table of
  the constructors.
- `bun run synth prove FILE DEF` (asked by `AGENTS.md` 2.1.6 as the first step of a proof)
  proves small arithmetic and case lemmas and fails on inductions over the large types; the
  last jobs often skipped it and said so.

## 14. How the work was done, and what remains

**The method that worked.** One agent held the plan and the commits; sub-agents with fresh
context did one bounded job each, in parallel, on files that no other job had open. Each
brief gave: what to read first, the exact files it may edit, the tests that decide whether
the work is accepted, "do not run git", a budget, and the form of the report. Two rules
carried the day: **state the law before the code is trusted** (each law that was written
found a defect or a false statement of ours), and **a proof job must report a false
statement with a counterexample and not weaken it silently**. For speed: a profile first,
one change at a time, the differential test after each.

**What remains**, in this order. The owner put speed and scale before the proofs, and all of
it in this PR.

1. **The final timing table** from the reference build on a quiet machine, into `TODO.md`.
2. **Speed** (section 10, "next for speed"). `generics_3200` is the book to move.
3. **The join with the compile server, and forks** (section 3). Read
   `src/Session/Server/impl.bend` and `src/Incremental/Engine` first.
4. **Facts and ownership in the backend** (section 9): decide the way to ownership; the Lean
   form of the facts law and its twins; one owner of `Fact`.
5. **A hole as an open def of the instance**, with the body as the contract's witness
   (`Law.Fill` says what the code must do); the optional Lean verdict beside ours.
6. **The proofs**, in this order: the theory's lemmas on typing (section 6 has the Lean line
   numbers and the traps); the rest of the checker's cases and the induction
   (`proofs/check.bend`, its "Open" section); that a check reads only what it logs; `Tied`
   for a fresh compiled instance; `Names.Apart` and `Table.Agrees` in the form that `Tied`
   gives; `Prove.Sound`; the page law and `Law.Meets` whole; `Law.Edit`; `Law.Settle`,
   `Law.Closed`; the laws of `src/Compiler/Facts/spec.bend`.
7. **Lean** (section 5): the Bend copy of the theory is the kernel's, in both directions; the
   two solver laws as corollaries; the statement to freeze; the facts law.
8. **The known defects** of section 7.
9. **The review sweeps of `AGENTS.md` 2.1.3**, and then the pull request, when the owner asks.

Files over 1,000 lines that were not split (`AGENTS.md` 2.1.4 says to ask first):
`src/Solver/Terms/compute.bend`, `src/Solver/Terms/proofs/subst.bend`, and several generated
proof files.

## 15. The state at the stop

Nothing is running. Four jobs were stopped on 2026-12-23 and told to leave the tree in a
state that checks:

- **Speed** (keep-book pass): stopped with no change in the tree; its findings are in
  section 10.
- **The backend's memory and ownership**: `src/Session/host.ts` changed (section 9); every
  compiler and runtime experiment stayed in scratch and is not in the repository.
- **The theory's lemmas on typing**: stopped before a file was written; its reading of the
  Lean file is in section 6.
- **A check reads only what it logs**: stopped with the evaluator and the comparisons proven
  and the checker's part open (section 6). No read that is not logged was found.
