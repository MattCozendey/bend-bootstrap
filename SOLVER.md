# SOLVER

The state of the supersolver, for the owner and for an agent that continues the work.
`README.md` reigns, then `AGENTS.md`. `TODO.md` has the owner's decisions and each measured
number; this file does not repeat the numbers. Written on 2026-12-23; section 12 says what was
in work at that time.

## 1. What it is

One part under the Solver Contract (`src/solver_contract/`). It checks, refutes, fills and
suggests. The checker, the refuter and the synthesizer are facets of it, not parts beside it.

The owner's aims: fast refutation first; speed, scale, incrementality and traceability, with no
easy form first; more speed than Bend's JS checker in each case; each certain answer proven to
imply the theory of the Lean kernel (`bend/bend2/bendtt.lean`), with Lean at run time only as
an optional verdict. Many agents use one supercompiler, and some of them are weak: one reply
must carry all that they need. A suggestion never changes code: the caller sends an edit or
does not.

Three words for what an output is worth:

| Word | Meaning |
| --- | --- |
| Fact | a `found` or a `none`. It is to be proven by the laws of section 4. **No law is proven whole yet, so no answer is a fact today.** |
| Hint | what comes with `unknown`: why not, which def failed, a counterexample, a partial body. Not proven, by design. |
| Suggestion | a change to source that a caller may take. |

## 2. Where it lives: the session and the server

**A session** is the backend's proven way to run a Bend program that does not end after one
answer (README 1.3 and 2.5; `src/Session/impl.bend`). The program runs until it halts with
bytes or stops with `Do{request, continuation}`; the host gives a response, and the program
goes on. Its memory lives between turns, and a host can save and restore it. The backend's
laws cover it: a compiled session gives the trace of requests that the Bend program gives, for
each list of responses. A session is the whole life of such a program: each turn, from each
agent.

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
| Compiler | the book, later with the solver's facts | a module, as the pieces that changed | `src/server.bend`, proven |

They must be one program because a fact of the solver cannot reach the compiler under a law
from another program. To do in this work: the supersolver's commands as commands of the
server, on the server's book, and forks (a caller tries an edit and the book of the others
does not change; a compiled instance is a value that does not change, so a fork is the old
value kept beside the new one). The server keeps its book in its engine's form and the
supersolver in its own terms: the join needs one edit that keeps both in step. Not designed
yet.

**What is not Bend:** the host. `src/Session/host.ts` is the backend's host library (runs
turns, saves, restores). `src/Solver/scripts/drive.ts` feeds commands to a session and prints
replies. There is no network front (no socket), and none is planned before the parser: an
agent speaks source, and until the parser exists the only way from source to a book is Bend's
JS, which checks on its way.

"Several sessions" of `src/Solver/scripts/shards.ts` are several copies of the program, each
with its own book, to use all cores for one cold check. They share nothing. They are a
measurement of scale, not the shared supercompiler.

## 3. How an answer comes

- **`found` for "the def is proven":** the def's own check passed, and so did the check of
  each def that a check of the proof read. `Prove.go` in `src/Solver/impl.bend` walks them,
  with a memo of what is proven and of what is not, and why. A check that passed, and whose
  reads did not change, does not run again.
- **`unknown`** comes with a hint: the def did not check; a def that it rests on did not (the
  hint names it); the fuel ended; the supersolver has no way yet.
- **Reads.** Each check logs the defs whose type or body it read. A row has its reads (the
  command R shows them). The session keeps, for each read, the defs that made it.
- **An edit** gives the defs to ask again: the def, then each def that rests on it. The own
  check runs again only for the def and for the direct users of what changed.
- **A proof by computation** (`k : {a == b : T} = {==}` with closed sides) is not run by the
  interpreter: the def owes its comparison. The session sends what a command owes to the host
  in one request, and settles from the answers (`Solver.owing`, `Solver.owed`,
  `Solver.settle`). No answer goes to the interpreter. See section 7 for what this rests on.
- **A fill** looks for a body by the type: λ, split, `{==}`, rewrite with a rule matched to
  the goal (the def itself as the hypothesis of an induction, a variable, a law of the book
  above the def), pair, label, variable. Work is counted, and the caller can give it. A body
  with no hole counts only when the check accepts it. Else the reply is a body with holes and
  each hole's goal as the statement of a lemma, or a body that the check refuses.
- **A refuter** runs before a fill: small values of a law's variables at which its sides
  differ. The reply names them.

## 4. The laws: what is stated, and what the statements still need

The owner reads statements, not proofs. **The statements are not all final.** This table is
the truth of that.

| Law | Where | State of the STATEMENT |
| --- | --- | --- |
| The supersolver meets the contract | `Law.Meets`, `src/Solver/laws.bend` | Corrected on 2026-12-23: `Represents` has four halves and `Covers` is real (below). It is true only when a name that two defs have is never found, which the code is to give. |
| An edit of what represents an instance represents the edited instance | `Law.Edit`, `src/Solver/laws.bend` | Written; it changed with `Represents`. |
| Settling from compiled answers keeps what the compiled instance represents | `Law.Settle`, `src/Solver/laws2.bend` | Written. Its hypothesis `Answers.Given` says that for an answer 1 the def's type is an equation and the kernel's evaluation takes both sides to one plain value. The half that ties the host's bytes to that (README 1.6) is not stated: it is a law of the session's trace. |
| The closed check on a solver term gives what the kernel's gives on its meaning | `Law.Closed`, `src/Solver/laws2.bend` | Written. |
| A body that a fill gives is a witness of `found` | `Law.Fill`, `src/Solver/laws2.bend` | Written, for an operation that is not built: the compiled instance keeps no open names, and `Witnesses` is `Empty`. |
| Each `none` comes with counterexamples that the page lists | `Law.None`, `src/Solver/laws2.bend` | Written. No page gives `none` today. |
| Each fact that the supersolver gives the backend is true | `Law.Fact`, `src/Solver/laws2.bend` | Written, with one kind of fact: a set of defs is a book in which each def is typed and live. The three things that the backend wants from it (once, erased, one of the constructors) are not stated. In this PR, by the owner's word of 2026-12-23, with the backend's use of a fact (`TODO.md`, "Facts on types for the backend"). |
| A proven def is well typed and live in Lean's theory | `proven_is_well_typed_statement`, `src/Solver/scripts/Laws.lean` | Written, approved by the owner. |
| A counterexample means that no proof exists, in Lean's theory | `counter_has_no_proof_statement`, same file | Written, approved, **and in doubt:** `Counter` types its arguments in the kept book only, and a typing in a book does not always hold in a larger one. To do: try to prove it for each larger book; if it is false, state it for the kept book itself. A larger book is one that the kernel's THEORY has as well typed and live; the law does not speak of Bend's JS checker, which accepts more (eta). |

`Represents(c, i)` has four halves:

- `Sound`: what the compiled instance has as proven is proven in the book.
- `Tracked`: after any edit, what it has as proven, and what the edit does not give to ask
  again, is proven in the edited book.
- `Tied`: the compiled instance holds the book. A name's index is the place of its first def,
  or none; the count is the book's length; at a name's index it has that def: the name, a type
  and a body whose meaning is the def's, each of them naming only what the compiled instance
  holds, and a body that unfolds exactly when the def is not opaque; and two label numbers
  below the count have one name exactly when they are one number.
- `Checked`: a set of defs, each with a kept log, not owing a comparison, with its reads
  inside the set, and each the one def of its name, is a book in which each def is typed and
  live. Without this half a compiled instance with a log for a bad def met the others, and
  `Prove.go` trusts a log. It rests on this: a check reads only what it logs, so it runs the
  same in the set as in the whole book. That is to prove about the code (the evaluator's
  theorem does not speak of the log yet).

`Covers(s, at)`: the position is below the session's `next`, and its batch has a question at
it.

Where the proven theorems do not connect to `Tied` yet, found when the statements were
written:

- `Names.Apart`, a hypothesis of `run_pars`, is false of every compiled instance as it is
  stated: a label number from the count on reads as the newest label's name. It must ask only
  of numbers below the count.
- `Table.Agrees` does not follow from `Tied`: a second def of a name has a body in the table,
  and a body may be not closed. It must ask only of what a state names, or the table must
  hold only closed first defs.
- `live_back` connects by an induction that is not written.

The domain is `src/Solver/spec.bend`. `Proven<ds, k>` asks for a set of defs that holds `k` and
in which each def is good. `found` means that some world matches the question.

`Laws.lean` is a script and not in the build: the guard of `src/Bootstrap.lean` refuses a
library file that is not imported. It takes the book of the solver's version as a parameter.
`lake env lean src/Solver/scripts/Laws.lean` checks it.

Do not change a statement that is proven already (`src/statements.txt`); add only.

## 5. The proofs: what is proven, what is open

All in Bend2, checked by `bun run bendcheck`.

| Part | File | State |
| --- | --- | --- |
| The laws of the table by index | `src/Solver/Terms/proofs/table.bend` | **proven** |
| The meaning of a solver term; shift, substitution and instantiation agree with the kernel's side; `Tm.is_eq` is sound | `src/Solver/Terms/meaning.bend`, `proofs/subst.bend` | **proven** |
| Two laws of the kernel's substitution | `src/Theory/proofs/subst.bend` | **proven** |
| The fast live check gives what the meaning gives | `src/Solver/Terms/proofs/live.bend` (`live_back`) | **proven**, for names and a book that agree |
| The evaluator: a run reaches its result by steps of the theory | `src/Solver/Terms/values.bend`, `proofs/machine.bend` (`run_pars`, `force_pars`) | **proven**, for a table that agrees with the book and names that are apart |
| Conversion: yes means convertible in the theory | `src/Solver/Terms/proofs/conv.bend`, `sound.bend`, `bind.bend` (`same_sound_all`, `alike_sound_all`) | **proven**, for well scoped values, a table that agrees with the book and names that are apart; no other hypothesis |
| A run of the evaluator keeps values well scoped | `src/Solver/Terms/proofs/scoped.bend` (`run_scoped`, `force_scoped`) | **proven** |
| The theory's steps are stable under shift and substitution; the diamond property; confluence; `Conv` is transitive, a congruence, and stable under substitution | `src/Theory/proofs/meta_subst.bend`, `meta_par.bend`, `meta_diamond.bend`, `meta_conv.bend` | **proven** (`diamond`, `confluent`, `conv_trans`, `par_subst`, `conv_subst`); the book and some terms must be values, not erased |
| Fitting: yes means fits in the theory | `src/Solver/Terms/proofs/fits.bend`, `src/Theory/proofs/meta_fits.bend` (`fits_sound`, `suits_sound`) | **proven**, under the same hypotheses as conversion |
| The typing rules on values are sound | `src/Solver/Terms/scopes.bend` (what a scope means), `proofs/check.bend` | the statements `Check.Sound` and `Infer.Sound` are written; 46 case lemmas are proven (infer of 7 forms, check by infer and fits for 28 forms, `{==}`, and λ, pair match, label match, empty match, pair type and pair at the weak head). Open: the induction on the fuel and 14 groups of cases, listed in the file's "Open" section. Reading each case against `Typed` found none that the theory has no rule for. |
| The tables of `Compiled.of` agree with the book (the hypotheses of the rows above): the laws of the trie of names, and that `Tm.of` gives a term whose meaning is the term that it got | | not started |
| A proof of a def keeps what the compiled instance represents (`Prove.Sound` of `meets.bend`) | | not started; it joins the four rows above with the walk of `Prove.go` |
| `Law.Meets` | `src/Solver/proofs/meets.bend` | the compile, start and end laws and one tag of a question are proven; the page law is open; the statement is to correct first (section 4) |
| `Law.Edit` | | not started |
| In Lean: the Bend copy of the theory is the kernel's theory, in both directions (`Par`, `Pars`, `Conv`, `Fits`, `Typed`, `Def.Typed`, the live check), as `version_steps` of `src/Eval/EvalSteps.lean` is for evaluation | | not started |
| The two Lean laws of the solver, as corollaries of the row above | `src/Solver/scripts/Laws.lean` has the statements | not started |
| In Lean, the statement to freeze: a reply "found" of the supersolver's compiled module means that the kernel's theory has a well typed and live book with the def | | not written |

What the proofs taught about statements in Bend2:

- A function is used once. A hypothesis that a proof uses many times is a template parameter
  (`~h`) or comes as `Many(n, P)`: as many copies as the fuel.
- Conversion is sound only for values that are well scoped: each variable below the level,
  each closure with a value for each variable. The evaluator must be shown to keep that.
- The evaluator's theorem says nothing for a run that stops for fuel, and nothing on the log.

## 6. Defects that are known and not fixed

| Defect | Found by | Fix |
| --- | --- | --- |
| A `let` whose variable shows in a type: the checker refuses `!x1 = x0; (M x1)` at a type that names `x1`, where the theory types it. Incomplete, not unsound. (The other way round is settled: the theory types the def that the kernel's function refuses, by `Typed.lett` with a constant motive, so the checker is right to accept it.) | the rewrite's differential test | keep the value of a let's variable where a match needs it |
| The log of reads can be smaller than before the rewrite on values, since less is forced | the rewrite | show which reads a verdict needs; `Tracked` rests on it |
| A def whose check did not pass is a user of the defs that its type and body name, but not of a def whose body the check unfolded on the way | reasoning | a failed check keeps its reads too |

Fixed on 2026-12-23, each found by a law or a proof: what "proven" means (a def with all that
it rests on); the table's set past the index 2^64; the evaluator's order of the arguments that
are left at a leaf; the fast live check on a name of no def; a body or a type with a loose
variable is refused (`Tm.is_closed` in `Def.check`); a name that two defs have is never
found: it has no index, a reference to it is a name of no def, a question on it gives
unknown with the hint `Hint.two`, and an edit of it adds one more def (`Defs.put` of
`laws.bend` says the same).

## 7. Compiled code in the check

Once for a kept book, a compute book is compiled with the backend: each def that the batch
reaches, and a `main` that is a stack machine with a comparer for each type. A request builds
the two closed terms and names the type; the answer is one byte. A term with a variable, a λ,
a dead argument, or a type with no comparer goes to the interpreter, and so does a request
with no response. A def is proven only with each def that its sides and its type can reach,
since the backend promises nothing for a def that is not good.

The session writes the compute book and each request itself, in Bend
(`src/Solver/Terms/compute.bend`: the book's tokens, a solver term back with names, the
generated `main` with its tries and comparers, the postfix input; `Solver.compute` in
`impl.bend`). The host only compiles the bytes of a book that it gets, runs the module on the
input that it gets, and gives the output back; it knows no term and no type
(`src/Solver/scripts/computehost.ts`, `computeworker.ts`). A run has a time limit
(`COMPUTE_MS`, 10 seconds by default): the code runs in a worker, and a run that does not end
gives no answer. `COMPUTE=0` switches the path off. Each `Do` of the session program starts
with `=` for a reply or `!` for a request to the host: a key, the size and bytes of a book (no
bytes when the host has that key), and the input. The session keeps what the last compute
book holds, and writes a new one only when a held def changed or a comparison has no code.

No law covers `compute.bend` yet: the statement "an answer of compiled code is what the
interpreter would give" is not written (section 4).

## 7b. Facts for the backend

By the owner's word of 2026-12-23 the backend learns facts from the supersolver in this work.

**How the compiler may change under the frozen statements.** A fingerprint hashes a Lean
statement and each Lean definition that it reaches, never a proof. The Lean laws hold for each
book that the kernel accepts and that has certain defs; those defs are Lean data in
`src/Joining/Generated/`, written by `src/Joining/generate.ts` from the book of
`src/main.bend`. Its `VERSIONS` list is all that is pinned: by full text `Compiler.compile`,
`Bytes.build`, `Bytes.build.of`, `Bytes.are_few`, `Bytes.few.go`, `Own`, the server's `Cmd`,
`Reply`, `Put`, `Live`, and each def of `Session/impl`, `Session/spec`,
`Compiler/Link/numbers`, `Compiler/Build/spec`, `Incremental/Engine/spec`, `Incremental/impl`,
`Session/Server/spec`; by type only the 15 laws and `Compiler.fuel`. All other compiler code
is free. The steps of a change: (1) change or add Bend code outside the pinned list, and add no
def to a pinned file; (2) prove each law again: `FRESH=1 bun src/verdict.ts`; (3)
`src/Joining/scripts/Trusted.lean` checks that the book still has the generated defs; (4)
`bun src/selfhost.ts`: the old binary compiles the new compiler, and the result compiles it
again; (5) `Statements.lean`: a line may be added, never changed. A new Lean law needs a new
`VERSIONS` entry and its own generated file, and nothing new of Base.

**What exists** (`src/Compiler/Facts/impl.bend`, `spec.bend`): a second entry
`Compiler.compile(fs, p)` that takes facts; with no fact that holds `main` it is today's
`Bytes.build`, by definition (`Law.NoFact`). A fact is `Fact.good{ks}`: the names of a book of
its own in which each def is typed and live. The added law, stated and not proven
(`Law.NoWrongResult`): when the facts are true of the book, and `main` on the input is typed
in the book of each fact that holds `main`, a result of the module is one that the program
gives. Its Lean form is `no_wrong_result` with one more hypothesis: a closed Bend term of the
type `Facts.True` in the same book. So the solver and the compiler must be in one book.

**The first use:** with a fact that holds `main`, a test whose other branch is "no result" is
dropped in the code of defs. Measured on the compiler's own book: the module is 11.2% smaller
and gives the same bytes; a compile is 2 to 4% faster, inside the noise. So the dropped tests
are not where the time is. The large prize is one owner for a value of quantity 1 (update in
place, free with no collector), which changes the runtime; it is not built.

**Open:** `Fact` exists twice (`src/Solver/laws2.bend` and `Facts/impl.bend`), and one file is
to own it; facts are all or nothing for what `main` reaches; the engine needs a twin of its
call of `Bd.Known.made`, and the server a second type of command, since its `Cmd` is pinned;
the laws of the new entry for sessions and for incremental compiles are not stated.

## 8. Speed and scale: where it stands

`TODO.md` has the numbers. In short, one session, cold, against the JS checker's load and
check: ahead on the two books of proofs by computation (with compiled code), level on
`proofs_3200` and `defs_12800`, behind by about a fifth on `generics_3200`. After the first
check: an edit is hundreds of times faster where few defs rest on it, and about three times
where nearly all do. A saved session opens in a tenth to a third of a second.

After the rewrite of the typing rules on values, no single function has a tenth of a cold
check: the collector, the table by index, `Check.go`, the hash of names. Keeping a book is a
third of a cold check; its time goes to the lookups of names (29%), the collector (17%), the
read of the input (12%).

Weak on scale: memory (120 MiB of session for a 3.7 MB book), and one core for one session.

A check of a def of a shape that is checked already would be the largest lever for books with
copies. The hard point: two defs have one shape only under ONE renaming of the defs and labels
of all that they rest on. A class for each def is not enough, and a number for a label by its
first place in the def is not enough: `(.A, ...) : T` and the same def with a label of another
copy of `T` would get one key, and only one of them is typed.

The numbers in `TODO.md` come from modules of the development loop on a machine with other
work. The final table is to come from the reference build (the Lean writer) on a quiet
machine.

## 9. The files

| File | What it has |
| --- | --- |
| `src/solver_contract/` | the contract, copied from `parable`; `proofs/nums.bend` is ours |
| `src/Theory/impl.bend`, `live.bend` | the kernel's relations and live check as Bend types and functions |
| `src/Theory/proofs/` | lemmas on the theory: `par.bend`, `pars.bend`, `subst.bend`, `meta_*.bend` |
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
| `src/Solver/Terms/meaning.bend`, `values.bend` | what a solver term, a value and a state of the evaluator mean |
| `src/Solver/Terms/proofs/` | `table.bend`, `subst.bend`, `live.bend`, `machine.bend`, `conv.bend` |
| `src/supersolver.bend` | the session program; its header lists the commands |
| `src/Solver/Terms/compute.bend` | the compute book and its requests, for compiled code in the check |
| `src/Solver/scripts/` | `drive.ts` drives a session; `shards.ts` several at once; `computehost.ts` and `computeworker.ts` compile and run a compute book; `book.ts` and `WriteAll.lean` write a whole book; `Laws.lean` the Lean laws |

## 10. How to build, check and measure

```sh
tools/bend-synth/chk.sh src/Solver/impl.bend           # check the defs of a file, fast
bun run bendcheck src/supersolver.bend                 # Bend's whole check of a file
bun run typecheck                                      # the TypeScript files

# the session program as a module, in about 10 seconds (the development loop)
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
```

`book.ts` is for the development loop only; its bytes were the Lean writer's on four books.
The module has the names of its defs, so a profile shows them; `rt(10)` and `rt(11)` are the
collector, `rt(25)` reads the input. Lean comes with `elan`; `lake build` must pass before a
Lean script runs. Bend's checker benchmarks are in `bend/bench/checker/`. A book of one def (an
edit or a hole) is a `.bendtt` file with that def alone; a hole is a def with any body. Keep
scratch files out of the repository: a hook refuses an untracked file.

To test a change of the checker: the same replies as the module before it on each def of the
five benchmark books, on edits with right and wrong defs, and on the fills of a file of laws.

## 11. Bend2, as this work met it

- `match` takes only parameters and variables of a pattern, in the order of the binders. A
  computed value goes to a helper def.
- No mutual recursion: a def calls only defs above it. A group becomes one def with a type of
  jobs, and a `Nat` of fuel as its first argument.
- A recursive call takes a smaller part of the first argument that shrinks.
- A variable that is used more than once needs `+`, a pattern variable too. In a λ:
  `x => (+y = x; ...)`. A function is used once: see section 5.
- No `let` that takes a computed value of several fields apart: write accessors.
- The names of types and of constructors are global: `True` and `Cmp.is_gt` are taken.
- An equation needs its type: `{a == b : T}`.
- A rewrite runs its proof as code: a variable that two rewrites use needs `+` in the
  statement.
- In a proof, a catch-all case is not split by constructor: write each constructor. A `_`
  case after `3n` is checked at `3n+_`: write `4n+_`.
- A proof with one case for each constructor is best generated by a script from a table of
  the constructors; keep hand-written parts out of what the script writes over.

## 12. What remains, and what was in work on 2026-12-23

In work (jobs that were running; their files may be changed in the tree):


What remains, by kind:

1. **Speed and scale:** `generics_3200`; the memory of a session; the final table from the
   reference build on a quiet machine.
2. **The defects of section 6.**
3. **The statements of section 4:** the half of compiled answers that ties the host's bytes
   to the kernel's evaluation; the three consequences of a fact for the backend; the wording
   of the second Lean law, with the owner; `Names.Apart` and `Table.Agrees` in the form that
   `Tied` gives.
4. **The proofs of section 5**, in the order of the table.
5. **The join with the compile server, and forks** (section 2).
6. **Facts for the backend, in this PR:** the second entry of the compiler that takes facts, its
   added law, the first use of a fact; and the backend's change for the memory of a session.
   First learn the repo's own way to change the compiler with no change to a proven statement:
   `src/statements.txt` has a fingerprint of all that each statement reaches.
7. **The optional Lean verdict beside ours:** the kernel's function can refuse a def that the
   theory types (a `let`). Show both verdicts with the reason.
8. **The review sweeps of `AGENTS.md` 2.1.3**, which are not done.
