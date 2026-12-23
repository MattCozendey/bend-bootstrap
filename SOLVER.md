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
| The supersolver meets the contract | `Law.Meets`, `src/Solver/laws.bend` | **False as written, in four points (below). To correct.** |
| An edit of what represents an instance represents the edited instance | `Law.Edit`, `src/Solver/laws.bend` | Written. It uses `Represents`, so it changes with point 1 below. |
| A proven def is well typed and live in Lean's theory | `proven_is_well_typed_statement`, `src/Solver/scripts/Laws.lean` | Written, approved by the owner. |
| A counterexample means that no proof exists, in Lean's theory | `counter_has_no_proof_statement`, same file | Written, approved, **and in doubt:** `Counter` types its arguments in the kept book only, and a typing in a book does not always hold in a larger one. The same law for the kept book itself has no such risk. The owner decides the wording. |
| An answer of compiled code is what the interpreter would give | none | **Not written.** It rests on README 1.6 ("for a response that is what the module gives"), by the owner's decision. |
| A body that a fill gives is a witness of `found` | none | **Not written.** A fill is a hint today; it becomes a fact when the hole is an open def of the instance and the page lists the body as the contract's witness. |
| Each fact that the supersolver gives the backend is true | none | **Not written.** For the next PR's first task (`TODO.md`, "Facts on types for the backend"). |
| Each `none` comes with a counterexample that the page lists | none | **Not written.** Decided by the owner. |

The four points where `Law.Meets` is false, each found by the proof with a counterexample:

1. **`Represents` does not tie the compiled instance to the instance.** `Compiled.of` of an
   empty book has nothing as proven, so it represents every instance. Fix: a third half of
   `Represents`: a name has an index exactly when the book has a def of that name; at that
   index the compiled instance has that def: its name, a type and a body whose meaning
   (`src/Solver/Terms/meaning.bend`) is the def's, and a body that unfolds exactly when the
   def is not opaque; and two labels have one name only when they have one number.
2. **`Covers` is `Empty`.** The contract asks that a page that says done has each position
   covered. Fix: a session covers a position below its `next` at which its batch has a
   question.
3. **Two defs of one name.** A name's index is its first def, and only that def is checked;
   `Defs.keep` of the domain keeps both and asks both to be good. Fix in the code: a name that
   two defs have is never found, with a hint; it must hold after an edit too.
4. **Open defs.** `found` needs a world in which the filled book is the book. The world of the
   own bodies is one only when no open name has two defs. The fix of 3 covers it.

`Represents` has two halves today. `Sound`: what the compiled instance has as proven is proven
in the book. `Tracked`: after any edit, what it has as proven, and what the edit does not give
to ask again, is proven in the edited book.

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
| Conversion: yes means convertible in the theory | `src/Solver/Terms/proofs/conv.bend` (`same_conv`, `alike_conv`) | proven from three named hypotheses (`Forces`, `Peels`, `Parts`); a job is closing them |
| The theory's steps are confluent and stable under substitution; `Conv` is transitive | `src/Theory/proofs/meta_*.bend` | in work |
| Fitting: yes means fits in the theory | | waits for confluence |
| The typing rules on values are sound, with the fast entries of `conv.bend` and `Val.head` | | not started |
| The tables of `Compiled.of` agree with the book (the hypotheses of the rows above): the laws of the trie of names, and that `Tm.of` gives a term whose meaning is the term that it got | | not started |
| A proof of a def keeps what the compiled instance represents (`Prove.Sound` of `meets.bend`) | | not started; it joins the four rows above with the walk of `Prove.go` |
| `Law.Meets` | `src/Solver/proofs/meets.bend` | the compile, start and end laws and one tag of a question are proven; the page law is open; the statement is to correct first (section 4) |
| `Law.Edit` | | not started |
| The two Lean laws | | not started |

What the proofs taught about statements in Bend2:

- A function is used once. A hypothesis that a proof uses many times is a template parameter
  (`~h`) or comes as `Many(n, P)`: as many copies as the fuel.
- Conversion is sound only for values that are well scoped: each variable below the level,
  each closure with a value for each variable. The evaluator must be shown to keep that.
- The evaluator's theorem says nothing for a run that stops for fuel, and nothing on the log.

## 6. Defects that are known and not fixed

| Defect | Found by | Fix |
| --- | --- | --- |
| Two defs of one name: only the first is checked | the proof of `Law.Meets` | section 4, point 3 |
| The check does not ask that a body is closed; the kernel's `Def.Typed` does, and the evaluator unfolds a body that is not closed where the theory does not | the evaluator's proof | ask it in `Def.check` |
| A `let` whose value shows in the type: the checker on values accepts a def that the kernel's function refuses, and the reverse can happen | the rewrite's differential test | show that the theory types it, or keep a let's variable rigid as the kernel does |
| The log of reads can be smaller than before the rewrite on values, since less is forced | the rewrite | show which reads a verdict needs; `Tracked` rests on it |
| A def whose check did not pass is a user of the defs that its type and body name, but not of a def whose body the check unfolded on the way | reasoning | a failed check keeps its reads too |

Fixed on 2026-12-23, each found by a law or a proof: what "proven" means (a def with all that
it rests on); the table's set past the index 2^64; the evaluator's order of the arguments that
are left at a leaf; the fast live check on a name of no def.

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
| `src/Solver/laws.bend` | the solver as a `Contract.Solver`, and the laws as types |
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

- Confluence and substitution of the theory: `src/Theory/proofs/meta_*.bend`.
- Closing conversion's hypotheses: `src/Solver/Terms/proofs/conv.bend`, `proofs/machine.bend`,
  `values.bend`.

What remains, by kind:

1. **Speed and scale:** `generics_3200`; the memory of a session; the final table from the
   reference build on a quiet machine.
2. **The defects of section 6.**
3. **The statements of section 4:** correct `Law.Meets` (four points); write the laws that
   are not written; settle the wording of the second Lean law with the owner.
4. **The proofs of section 5**, in the order of the table.
5. **The join with the compile server, and forks** (section 2).
6. **The interface of a fact for the backend:** its type, and the statement of its law.
7. **The review sweeps of `AGENTS.md` 2.1.3**, which are not done.
