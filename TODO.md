# TODO

The one plan of this repository. `README.md` reigns, then `AGENTS.md`, then this file.
How to use it: take the first item of the queue that is not done. All else waits in "Todos".
**When two parts of this file disagree, section 1 is right.** Sections 2 to 6 have older notes, and quotes that are kept word for word.

**No sweeps and no polish, for any task of this file** (the owner, 2026-12-23). This replaces the sweeps of `AGENTS.md` (2.1.3, and the last line of its section 3): do not run them, and do not ask about them. Lint and type checks still pass before a commit. What counts is raw speed, scalability, traceability and incrementality.

**The goal, as a user sees it:**

```sh
bend3 ./foo.bend                # check and compile
bend3 ./foo.bend --check-only   # check
```

Many agents call this at the same time and get an answer at once. The first call starts a
server; each later call uses it, and uses what the calls of all other agents made.

## The solver: read this before you touch it

`src/solver_contract/README.md` is the authority. The owner confirmed this reading of it. Where an older text in this file differs, this section is right.

**The solver does one thing:** it looks for a world that matches the tags of a question.

- `found`: some world matches.
- `none`: no world matches.
- `unknown`: always allowed. It is never a defect.

**To check and to refute are that same act, with a different tag.** `found` does not mean "yes", and `none` does not mean "no":

| Tag | `found` | `none` |
| --- | --- | --- |
| `obey` the law | a world where it holds | it can never hold |
| `break` the law | a counterexample | nothing can break it |

**In our domain:**

- **A world** is one choice of bodies for the holes. With no holes there is exactly one world.
- **The synth** is the same search with holes left open: a `found` can come with the bodies as its witness. It is optional, and an agent never has to use it.
- **Fuel** limits all of it. When it ends, the answer is `unknown`.

**Tactics are free.** The model is `new_tactical_solver` of the repository `parable`:

- A tactic only proposes a world or a refutation, so its heuristics can be as crazy as we like.
- Only `found` and `none` must be justified, usually by a small proven checker that tests the proposal.
- When a tactic fails, the next one runs. When all fail, the answer is `unknown`. So a bad heuristic costs only fuel, and never gives a wrong answer.
- A new tactic needs no new proof when it hands over evidence that the checker already accepts.

## 1. Queue

| # | Item | Done when | Needs the owner |
| --- | --- | --- | --- |
| 1 | **Flat memory in the backend** (1.2), as the layout of 1.1 needs it. **Mostly done;** "What is left of item 1" below waits for item 2 | the store's tables and texts are flat in a module, with all frozen laws proven again | no |
| 2 | **In progress. One solver that replaces the verdict,** new, beside the one in `src/Solver/`, which stays ("Item 2, the plan" below), without incremental checking at first: one function under the Solver Contract. A check is a question with no holes, and the synth is the same question with holes, so there is no separate checker | it reads the text of `bend -o`, answers `found` for each def of our own book in less time than the verdict from scratch (51 s on 4 cores, 2026-12-24), and `Law.Meets` and the law of 1.6 are proven and frozen, the last also for the whole book. The check itself is proven ("The PR that finishes it") | the two laws of 1.6 are approved (2026-12-24); still to approve: the bytes of a question and of an answer |
| 3 | **The front end:** parse and elaborate today's Bend2 syntax, on top of the solver, which gives it the type of each node | its book means the same as the one of `bend -o` (1.4), and an edit of one def works on that def alone | what the law of a front end says |
| 4 | **The solver for the whole workflow:** incremental checking, tactics, and the synth with all its features (the ideas of 1.7, and each point of "Solver: notes on the synth and the search" in section 2) | a new tactic plugs in with no change elsewhere, a hole gets its body as a witness of `found`, and the yardstick of 1.7 is met | the law "up to one renaming" (section 4) |
| 5 | **One server program** on the shared store | two clients check and compile two books in one server, and an equal def is checked once | no |
| 6 | **The `bend3` command** (1.8) | two shells call it at once, with no server running, and one server starts | the parts of 1.8 that are only proposed |
| 7 | **Measure the whole workflow**, then fix the worst number | one table: cold, warm, edit, many clients; and its worst number is better than before | no |
| 8 | **More facts in the backend,** after their first use in item 2 | the compile that uses them is proven and faster | no: the frozen laws stay |
| 9 | **Speed of compiled programs** | the order of 1.5, measured against C | no |
| 10 | **The first compile** | 10 to 100 times faster than today's 0.5 to 0.6 s for each MB | no |

What "Done when" names is a proposal until the owner approves it as a check.

**What is left of item 1,** in this order. The speedups that are finished are in PR #22 (branch `feature/array-speedups`). The step for a read or a write at a wrapped index landed later, in PR #21: `editdist` 1.39 times fewer instructions, `terrain` 1.25, `bfs` 1.11, for 12.7% more of `src/main.wasm`.

1. **No log for arrays.** Paused, with a prototype. An array has one owner: `Array` is a `Type`, and the kernel accepts no def that uses one twice (tried on `bendtt.lean` itself, 2026-12-25). So nobody can hold the old version that the log keeps. But the laws of 2.5 also cover books that the kernel refuses, and there a write with no log gives a wrong result (tried: 707 in place of 507). So:
   - The word of a flat array is not marked as Data. The test that a value passes before it is copied finds it then, and makes a tree of it. A book that the kernel accepts never comes there.
   - A book that uses a value of quantity 1 twice gets no flat arrays. This is a check of each def alone.
   - The proof must know which values the rest of a code still looks at: today each value that a code ever had must stay what it is. This is the large part.

   This prototype and the step for a wrapped index together, against `main` (least time of 3 runs in node, on a busy machine): `terrain` 39 to 16 ms, `editdist` 15 to 10 ms, a loop of one read and one write 177 to 82 ms. The results of 27 programs are the same. Programs without arrays gain nothing.
2. **Loops that know the shape of a record,** and small functions in place of their calls. Paused, with a prototype that has no proofs. In millions of instructions: `kmeans` 3,696 to 651, `gameoflife` 8,331 to 2,326, `merkle` 1,572 to 476, `queens` 5,082 to 3,729. The cause in `kmeans`: a loop with 34 arguments, where a call gives 16 at once.
3. **Texts:** 1 to 3 bytes of a list in one word (see "Lists of bytes" in section 2). Paused.
4. **The cliffs of `cliffs.ts`,** in instructions for each round (2026-12-25, with whole reads and writes of arrays):
   - A sum of two `Word`s of 36 bits or more: 17,737 and up, where 32 bits take 55.
   - A read and a write of one number in an array: 635. The memory access is a few of them.
   - A loop with 16 arguments or more: 222 and up, where 15 take 49. The same limit stops 15 values that stay alive over a call, and 15 fields of a record.
   - A match with 7 cases, 14 constructors, or a body of 10 operations: 1.6 to 2.3 times the size before it.
5. **`rev` got slower:** 17% in bun and 29% in node against `main` before loops. `Rt.follow` of the collector, which lays the cells of a list side by side, takes 12% more instructions there. It helps `tree` and `deep` little or not at all.
6. **A new profile of the compiler** after these, then flat tables for what is still slow. Arrays of plain numbers are ready for that.

**What Bend guarantees and compiled programs do not use yet,** the largest measured gap first (the owner, 2026-12-25: use this everywhere, and aim at 100 times). A guarantee that only accepted books have needs a cheap test with a slow way behind it, as in point 1, since the laws of 2.5 cover all books.

| Guarantee | What it allows | Gap | State |
| --- | --- | --- | --- |
| The type of a `Word` has its size | machine arithmetic for more than 32 bits | 17,737 instructions against 55, about 300 times | not started; few programs use such numbers today |
| An array has one owner | writes in place, no log, no versions | a loop of one read and one write: 21 ns, 2.8 by hand, under 1 with no tests | point 1; the times are from before the step for a wrapped index |
| Each function is pure and ends | several passes over a list become one loop | 1,038 instructions for each element against 65 by hand, 16 times | not started |
| The number of rounds, or the arguments, are known | the loop is unrolled, with no record in memory | `kmeans` 203 to 21 ms | point 2 |
| Two halves of a value have no owner in common | work on several cores with no locks, then SIMD and the GPU | the untrusted C gains 1.8 to 5.6 times on 4 threads; the rest is not measured | needs the owner: a target with threads changes what the laws trust |
| Any value of quantity 1 has one owner | a cell is used again in place, less work for the collector | the runtime, mostly the collector, is 34 to 40% of a compile, so at most about 1.6 times | after point 1, with the same proof |
| Types and proofs | no tests of what is known | at most 19.7% of the cycles of a compile | item 8 of the queue |

Loops over plain numbers have little left: `mandelbrot` takes 553 ms and the untrusted C 446.

**The general forms.** The points above are special cases of four ideas (2026-12-25). Build the general form when a special case needs a proof anyway:

1. **The solver finds the cheapest equal program** (the owner, 2026-12-25: no checker of its own, but a solver under the Solver Contract, so it also synthesizes). The optimizer becomes a domain of the contract:
   - A world is a code. The instance is the old code, with the constraints "the same result", "at most the same memory", "at most this size" and "cheaper than this". A question with a finished code is a check; a question with holes is synthesis, and the witness of `found` is the new code. With "break" on "the same result", a world is a code that differs, so the same question also refutes a wrong rewrite.
   - The compiler takes a code only with a `found`. With `none` or `unknown` the old code stays. So no frozen law changes, and nothing new is trusted: the laws of the contract say that each `found` is true.
   - Heuristics only say what to try and in what order. They need no proof, and a bad one costs only time. Joining, unrolling, one loop for several passes, one step for an array and the limits behind the cliffs become heuristics or rules. Today a pass has its own proof: 7,500 lines for joining, 65,000 for `Drive`. The relation exists (`Seg` and `R` in `Select/proofs/join_run.bend`).
   - It is a second domain next to the one of the types, since the contract gives a solver one domain. What both share is the engine: the store, equality, the memo, the search and the fuel. So build these parts once, with item 2 of the queue.
   - The first check of this kind has landed with the step for a wrapped index: a code is only taken when `Same.code` (`src/Compiler/Recode/`) accepts it. It takes questions with no holes, on code with branches and no loops. Next: holes; then jumps and loops, where each round of the new loop must use up at least one step of the old one; then a measured cost.
   - **A law that the user proved is a rewrite** (2026-12-25): with `slow == fast` in the program, the compiler may run `fast` where the source says `slow`. A law on a range ("this index is below the size", "these numbers stay below 65,536") drops a test, or picks a narrower number for SIMD. No C compiler has such laws. It needs the solver of item 2 proven first, since a wrong "equal" breaks a program with no sign of it.
     - **State** (2026-12-25, not in the PR yet). Proven, and accepted by the kernel: in a book that is typed, live and short, when one side of a proven equation runs to a plain value (labels and pairs, no function), the other side runs to the same one (`Claim.one_result`); and each closed live term of such a book ends (`Claim.halts`). Short means that each call of a def to itself gets smaller within its first 8 arguments: Bend cannot prove the general claim, since a program could then run itself and give the opposite answer. The compiler must test it (`Book.is_short`).
     - **Paused** (the owner, 2026-12-25): first comes a solver that is ready to stand in for the verdict; this gets a PR of its own.
     - **Design** (2026-12-25). The own function of `slow` gets a switch: it reads one flag and goes to `fast`, or to its old code. The first try runs with the flag on. When it runs out of memory, the program starts again with the flag off, which is today's program, so `enough_memory` stays true. The input waits in a third memory, of any size, that only the start code reaches. By reading, no frozen law changes. When a law comes or goes, the server writes the code of `slow` again from its log: no optimizer is asked, and `W` does not list it. A new command, `S`, names each switched function, its law and `fast`. The laws that count have the form `slow(x1..xn) == fast(x1..xn)`: the same arguments in the same order, fewer loops in `fast`, and `fast` does not reach `slow`.
     - **A prototype** gave the right bytes in bun and node, also after a forced failure. `total(wide(bump(xs)))` on 2 MB: 653 ms to 35 ms for one pass, 11.0 s to 0.44 s for 20 (bun, loaded machine). It costs 1.8 KB in the module and 1.6 to 3.1 ns for each call of `slow`. None of our 30 test programs has a law that helps.
     - **To do:** a whole program keeps its result after the switch: proven (`Claim.whole`). The restart: proven in a clone. Left: the finder of the laws, a program with the flag runs as the one or the other, the third memory, the start with two tries, the server and the engine, and `S` with its law. Our own compiler gains nothing: its 9,809 equations have no slow and fast pair.
   - Not known: what it costs in compile time. It finds only what its rules can show; for the rest it answers `unknown`.
2. **Choose how a value is stored.** Flat arrays, rows, texts of 1 to 3 bytes in a word, numbers in a word: each is a layout for the same tree, with a proof of its own. The general form is one description of a layout, one proof that reading gives back what was written, and a free choice for each type.
3. **Know that nobody else sees a value.** One proof of "one owner" serves arrays with no log, cells that are used again, and work on several cores.
4. **Never answer a question twice.** The incremental compile, the shared store and the solver each keep answers under a key. The general form is one store: the key is what was read, the value is the answer, and all agents share it (1.1 and item 5 of the queue).

**Arrays with pointers in them stay trees.** The collector moves the young cells and does not look in the old ones, which is right only because a cell never changes. A write in place would need a list of the arrays that were written. Plain numbers have no such problem.

**Item 2, the plan** (2026-12-24). The owner's words: "radically reimagine it for speed at scale", under the Solver Contract, as long as it checks and synthesizes Bend. **Do not delete today's solver.** Its ideas for the synth lead the design: a synth over many defs in combination, at scale.

**The design** (the owner agreed on 2026-12-24; a trial of points 1, 2 and 7 is built, see below):

1. **Each term is stored once, under a number,** in flat rows. "Is it the same text?" is then one compare of two numbers, at each level of a comparison. Counted: the first 20,251 defs of our own book have 7.0 million terms, and 1.3 million different ones; the 1,344 defs of the solver have 1.7 million and 42 thousand.
2. **A term with the values of its variables has a number too,** and holds only the values that it uses. Its weak head is computed at most once, only when something needs it, and then serves each def and each candidate.
3. **A hole is an ordinary term.** A run that needs a hole stops there and names that hole. What was computed without a hole counts for each way to fill it.
4. **One table of goals for all defs.** A goal has a number, so two defs with the same goal share one search. A question can have holes in many defs, and they are one search.
5. **A failure names the holes and the defs that it read.** It then cuts each combination that agrees on them, also across defs. This is the lever for a synth of several defs at once.
6. **Tactics only propose,** and one checker decides, as in "The solver: read this before you touch it". A check is the search with no hole.
7. **Each stored result records what it used:** the defs whose body it unfolded, and the defs whose type it read. An edit then checks again only what used the changed part.

**The trial of the core** (2026-12-24, `tools/solver-dev/scratchpad/core/`, TypeScript, no proofs). It finds all 36,069 defs of our own book. On 1,214 damaged defs of three books it gave the kernel's answer each time, 1,068 of them a refusal.

| | Kernel | The trial |
| --- | --- | --- |
| Our own book, 36,069 defs | 51 s on 4 cores | 11 s on 1 thread, with another program running; 7 s as 3 parts at once |
| `src/supersolver.bend`, 1,344 defs | 5.2 s | 0.06 s |
| `Compiler/Runtime/proofs/arr_get`, 712 defs | 1.5 s | 0.13 s |
| `Incremental`, 7,462 defs | 16.5 s | 1.25 s |

The kernel's times include the start and the reading of the text. The trial's do not: it reads the whole book (113 MiB of text) in 2 to 3 s more. It holds one parsed book, and its times vary by up to a half between runs.

What the trial showed:

- **A run of n successors is one row** (`n` and what is under it), and `Nat.add`, `Nat.double`, `Nat.cmp`, `Nat.sub` and `Nat.mul` take a whole run in one step. Before this, 5 defs that count to large numbers did not end within the limit of steps.
- **The terms made while checking go into a small store of their own, which is emptied after each def.** This changes point 2: a weak head serves all candidates of one question, and not other defs. Reuse between defs saved less time than the larger tables cost. It also makes each def independent, so parts of a book run at once, and the list of what a def used is exact.
- **The cost of an edit,** when only what used the changed def is checked again: a new body costs 0.2 ms for half of the defs, 8 ms or less for 90%, and 0.44 s or less for 99%. A new type costs 0.6 ms, 7 ms and 0.11 s. The worst is the body of `Nat`: 22,902 defs, 9 s. This was counted from the lists, on one thread; the reuse itself is not built.
- **46 defs take about 40% of the time.** They count numbers in ways that the five fast functions do not cover yet.

**The trial of the synth** (2026-12-24, `synth.ts` in the same folder, no proofs of its own). The core checks each answer again from nothing.

- **A hole is an open def, applied to the variables in scope.** So holes in one body and in many defs are the same thing, and one search fills programs and their proofs together. In one question it finds `dbl`, `half` and the proof of `half(dbl(a)) == a` in 25 ms; `mul(a, b) == mul(b, a)` with its six lemmas in 85 ms; and `rev` from the one example `rev([1, 2, 3])` in 11 ms.
- **A hole is refined only when a test needs it.** The tests are the laws at small values. A test that fails names the holes that it read. The search goes back past all others, and does not try that combination again, also across defs.
- **What an answer holds.** `none` has the values at which a law is false. When a second body passes too, the answer names an input at which the two differ, so that the caller can add that example. `unknown` has the best body so far and the goals that are left.
- **Our own proofs, hidden and searched again** (the equations of `Incremental` and what it uses, one at a time, 2,422 in all). No answer was wrong.

| Fuel, in steps | Asked | Found | A found one, half within | A failed one, half within |
| --- | --- | --- | --- | --- |
| 30,000 | 484 | 31% | 3 ms | 7 ms |
| 1,000,000 | 242 | 49% | 5 ms | 89 ms |

Both samples hold defs that the search was not tuned on. The first version found 31% of the same 242. What made the difference:

- **A call is unfolded only where that decides a case.** Full evaluation turned `Trie.set` into a page of hash bits, and then no law about it fits.
- **A λ may say `+` where its binder does not, when the type is plain data.** Before, the search refused good proofs that use a variable twice.
- **Two names for one call match:** the later one is opened first.
- **Order of the moves:** a record that something waits for is opened first, then the arguments of the def, then cases on the value of a call.
- **All equations in reach go into one set of classes** (an e-graph), so that their order and direction do not matter.
- **Likeness orders the laws, without training** (`rank.ts`). A law scores by the rare names that it shares with the goal, and by the proofs of the most alike statements that used it. The law that a proof needs is then in the first 40 of all in 89% of cases, and in 9% by size. By itself this found no more proofs here: most times the law was already among those tried.
- **Likeness by behaviour** (`like.ts`): defs of one type, run on the same inputs. It takes 83 ms for the 1,606 defs that could run, and gives 61 pairs that act the same. With so few inputs some are by chance (`Bool.all` and `Bool.any`), so a pair is only a law to test and prove. The search does not use it yet.
- **The proof of an alike statement is tried first,** with the names changed as the two statements differ. By itself this proves 61 of the 2,422, in about 1 ms each. Many of them are one law that our source proves twice (`and.l`, `and.r`). The search had found most of them before.

The trial has done its work: the last moves added almost nothing (117 to 118 of the 242). What it still lacks, to be built in the Bend version:

- Goals with large constants, which unfold into bits (`num_moving:never.not`).
- Premises that are functions or `Or` types (`users:move.here`, `num_func:same.u`).
- Tests that cost more than the proof, which is `{==}` (`law_steps:module.edit`).
- Lemmas that the search makes itself, from a stuck goal or from two defs that act alike.
- Near misses in the answer. Now it says how many tests the best body passes, and not at which input it fails first.

**The theory of chunks** (the owner's, 2026-12-24). This is a hypothesis to think with, and not a design to follow. Take what was seen, doubt the rest, and bring your own ideas.

The theory, in two parts:

- **Reduce in chunks until nothing changes.** Work on chunks of defs, not on the whole book. When a chunk shrinks enough, new chunks are likely to be born from what is left. So the whole program gets smaller step by step, lazily.
- **Search is a bounded enumeration, symbolic where that is possible, of nested chunks of a guessed size.** The searchers estimate as well as they can, so "optimal" is always an approximation.

What was seen (`rounds.ts` and `chunk.ts`; 30,000 steps for each question, two groups of 300 neighbouring proofs, all open at once):

| How the 300 are asked | Group 1 | Group 2 |
| --- | --- | --- |
| Each alone, none may use another | 83 | 85 |
| As a chunk, in the order of the book | 88 | 89 |
| As a chunk, last def first, woken by what gets proven | 90 | 89 |
| All others given as proven (the most that this search could get) | 98 | 97 |

- **Proofs open the way for others.** The chunk wins back about a third to a half of what is lost when the helpers are open too.
- **The order hardly matters for the result,** but it does for the cost: the last row but one took 608 and 560 questions in place of 300. Waking only those who looked for a law took 1,119 questions in place of 1,943 on 400 proofs, for the same result.
- **Different defs get stuck on the same goals.** The 217 defs of group 1 that were not proven left 196 different goals. 108 of those are left in two defs or more, and they touch 174 of the 217. In group 2 it is 97 of 161, and 179 of 215. This looks like the birth of new chunks. Beware: many of these goals come from one popular law that all neighbours try, some are false (`False{} == True{}` is the most common).
- **More fuel for one goal stops to help early** (the table above). Here a chunk is still one def, with a fixed share of fuel for each pass. No chunk had several defs, a guessed size, or a split.

**The first question that would decide it was tested, and the answer is no, in the simplest form** (`birth.ts`, 2026-12-25). After the 300 were asked as a chunk, each goal that two defs or more were stuck on became a law of its own, before the defs that wait for it. A proof of it then woke those defs. The other way was to give the same extra steps to the stuck defs themselves:

| Group | As a chunk | Then shared goals as laws | Or more fuel for each | Extra steps of the two |
| --- | --- | --- | --- | --- |
| 1 | 88 | 90 | 100 | 13.7 M, 15.1 M |
| 2 | 89 | 91 | 98 | 13.5 M, 14.3 M |
| 3 | 91 | 93 | 103 | 14.9 M, 15.0 M |
| 4 | 79 | 80 | 83 | 10.4 M, 10.6 M |

- Of about 140 shared goals in a group, 15 to 25 were proven and 34 to 49 are false. Most of the proven ones are small facts that the search could prove anyway, such as `or(a, a) == False -> a == False`.
- So a shared goal is mostly the trace of a popular law that did not fit, and not a missing piece. To cut the false ones early, by a test at small values, proved no more defs either.
- What this does not say: how a chunk of several defs does, or goals chosen by a better sign than "two defs are stuck on it". A goal could be asked for by what it would finish: the last open goal of a proof that is otherwise done.

Ideas. The first is the one that was tested in its simplest form; the others are untested. Use, change or drop them:

- **What is left is the name of a chunk.** Reduce a goal as far as it goes, and give its variables standard names. Two defs with the same rest are then one chunk, found by one compare. Rests that are only alike have a common shape (anti-unification): a law with holes, which could solve them all.
- **Chunks split and join by what they wait for.** Goals that share no hole and no open law are apart, and can go to different workers. Two chunks that wait for the same thing are one.
- **Guess the size, and be wrong cheaply.** Give little, then twice as much, and so on, with a restart. The sum stays within a small factor of the right guess, without knowing it. A better guess can come from alike chunks that are done.
- **Pay for what a chunk may unlock,** and not only for its own chance: (chance to solve it) × (how many wait for it) / (cost).
- **What only grows can be shared without locks.** Proven laws, false goals and combinations that are ruled out are true for all, in any order. So a swarm could merge them freely and still end at the same place. "Not found with this fuel" is not such a fact: it needs its fuel, and the laws that were there, beside it.
- **A solved chunk becomes one step.** Its law stands for all the work in it, so the next level up has shorter proofs. Levels could build on levels.
- **Perhaps it is all one loop.** A check is a chunk with no holes, an edit is a chunk that grew again, and a faster body for a def is a hole with the law "equal to the old one". If so, the checker, the synth, the incremental engine and the supercompiler could share one engine and one queue. Two defs that act alike (`like.ts`) would be chunks that may merge.

Questions that would decide it:

- Does a goal that is the last one open in a proof, solved as its own chunk, prove more defs for the same total fuel? (For any shared goal the answer was no.)
- Does a chunk with several defs beat the same defs one by one, for the same total fuel?
- How far is a guessed size from the best fixed size, measured afterwards?
- Do the chunks keep getting smaller on the whole book, or does the work stop at a hard core? What is in that core?

If the answers are no, the theory is wrong for us, and that is worth to know early and cheaply.

**The PR that finishes it** (the owner, 2026-12-25): PR #21, the branch `feature/speedup`, stacked on PR #22, which has only the speedups from before the solver. So those can merge when the solver does not pass. PR #21 is ready to merge when the solver is proven and the backend uses it:

- **The proof in Bend is done for the check:** `Law.Def` and `Law.Book` of `src/Solver/Core/laws.bend`, and `Law.Run` of the program that answers one question (`src/Solver/Core/main.bend`). The kernel's `Book.check` accepts both books whole, with no cache: `proofs/laws.bend` (11,569 defs) and `proofs/main.bend` (11,840 defs). A change of the core's code needs that run again before it lands.
- **The proof in Lean is done for a proposed form of the bytes** (`src/Solver/Protocol.lean`): `found_def` and `found_book` of `src/Solver/Laws.lean` are proven in `src/Solver/Verdict.lean`. Their one added premise is that our whole book has the solver's program and the proof of its law (`missing B S = []`). `src/Solver/scripts/Missing.lean` tests that. `src/main.bend` has that import now, the kernel accepts the book (46,962 defs), and nothing is missing in it. Open: the owner's look at the bytes, and then the freeze of the two laws.
  - **`Compiled`, that our compiler made the solver's module** (checked 2026-12-25, not a proof): Lean writes the same pruned book and the same questions, byte for byte, as were used; `src/main.wasm` gives the same module of 2,535,188 bytes in bun and in node; and it answers 20 of 20 questions right. So it rests on README 1.6, as `src/main.wasm` does. A proof in Lean with no engine is out of reach for now: the interpreter would run for days, and the pruned book (1,011,144 bytes) is about 9% too large for the law that bounds the memory. Each change of the solver's program needs the two runs again.
- **In the backend: one way to compile, and no second entry** (the owner, 2026-12-25). `compile` runs the solver itself on the defs that the program uses. When it finds all of them, the code may rely on their types; for any other book the code is today's. So `no_wrong_result` and the others stay true for every book, with the same words, since a fact is used only after our own proven solver found it. After that, a proven law is a rewrite. Two points to solve, both in the incremental laws:
  - The two laws on edits hold as they are: a fact comes from the map of names, so the order of the defs does not matter (`incremental_equals_fresh`), and the optimizer does not see the answer of the solver (`an_untouched_group_is_not_optimized_again`). An optimization that uses a fact must keep both.
  - **Landed** (2026-12-25), proven: the kernel accepts our whole book with it, 46,689 defs. It deleted `src/Compiler/Facts/spec.bend` and the second entry of the compiler, with `Law.NoWrongResult` and `Law.NoFact`. No optimization uses a fact yet, so a checked compile costs and brings nothing so far: the first such optimization is next.
  - **The cost:** a checked compile takes 1.3 to 2.1 times the instructions of a plain one (`terrain` 1.60, `kmeans` 1.30, `hashmap` 2.07, the compiler's book 1.50), and a plain one costs the same as before. The compiler's module grew from 5.28 to 7.84 MB. A start of the compiler takes 37 ms more in bun and 22 ms in node, since the module is larger: 2.01 MB of the 2.55 MB are the core, and pasting defs into it made 1.00 MB of that. Of the added instructions, before the store followed the size of the book: the core reads the bytes into its store (34 to 53%), checks (16 to 43%), the book is written as bytes (6 to 18%), and a new store is made (9 to 15%, now less). For an edit, the answers are to be kept for each def.
  - **Edits: landed (2026-12-25), and the check is still off by default.** The defs are cut into groups of about 32 by a hash of their names, and each group is checked in a small core of its own: a small book first, then a wider one, then all bodies that the group reaches, so a "no" is never a guess. The book alone decides the groups, never the history of the session. The engine keeps the answer of each group over edits, and `found.fresh` (`Engine/proofs/tab_types.bend`) says that this is the answer of a fresh compile. Measured on 20 real commits of the compiler: an edit takes 5,913 M instructions at the median and 33,872 at worst (996 new defs), a first compile 39,886. The price: a first compile of the compiler's book takes 47,191 M, against 31,577 with one core for the whole book; `kmeans` 15% more, `terrain` and `hashmap` 4%. An edit with an error near the top of the program costs up to a first compile. Without the check, the same edits take 798 at the median and 10,698 at worst, and a first compile 17,211. Larger groups make the first compile cheaper and an edit dearer: with 64 defs 35,137 and 6,517 at the median, with 128 defs 32,275 and 7,397, so 32 stays. Tables of a core that are sized by its book gave no gain. To do, the largest first: find out why the collector runs over the whole heap in an edit (50% of the one edit where it was counted); skip a group when no name that it looked at changed and its order is the same (up to about 1,600 for each edit, needs a new proof about the walk of names); do not ask a group again only because the order of its defs changed (10 to 38 groups in 3 of the 20 edits); read each def once and not 3.3 times (44% of the check in a first compile).
  - **The linker is slow when a program loses most of its functions** (34,600 M instructions in `Sorted.set` and `Sorted.cut` of `Link`, which look quadratic; seen when the body of `Compiler.compile` was taken away).
  - **Later:** fill the store straight from the terms, with no bytes between (15 to 24% of the added cost, an estimate; it needs a new theorem). Then: one step that fills a new array (at most 3 to 5%), the numbers of `St` and `World` in one flat array (about 7% on `terrain`), and shorter names of functions (217 KB). And less pasting inside the core, which makes 1.00 MB of its 2.01 MB: how much speed that pasting gives is not measured.
  - **Unchecked, for prototypes** (the owner's idea, 2026-12-25; part of this PR): the fuel of the solver is a parameter. With none, each answer is "do not know", so the code is today's: right for every book, quick to compile, with no speed from facts. There is no mode that uses facts which nobody checked.

**This PR does not replace Lean** (the owner, 2026-12-25). The solver lives beside the kernel: the verdict of `bendtt.lean` stays the authority, `src/verdict.ts` and the milestones stay as they are, and so does each frozen statement. A later step may put the solver in the kernel's place, when the owner says so.

**Ready to swap at any time** (the owner, 2026-12-25; now first, and all that PR #21 still takes in). The solver lives beside the kernel, and the owner can put it in the verdict's place whenever they want.

- [x] Lean: a yes for each def, from any number of sessions, says that the whole book is well typed and live, with no name twice (`found_sessions`, `found_logs`). The program of one question takes 38 MB at most, and our book has 303 MB, so this one is about the program with commands (`src/Solver/Core/serve.bend`).
- [x] Lean: our theorems start from a sound book, however it was judged. The frozen ones keep their texts.
- [x] Lean: the kernel is needed once (`chain`). The solver of an accepted book judges the next book.
- [x] The kernel accepts our book with the new law in it (`Law.Session`): 55,476 of 55,476 defs, with no cache (2026-12-26).
- [x] The command, `SOLVER=1 bun src/verdict.ts`. The judge comes from the last accepted book, never from the book that it judges. The kernel stays the default. The solver of a book that the kernel accepted judged a changed source, and the kernel then gave the same answer. It refused a wrong def and named it.
- [x] A yes for each def of our book of today (55,476 defs). The whole job on the same machine, 1 thread: 127 s, and 202 s for the kernel. With 4 threads: 67 to 73 s, and 63 to 89 s for the kernel, so no clear winner there. The solver takes three times the memory.
- [ ] The run of the interpreter that shows where `src/main.wasm` comes from. The last one that a commit names is of 2026-12-21.
- [ ] The owner: the bytes of a question and of an answer, the step in `README.md`, and whether CI also checks that our book holds the solver's law (`src/Solver/scripts/Missing.lean`) and pins the solver's statements.

**Where the core says "do not know" and the kernel says yes** (measured 2026-12-25). Our own book needs none of them.

- More than 2^23 steps for a def. A simple proof that counts takes 12 steps for each unit: 524,288 is found, 1,048,576 is not.
- `f(x) == f(y)` where `f` does not use its argument, and `x` and `y` take long. The same for a type that takes long to compute (2^12 steps are found, 2^19 are not). The kernel compares first with no def unfolded.
- An enum matched in the reverse order of its labels: 4,000 are found, 6,000 are not.
- A yes of our theorems unfolds an opaque def, and the kernel's checker does not.

**Where to take the solver next.** None of this is in PR #21. The commits are reachable from the head of the branch `claude/heavy-builds`. None may be merged as it is.

1. **Asks about defs that a change touched** (`c8ae595`, a trace that is not for a merge). The usual ask takes under 1 ms, but on 7,650 defs the slowest tenth takes 5 s or more with 1 agent and 21 s or more with 16, and the whole book takes 6.7 s from nothing. 6 defs of a book of 750 take 2.7 s one by one, and all 750 take 0.5 s. The likely cause, from reading the code: each ask first makes up to 32 small books, and then reads its whole part of the book again. First count it with the trace. Then: one ask for all touched defs, no small books after a refusal, and no whole part when each asked def has its yes.
2. **The program for people and agents** (`53d9e57`, laws `f93e266`). It never changes a file of the user. The laws True and Answers are proven from the law Readable, and Readable is not proven: that is first. Of the law GoesOn, two parts are proven. Open: the same ask again, the price, checks with asks in between; a search with asks in between leaves the law. Then clean error texts, and what `--fuel 0` says.
3. **Paid work that stays over an edit** (`adb2558`). The code is written: with an edit after each slice, a hole is found after 8 slices, and before it was not after 200. The proofs of `edit_law.bend`, `keep_known.bend` and `edit_same.bend` are broken there. First `fit_same`, then these, then the law Counts, then the check after a very large edit, which can take longer than a new run.
4. **The search** (`f704ee6`, and `7555a43` for an order by similar laws). Alone it proves 274 of 1,171 laws (23.4%), and for 23 of 100 laws that stay open it gives a proof with its finished cases and the goals that are left. It seldom finds a real program: 1 of the first 47. First run the 130 programs on this state, and test the limits and the order on laws that they were not tuned on. Then search each goal that is left as a lemma of its own, and make a constant a variable (an accumulator).
5. **The speed of a first check.** On our whole book (55,457 defs), one thread: a read takes 24.4 s of processor time and the check 78.9 s. The reader of names landed (`5c9dc23`, 22% less for the reading). An agent with no context and one that went on with ours looked at the rest on 2026-12-26. Nothing below is proven. The commits are prototypes and must not be merged.

   | | Today | Each term sent once, and calls of at most 16 arguments (`8697787`) | The same algorithm in C |
   |---|---|---|---|
   | Read | 24.4 s | 6.4 s | 1.75 s |
   | Check | 78.9 s | 70.3 s | 2.8 s |

   All three find all defs. The C version takes 21 steps fewer of 68.7 M, and nobody has explained that yet. So no trick in the check gives 100 times: one step costs too much in our compiled code. On a small book it makes 73 calls and 2.4 KB of new cells, and builds a state of about 20 fields again and again.

   - [ ] **Send each name and term once.** The book falls from 151.5 M items to 14.4 M. The laws speak of the bytes that `write` gives, and the owner wants no change of a law. So prove that the short form unpacks to exactly those bytes, and that a wrong item number is refused.
   - [ ] **Keep the store of a book that was read.** To load it takes 0.55 s, for a file of 915 MB. It must be tied to the hashes of the module and of the book, and it adds to what is trusted.
   - [ ] **A cheaper step from the backend:** results in registers, and more than 16 arguments with no closures. At most 27 times for the check. Other programs may gain too. It is the largest work here, in proven code.
   - [ ] **The table of terms as two flat halves** (`2f2e6ad`): the check takes 13% less and the read 5% less. No law changes. The proofs are open: `Rows.get`, `set` and `new`, then the 9 files that name `Array<S.Row>`.
   - [ ] **The heaviest proofs:** three defs in `src/Compiler/proofs/big` take about 10 s of the check, and 100 defs 36% of it. Simpler proofs would probably help the kernel too.
   - **100 times is for edits:** check only what a change touched (item 1).
   - **Tried, with no gain:** one flat array for the state (1.5 times slower), arrays with no log (1.8 times slower), heavy defs first with 4 threads, small loops for the letters of a name, a memory of types over all defs (10% of the steps), threads that skip bodies (2 to 3 s once each term is sent once), one compiled module for all threads.
6. **A first comparison that unfolds nothing** (`855b5ed`, a design). It takes away the second limit above, and changes proven code.
7. **From the file to the book,** with Bend's own parser: 0.35 s for a small file, 17.7 s for `src/solver.bend` (7,837 defs), of which 13 s write the terms. Our own parser replaces this step.
8. **Proven laws as rewrites,** only where the user says so: `2e35f00`, `3a63ec7`, `081489e`, `686f2ad`, `a699cd5`, `c04ae03`, `8933cf2`, and the prototype `473ecb4`.
9. **A certain no** (planned with the owner, 2026-12-26; no code yet). The contract has it: `None` is true only when the question is `Refuted`, so no answer can exist. Our solver never says it. It refuses with `Unknown` and a hint that gives the reason. A yes is safe without this. The gain is for agents: after a `None` they change the code or the law, and do not search for a proof that cannot exist.
   - **The contract does not change.** `Law.Meets` already asks that each `None` is true. How often the solver must say it is a law of our own, one for each kind of mistake that we choose: for that kind it always says `None`, never `Unknown`.
   - **It cannot cover everything:** types may run almost any computation, so `Unknown` stays.
   - [ ] First, a value used twice, or a recursion that does not get smaller. `Book.Live` is a computed test, so the proof is that our live check gives the same result. State the law first.
   - [ ] Then, two finished values that differ, such as a proof of `True == False`. Both Bend's Lean file and our own theory (`src/Theory/proofs/meta_diamond.bend`) have the proof that this rests on: reduction is confluent.
   - [ ] Later, the deeper type errors. The proof must show that no derivation exists.
   - Never a `None`: out of steps, and a type that is not written.
   - Measure how many of the refusals in real edits each kind covers, before its proof.

**What the proof found so far,** each one closed in the code:

- A closed term of the empty enum was found, in a book of 8 defs that the kernel refuses. A run of successors was checked once for all, also where the type of the last part of the pair names the field, and so differs at each successor.
- With 262,144 variables in scope, the count of uses wrote over the count of the first variable, so a linear value could be used twice.
- A question before the whole book was there, and then the rest of the book, let a check write over the rows of the book.
- After 2^31 checks in one session, old entries of the tables would count as new.

**Our whole book, with these fixes** (2026-12-25): the solver finds 38,631 of 38,632 defs. The other one, `layout.few`, runs out of steps and gets `?`. One thread took 43 s to read the book and 94 s to check it, with 12 other programs on the 4 cores, so the time says little; it is to be measured again on a machine at rest, against the kernel.

**Why that one def was missed** (2026-12-25): the core gives a def no more steps than its store has free rows, and `layout.few` counts to 54,000 to make a word from a number, 21 steps for each unit. Its statement now uses a comparison, and the core finds it on a small book; the run on the whole book is still to do. The general weakness, a `?` for a proof that makes a `U32` from a `Nat` above about 84,000, is solved with a rule in the core that takes the number in one step. It is proven, the kernel accepts the core with it, and it lands with the next `src/main.wasm`. Later, only when a real book stops with free rows: count the steps and the rows apart, for about twice the work in the same memory; it needs a new field in `World` and changes in about 20 proof files.

**`Law.Book` takes a list of the answers** (the owner agreed, 2026-12-25). Its premise was a function that gives the answer for each index, and Bend lets a proof use a function once, so only for one index. The conclusion is the same, and so are `Law.Def` and the Lean statements.

**What is left, in PR #21** (the owner, 2026-12-25: the solver abides by the Solver Contract and synthesizes):

1. **The four operations of the contract around the core** (`src/Solver/Core/solver.bend`), with their laws. **The laws are stated first** (the owner), in `src/Solver/Core/solver_laws.bend`. The table in section 4 says which are proven. `Law.Meets` is the contract, with holes, and `Law.Edit` a change of a def or of a hole. The contract lets a solver say nothing, so there is more: `Law.Answers` (each question gets an answer; `unknown` when the fuel ends), `Law.Reads` (what a page gives is in rows that a caller reads), `Law.Checks` (when a question rests on no hole, what the core says of the part that it rests on comes out with enough fuel: a found, or each def that is refused, whatever else the book has; without this law a solver that looks at nothing met all others), `Law.Bodies` (a found comes with a body for each hole), `Law.Hints` (each `unknown` has a hint, and each hint is true: a partial result with the goals that are left, which are enough for the whole; a fix; or a cut, the bodies that are ruled out with all that agree on them), `Law.Once` (an answer costs the next session no fuel, and an unknown stays as useful as it was), `Law.Costs` (when the fuel ended, the page says how much more brings an answer or another hint), `Law.Adds` (fuel in two parts does what the same fuel does at once) and `Law.Keeps` (a found is kept after changes of defs that it does not rest on). The laws are to be proven for every proposer of bodies, so that the search can change with no new proof: the core checks each body that is proposed. No law yet: two copies of a session that are joined, which a server with several cores will want. The owner refused a law that "each answer is found in the end": it lets a swarm wait for 1000 minutes. No law says how fast, or how good a hint is; both are to be measured.
2. **The search,** which plugs in as any proposer: goals, holes in many defs, and the cuts (points 4 and 5 of the design), with the tactics of `src/Solver/Terms/synth.bend` and those of the trial of the synth. In progress. What it rests on is proven: one check with open holes holds for all bodies of the holes (`src/Solver/Core/proofs/heads.bend`).
3. **Programs, not only proofs** (the owner, 2026-12-25: they come in this PR). The user gives the type and the laws, and leaves a hole for the body: the solver looks for a body and the proofs of its laws together, since a type alone admits any program of that type. Today the search (`src/Solver/Core/propose.bend`) fills one hole at a time, and only proofs of laws: 36% of 486 hidden proofs of our own book with 30,000 steps, each accepted by the core. Next: partial results, several holes with cuts, programs.
   - **The proofs are the limit, not the bodies** (2026-12-25, 130 programs of the engine's book with all 1,171 laws that name them, 30,000 steps for each law). With the body of our own book given, the search proved 237 of the laws (20%), and all laws of only 6 programs. It never tried 310 of the 934 open laws, since they do not end in an equation; with that fixed it proves 264 (22.5%). What our own proofs of the 934 use: a lemma that nothing else uses, 66% (17% with induction too); another law of the same program, 15%; library lemmas, 15% (4% with induction too); induction alone, 1%; none of these, 4%. So most of what is left needs new lemmas from a stuck goal. The rate for whole programs is not known yet.
   - **Laws that say too little get a constant as their program.** On a small book of 11 names, 4 of the 6 bodies found are constants. Count these apart in each number, and let the search try them last.
   - **A search for a program shows laws that say too little.** By reading, no law excludes that `Place.may` and `Home.hides` (Link) are always False: the engine then does more work in an edit, and gives no wrong module. For the owner: a law, or only a measurement?
   - `Term.is_eq` of `src/Theory/swaps.bend` (with the rewrites) and `Term.same` of the engine are the same function; the engine imports the linker, so the linker cannot use the engine's.
4. **The use in the backend** (above).
5. **The program through which people and agents use the new solver.** Today only test programs do; `src/supersolver.bend` serves the old solver. The first page of a session gives only the word of the core and never searches, so the program must open each session with a page of 0 fuel.

After PR #21:

- **Many new defs in a large book: the slowest real edit** (wanted for PR #21 if the proof is small). 48 real commits through the solver: all 137,419 answers right. With at most 5 new, deleted or moved defs, an edit takes 0.22 of a new run at the median and 0.83 at worst. With 6 or more, 15 of 22 commits are slower than a new run, up to 83 s against 4.4 s (996 new defs). A new def costs about 235 ms in a book of 13.3 MB. From a read of the code, not from a profile: a new or removed name makes all names of the book again, and looks at each term for names with no def (`Names.change` and `Hints.change` of `src/Solver/Core/edit.bend`). The way out: an index for these two. Until then, open the new book when an edit has more than 5 such defs.
- **The worst question for the whole book after an edit:** about 1.3 s on `compile.book`, as much as a first run; the median is 34 ms. It is the first question that needs small books for many defs (524 here); the same edit again takes 140 ms. In a trial, one shared set of what is read for each group of 64 defs gave 1,000 ms, and a few more defs to check again. It needs a proof that the set of a def is in the set of its group.
- **Two agents that search at the same time from one saved state.** Only one session can go on with it.
- **An edit drops the paid work of all agents,** also of those that did not read the changed def. What was found stays (`Law.Keeps`). Measured on the program for people and agents: a search that needs 2,235 units was still unknown after 24,200, with one edit after each slice. In work: an edit keeps the turns and the paid checks of each question that does not rest on the changed def, with a law (`Law.Counts`).
- **Laws of the user as rewrites, what the first version leaves out.** It is in progress for PR #21 and swaps only in a checked compile. (1) A program with a swap has no fast edits: the server compiles both programs fresh. The Engine must keep its parts for two books, and Link must join two sets of pieces with moved numbers. (2) A program that asks for answers (a session) compiles as today; about 800 to 1,200 lines more, by a guess. (3) None of the 30 test programs has a law that makes it faster, so the gain is for new laws, or for laws that the solver finds. (4) The first try keeps its memory when it fails, up to 1 GB, so on a host that limits the total, the second try has less.
- **All agents share one version of the book.** Two agents that try different changes at the same time disturb each other.

**Edits: the step that a swarm needs most** (2026-12-25). On `compile.book` (3,206 defs) a new run reads the book in 1,153 ms, checks all defs in 753 ms, and the one def that changed in 1 ms. Two ways to pay only for the last part:

- **Small books (chosen; its laws are proven, `Law.Small` and `Law.Stands`).** For a changed def, a new small core gets only that def and what its check needs. A 1 there holds in each book that has the same types and the same bodies that were read, whoever asked and whenever. A def that was checked with only the types of the others keeps its 1 when their bodies change. The core does not change. Measured with a script on 200 random edits, each with all that rests on the changed def: 2.7 ms at the median, 24 ms at 90%, 1,035 ms at worst, against 915, 1,185 and 1,490 ms for a new run; about 1 def is asked where 44 rest on the change; each letter that was compared was the same. To do: use it in the solver; the first check of each def in this form costs 6 to 13 s for the whole book, once, and must cost less; and the worst edits. A def is never skipped because the core's list of read bodies (command `R`) does not name the changed one: `Nat.mul` rests on `Nat.add` for its fast rule, and `R` does not say so. In work: the proof that a `1` rests only on the read bodies, with that addition (about 1,300 to 1,600 lines, no change of the core). Then the solver may skip by that list. The first real edit, a commit of this repository with 4 changed bodies and 92 new defs, took 74 ms against 2,713 ms for a new run.
- **A core that stays,** and gets the new versions of defs under fresh names. A prototype: a random edit, with all that rests on it, takes 20 ms at the median against 915 ms; the def alone 1.3 against 38 ms; the 55 most used defs 546 against 986 ms. Each letter that was compared was the same. It needs a change of the core and about 1,100 to 1,800 lines of proof (an estimate). `Core.text` needs more than to drop the test of `whole`: `Rule.put` leaves an old fast rule, so after a new `Nat.add`, `Nat.mul` would keep the rule that needs the old one, and a wrong 1 is possible; `St.frozen` starts the stamps at 2 again, so old entries of the memo tables would count as new; and the stack is gone after the first question.

**The core in Bend, in numbers** (2026-12-25, `src/Solver/Core/`, from before the four fixes above). It reads the text of `bend -o` and finds all 36,069 defs of our own book. On 22,630 damaged defs of four books, the kernel, the trial and this core gave the same verdict each time. The lists of what each check read have as many entries as those of the trial, on the four small books.

Times with the reading of the text, one thread but where it says 4 cores, in a cloud container whose speed varies by up to a half:

| Book: the defs of | Defs | Kernel | The trial | The core in Bend |
| --- | --- | --- | --- | --- |
| `Compiler/Names`, and what they use | 117 | 1.1 s | 0.07 s | 0.3 s |
| `Compiler/Emit`, and what they use | 323 | 1.2 s | 0.12 s | 0.4 s |
| `Compiler/Runtime/proofs/arr_get`, and what they use | 712 | 1.3 s | 0.3 s | 0.8 s |
| `Incremental`, and what they use | 7,462 | 11.3 s | 2.5 s | 6 to 9 s |
| Our own book, 4 cores | 36,069 | 48 and 55 s | not measured | 41 s |
| Our own book, 1 core | 36,069 | not measured | 16 s | 103 s |

- **Of the 41 s, 18 s is one core that reads the text,** and about 2 s copies its store to the others. From a snapshot of the store that was read, the check takes 20 to 23 s on 4 cores.
- **It takes 4 to 5 times the time of the trial, for about as many steps.** The factor is much the same for small and large defs, so no few defs cause it. Three changes of the core gave no gain that shows above the noise: fewer words to copy at each step, a read of a row without its size, and short names without the table of names. Node ran the module no faster than Bun. So the cost is probably in the code that our compiler makes, which is not proven; points 2 and 3 of "What is left of item 1" are about that code. One part is known since: the loops over arrays, see "Being fixed now" above.
- **Not explained:** in one run on 4 cores, one worker took 89 s and the others 20 s, with right verdicts. 15 later runs did not show it.

**What the check needs, learned from the old solver.** It gave no answer, or ran out of memory, on books that the new core finds whole:

- **Lazy first.** It reduced each argument before a call, so a type with the number 1073741824 in it counted to that number.
- **Write out only what a type uses.** A match in the middle of a body wrote the values of all variables in scope into the type, again at each such match.
- **Compare as the two sides stand, with no small limit, before any def unfolds.** The kernel does the same.

**How to measure a change of the compiler:**

- **To build a changed compiler** without the proofs: `src/Compiler/tests/compile.bend` is the compiler as a program. Make its book with `bend -o` and `book.ts`, as the top of `src/Solver/Store/bench/trial.ts` says for the trial. With `src/Compiler/tests/host.ts`, `src/main.wasm` compiles that book, and the result compiles it again. This second module then compiles the trial's book.
- **Measure both modules the same way,** in the same minute, the least of five runs.
- **The phases after the open are too short** for this method: `trial.bend` needs an input for more edits, and you may change it for that.
- **Full proof, about 10 minutes and 8 GB:** `FRESH=1 bun src/selfhost.ts WORK`. It also builds `src/main.wasm`.

**Why items 5 to 10 are in this order:** 5 needs the solver and the front end; 6 needs 5; 7 needs 6; 8 needs 2. Items 9 and 10 come last because the goal at the top of this file needs all the others first.

**Why the solver is proven before the front end** (the owner, 2026-12-24): it does not wait for a parser, since `bend -o` already writes the text that it checks, and our own book is its first user. When its `found` is proven, a change of our source no longer needs the verdict each time. README 1.5 names the verdict, and only the owner changes that.

### 1.1 The shared store: layout first

Today the backend's server and the solver each keep one book, each in its own form, and the
server takes one command at a time. The rest of the solver and the server rest on this. It needs flat memory (item 1) to be fast, also for its rows.

**What the layout must fix.** Measured, on different books and commits:

- A list of bytes takes 16 bytes of memory for each byte.
- The solver holds 217 MiB for a book of 3.7 MB. Its live data is 19.6 MiB.
- Names: about 16% of a compile, and 29% of the time to keep a book in the solver.
- A lookup in the solver's table: about two thirds of its time is cache misses.
- The collector: 11 to 28% of a check or of a compile.
- Frames of waiting calls: 44 to 52% of all words that a compile allocates.

**What the design decides, in this order:**

1. **The layout:** where the bytes of a def, a term, a name and a list of reads lie, and which of them one pass reads together.
2. **Names as numbers, once for all parts.** Parser, solver and backend each hash names today.
3. **Retrieval:** how a def is found from its content. A hash only finds it: compare the def itself on a match, since a law cannot assume that two defs never have one hash.
4. **The index and the cache**, last.
5. **Several cores:** one WASM instance has one thread and at most 4 GiB.

**What holds for any layout:**

- **A book is what the files say now.** It is a table from names to defs. Agents own no book.
- **Many books share equal defs.** Two entry files, two worktrees, or a candidate that the solver tries, are different books. An equal def that rests on equal defs is parsed, checked and optimized once. The folder that a file lies in must not make two equal defs different (the law "up to one renaming", section 4).
- **Each kept answer names what it read.** One record gives what to ask again, and why.
- **The laws to state:** `Law.Keeps` and `Law.Reads` (section 4). Not "the answer of a fresh server": that is too strong, since a server that has learned may answer `found` where a fresh one says `unknown`.
- **Fixed by the frozen statements:** the server's command type `Cmd`. New commands need a second type, and new laws are added beside the old ones.

**The design, accepted by the owner on 2026-12-23.** Two stores exist. `src/Solver/Store/` follows this design for many books; only its trial uses it (`bench/`). The new core has its own, `src/Solver/Core/store.bend`: flat rows, for one book, and proven. One shared store for all parts does not exist yet.

1. **Each different term is stored once,** as four 32-bit numbers: a head (kind, quantity, and one more than its greatest loose variable, 0 when closed) and three parts. Two terms are equal when their numbers are. A finder from content to number compares the four numbers on a match.
2. **Each name is one number,** for defs and labels, in all parts. A term names a def by its name's number, not by its place, so that books can share it.
3. **A def is a row** (name, type, body, opaque), stored once too. **A book is a light table** from names to defs, with the place of each def, and a mark when a name has more than one def. This table is a tree that books share, not a flat array, so an edit copies one path of it. Only the rows of the store lie in arrays, and the store alone owns those. A second worktree costs the defs that differ.
4. **Each kept answer lists what it read:** the type of a name, the body of a name, or which of two defs comes first. It counts in each book where those are the same.
5. **Temporary values** lie past a mark, and go all at once after each question.
6. **The type of a node,** for the front end, is a column beside the terms. It needs no law: the solver checks what the front end writes.
7. **A tactic** gets the store, a goal and fuel, and proposes a world, a counterexample, or nothing. Only the proven checker makes a proposal count. Each feature of the synth is a tactic, and the body that it finds is the witness of `found`.
8. **An edit** puts a def at a place, or removes one. Today's edit cannot remove a def, and puts a new one last, where a def before it cannot call it live. A book has an index of its defs by place, so that an edit does not walk the book.

**Measured on this repository's own kernel book** (105 MB of text, 20,838 defs): 19.3 million terms, 2.0 million different ones; without labels and tuples, which are mostly literals, 6.4 and 1.9 million. That is about 32 MB of terms and 16 MB for the finder. Two versions of the book had 99.2% of their defs equal.

### 1.2 Flat memory in the backend

Arrays of plain numbers, and of rows of them, are flat. Texts are not yet: point 3 of "What is left of item 1".

### 1.3 The server and its root

- **A server has a root folder**, and serves each file below it. The root can be a repository or a whole workspace: a book comes from file contents, so the root changes no answer.
- **A call finds the nearest running server** whose root holds the file. If there is none, it starts one at the root of the repository, or at the folder that the caller names.
- **Scale sets the limit.** A backend session of 11,690 defs holds 673 MiB, and 4 GiB ends at about 70,000 small defs (estimate). A large workspace needs several instances, or the layout of 1.1.
- **An answer names the contents that it is for**, since another agent can save a file meanwhile.
- **A call never takes longer than its sender allows.** One slow call does not hold the others.
- **A server that starts again** restores its saved memory (9 to 20 ms on two books).
- **Different versions of `bend3`** do not share a server.

### 1.4 The front end

- **It has two jobs.** Parse: text to a tree. Elaborate: that tree to the kernel's form, with datatypes as pairs and tags, matches as the kernel's matches, and a copy of each template.
- **It needs a checker inside it.** To elaborate, it must know the type of each node. `bend -o` takes them from Bend's JS check. Ours takes them from the solver, so that one check serves both. This is why the solver comes first.
- **Not tried yet:** Bend's types and the kernel's types have different forms. Test a few hard cases before item 3 starts, since a bad result changes the solver's shape.
- **Today's Bend2 syntax first.** The syntax of section 5 comes after. A tree with no syntax in it, between the two jobs, keeps the second job as it is.
- **Two syntaxes over one tree** (planned with the owner, 2026-12-25; the parser is the likely next work after PR #21):
  - **The shape:** each syntax has a parser and a printer of its own. All give one shared tree with no syntax in it, and names, imports, types and the book come from that tree, once. The file extension picks the parser. A file may import a file of the other syntax.
  - **The rule:** a syntax changes only how something is written, never what can be said. So each feature of the language gets a form in both.
  - **The laws to state first** (not agreed yet): what a printer writes, its parser reads back as the same tree; so a file that is converted gives the same book.
  - **The tree keeps comments and layout,** or a conversion loses them.
  - **The order:** design the tree and its laws for several syntaxes, then build one: today's Bend2, since all our source can test it against `bend -o`. The second one comes later and changes nothing after the tree.
  - **The cost:** two parsers, two printers and their proofs, and two sets of messages, format rules and docs. One syntax for each project keeps a swarm from mixing them.
  - [ ] Decide what the second syntax is: section 5, or the one with braces at its end.
- **It keeps the place of each def and term in the source**, for traces and messages.
- **It writes a comparison for a literal pattern.** A match on `32n` costs the square of the literal today. `bend -o` does not do this, and need not: the two books must only mean the same.
- **"Means the same", as far as we can** (the owner, 2026-12-23). `bend -o` is not trusted, so an equal text is a test and not the goal:
  - **Code that runs:** when one of the two gives a result, the other gives the same one, each with enough steps. When one never ends, the other never ends. Not every program ends: the kernel shows it only for the live part of a def that it accepts, and the front end also gets code that nobody has checked.
  - **Types and laws:** they do not run, so results say nothing about them, and a changed law would be a different claim. They are to be the same text as from `bend -o`, or equal by the kernel's conversion.
  - **The test:** compare each def with the one of `bend -o`. Equal text needs no look. Each other difference is one that we chose, with a reason why it means the same, and a proof for each kind of change where we can. All else is a fault.
- **Its law is open:** the kernel has no source syntax, so a law can speak of our chosen changes, but not of the source text.

### 1.5 Speed of compiled programs: the order

By the gain that was measured, each on small programs:

1. **A filter, a map and a fold in a row as one loop:** 16 times. No design yet. Then SIMD on the loop, over numbers that lie packed in an array: a `U32` sum fits four to a WASM instruction. A sum of 32-bit numbers into 64 bits fits four too, when the low and the high halves are summed apart and a bound on the count says that no lane overflows. `lfglabs-dev/lean-native` (MIT) does both on this same shape, in a prototype. The bound is a fact that the solver can give.
2. **Loops with known arguments:** 1.8 to 9.6 times. A prototype exists.
3. **Threads, SIMD and the GPU.** Not measured.

Before the first of them: points 1, 2 and 4 of "What is left of item 1".

### 1.6 The end-to-end law

Two laws, approved by the owner on 2026-12-24. The exact text is in `src/Solver/Laws.lean`. They are proven for a proposed form of the bytes ("The PR that finishes it"), and not frozen yet.

> **A def** (`found_def_statement`). If the compiled solver replies `found` for some names of a book, with bodies for its holes, then for each of these names some part of the filled book that holds it is `WellTyped` and `Live` in the kernel.

> **The whole book** (`found_book_statement`). If it replies `found` for the whole book, then the filled book has no name twice, and is `WellTyped` and `Live`.

With no holes, the filled book is the book itself. "No name twice" is there because the kernel's check asks for it, and `WellTyped` and `Live` do not say it.

**The same two laws in Bend, for the new core** (`src/Solver/Core/laws.bend`: `Law.Def` and `Law.Book`, proven in `proofs/laws.bend`). The core gets the book as the bytes that the compiler reads, so what is checked is what is compiled. After any commands, each def that it answers `1` for is typed in the book, live, and the first of its name; and when each def has a `1`, from any number of sessions, so is the whole book. The statements do not change to make a proof easier.

**The bytes of a question and of an answer are still open** (`Protocol` in the file; `src/Solver/Protocol.lean` proposes them). The owner sees them before the laws are frozen: two different questions must never have the same bytes, and neither must two answers.

**An implication, and not an equality** (2026-12-24). `WellTyped` and `Live` are what the kernel's own soundness theorem gives when `Book.check` accepts a book, so the solver promises the same as the verdict. The kernel also refuses when its fuel ends, and there a better solver may answer `found`. That the solver answers `found` for each def that the verdict accepts is a test on our own book, and no law.

**For the day when the solver takes the kernel's place:** our Lean theorems start from `Book.check B = .ok ()`, but use it nearly only through `book_check`, for `WellTyped` and `Live`. So state them from these two, beside the frozen ones, which then follow. `adequate` of `bendtt.lean`, used once (`src/Joining/Proved.lean`), needs a version of our own. Give the solver the whole book, and not the one of `prune`, which drops the laws that `main` never reaches.

The law speaks of a question with the tag `obey`. A `none` needs the second law (`counter_has_no_proof`), which is in doubt.

### 1.7 The solver: its shape, and how to judge it

Agreed on 2026-12-23. The new core has a part of it: each term is stored once, so equal terms have equal numbers, and a check with open holes counts for each way to fill them. The rest is not built.

**Never do the same work twice.** The typing rules are about 5% of a check in the last profile of the old solver; most of the rest is lookups, the collector, names and loading. So:

1. **One check for each shape.** An answer counts for each def and book where all that it read is the same up to one renaming of names and labels. What it did not read does not matter. The labels `Q0`, `Q1` and `Q2` keep their names, and the order of defs is a read. By reading, the rules of the kernel only ask if two names are equal; this is not proven.
2. **One check for each different term,** not for each def. The hard point: a term with loose variables also depends on their types.
3. **An equality that was shown is kept,** with what it read.
4. **Compare in batches:** two terms are equal when their numbers are, so one pass over flat arrays drops most pairs.

**The synth is one lazy tree.** A node is a body with holes, and stands for each way to fill them: a chunk of any size. It is an ordinary term of the store, so equal nodes are stored once.

- **Down** fills a hole. **Up** is anti-unification: many bodies give one general body.
- **Run the body with its holes.** When a test fails before it reaches a hole, the whole chunk is dead. When it stops at a hole, split that hole next.
- **A guess gives the order; only a fact cuts.** A guess (such as "this chunk is sorted") may delay a chunk, but never drop it. Otherwise a `none` could be false.
- **One failure cuts many candidates.** With each hole as its own small def, `Law.Reads` makes a failure count for each candidate that agrees on what it read.
- **Domain extraction before the search:** put variables for the details that a goal does not seem to need, try to refute the general goal at a low cost, then solve it once for many defs.
- **Symbolic first, enumeration last,** and the fuel is shared so that no method starves another.
- The optimizer may use the same tree later, and keep the cheapest of the equal bodies.

**The yardstick.** The old solver stays in the tree until the new one wins on both:

- **Speed:** the old and the new one answer the same questions on the same book, from a fresh start and after an edit. The new one must win on all five test books, against the old one and the JS checker. Judge it after item 1 of the queue.
- **Synth:** hide each proven body of `src` and search for it again. The new one must find all that `tools/bend-synth` and today's synth find, and more, in less time.

### 1.8 The command

**Decided on 2026-12-23:**

- **Each call is incremental.** There is no separate one-time compile.
- **The server never changes a file.** A body that was found is printed.
- **A program that is not proven is refused.** `--allow-unproven` writes the module all the same, and the reply still lists what is not proven.
- **All work has fuel,** the synth too: assume agents that try things by brute force.
- **An import and a file name are URLs** (section 5). The command line takes them in item 6. Imports in a file change only with the syntax of section 5, which is not in the queue: item 3 reads today's imports. On the command line, `./foo.bend` is short for `file:./foo.bend`.

**Proposed, not decided:** `foo.bend:name` for one def; `--fill` for the holes; `--out app.wasm`; `--try` for many candidate bodies in one call; `--why`; `--fuel N`; equal questions at the same time are answered once; replies are short and end with the next step.

---

## 2. Todos

No order here, except where a line says so. An item enters the queue when the owner says so.

### Solver

- [ ] **The final table of times** of the new core against the kernel, on a quiet machine.
- [ ] **Defs of one shape:** do not check a near copy again. It needs a sound key: one renaming of all that the two defs rest on.
- [ ] **The old solver refuses a let whose variable shows in a type**, where the theory types it. Look if the new core does.
- [ ] **A failed check keeps its reads**, so that it is a user of each def that it unfolded.
- [ ] **Compiled answers in the check,** which only the old solver has: decide what the trace shows for a law that ran compiled, and state the law of the host's bytes (README 1.6).
- [ ] **A proven replay of a counterexample**, so that a `none` is a fact.
- [ ] **Search:** a memo of goals; rounds until nothing changes or the work ends; tests that cut a candidate; rewrites under a binder; a goal made more general when an induction is stuck; the suggestion to put `+` on an argument.
- [ ] **Learn from a session:** general code by anti-unification and erasure.
- [ ] **A checker that reasons about floats.** No new rules and no axioms: write the operations of `F32` in Bend, on its 32 bits, as IEEE 754 defines them. Then the kernel and the solver can prove facts of them, and today they cannot, since `bend -o` gives each one the body 0. The compiler puts the machine's instruction in their place, with a proof that both give the same bits (WASM may choose the bits of a NaN). Then the solver gets ranges and rounding errors, each answer still by the kernel's rules. After the proof of the solver.
- [ ] **The Lean verdict as an option**, shown beside the solver's answer with the reason when they differ.
- [ ] **Each solver checks the next one.** The check must also see that the next solver proves the same frozen law. It needs a step in `README.md`, which only the owner writes.
- [ ] **Delete `tools/solver-dev/`** when its content has a proper place.

### Solver: notes on the synth and the search

Kept word for word. None of this is built, except where `src/Solver/Terms/synth.bend` says so. One point was found too strong later: the law on "a fresh start" (1.1 says why).

The owner's points of 2026-12-23 on the synthesizer: a partial suggestion is a big lever; what the session learns is to make the next search cheaper, with general code found by anti-unification and erasure (a general sorter inside a network module); and one principle for each facet: work in rounds until nothing changes or the fuel ends, and say which of the two it was. One structure for many defs at once, in each facet and in the backend's optimizer: a tree whose nodes each hold a summary of their chunk (a hash, the union of the reads, what the tests decide), so that a question that the summary answers skips the chunk; the grouping of the source (file, module) is the first guess of a chunk, and the parser is to keep it as data beside the flat book. A law to add to the three: the answers after an edit are the answers that a fresh start on the edited book gives. The synthesizer needs no law of its own, since the check accepts each body that counts.

Not written yet: the hole as an open def of the instance with the body as the witness of `found`; the work limit as an argument of the caller, and rounds; a memo of goals; a refutation on small inputs before the search, which also gives a counterexample for a false law; tests that cut a candidate; the suggestion to put `+` on an argument when the refused body needs it; rewrites under a binder and at parts that show only in a full normal form; a goal made more general when the induction is stuck.

What a survey of program synthesis found (the numbers are the authors' claims; nothing was run). SupGen's public parts (its author's small evaluator and notes; no paper and no source were found) show that the idea does not need interaction nets: a lazy tree of candidates with holes, where a choice is made only when a test needs it, and a test that fails before it reaches a hole cuts each way to complete the candidate. Canonical gives the discipline for the search by types: normal terms only, a hole refined to a head applied to new holes, the most constrained hole first, and deepening on a budget. To carry over from `tools/bend-synth`: goals keyed by a bounded normal form, the index of lemmas by the head of their conclusion, the refutation on small inputs before a search, and "out of fuel is no refutation". For general code inside domain code: a hash of the shape of a def, with each name that it reads as a slot, finds near copies in one lookup, and first-order anti-unification of the defs of one shape gives the general def. Rattle (an Anthropic research preview, by the survey's reading) adds one idea that fits: the agent gives the list of lemmas for a search, and a search that worked prints a cheap call that replays it.

What a survey of Bend's own repository found for the checker (the numbers are the authors' claims): compare the arguments of two calls of one def before the unfold, with a limit; remember the pairs already compared in one conversion, with a fast lookup; a cache for each def by what its check read, which Bend merged, and which is the supersolver's log of reads; do not reduce a bound value that is used once. Not to copy: the JS checker accepts eta and the kernel does not (the supersolver gives eta as a hint with a suggested fix, by the owner's decision); a conversion that keeps state changed a later verdict; two spines of different length compared as equal in a draft.

### Server

- [ ] **Many tried changes in one call**, each in its own book.
- [ ] **Run a def inside the server**, for small tests.
- [ ] **Tell what an edit touches.**
- [ ] **Write the protocol down**, with one host for it. The rules for a host are in `handover/engine.md`. The end state has no TypeScript.
- [ ] **Measure what one tried change costs** from end to end.

### Backend: the speed of compiled programs

Each `handover/` note that a task names is on the branch `backend-handover`. That branch was not on the remote on 2026-12-25: ask the owner for it.

The owner's words:

> The idea is this becomes a general purpose language for heavy games

> Obviously a game writer will write bend and benefit from the incremental compiler but a final compiled game is just runtime

> the goal is as close as possible to c both in parallel and sequential

A compiled game is its module alone, with the runtime that the module holds. What counts for it is the speed of the module's code, its pauses and its memory. How the game was compiled does not count for it.

The measure is C of both kinds, by the owner's word: the C that the untrusted compiler writes, and C that a person writes. The benchmarks of the untrusted compiler, which the supercompiler is to supersede, are in `bend/bench/runtime/`, in its style: `U32`, `Nat`, trees, strings and arrays. The numbers from here to the list of tasks were measured on 4 cores of a Xeon at 2.1 GHz, those of the module on 2026-12-25 (branch `feature/speedup`), all others after PR #12: the module that `src/main.wasm` makes, in bun 1.4.5, on one thread; the untrusted JS in the same bun; and the untrusted C, which `bend -o` builds with clang 18 and `-O3`. Times are in ms: the least of 3 runs for the module, and medians for the others, of 3 runs for the C and of 3 to 5 for the JS. The file of each benchmark gives a small size and a big size, with the checksum of each. The table shows the call of each line, whose size is between the two. The module, the JS and the C gave the same checksum on each line, and at the small size the module gave the checksum that the file gives.

| Benchmark | Call | Module | Untrusted JS | Untrusted C, 1 thread | Untrusted C, 4 threads |
| --- | --- | --- | --- | --- | --- |
| `tree-radix` | `gen(18n, 0)` | 757 | 1,187 | 1,071 | 291 |
| `queens` | `run(17n, 17, 733)` | 256 | 565 | 157 | 56 |
| `symreg` | `run(15n, 42, 32n, 110n)` | 1,177 | 1,401 | 820 | 246 |
| `tree-bitonic` | `bsort(19n, False{}, 0)` | 1,574 | 8,230 | 987 | 559 |
| `lexer` | `batch(20n, 0)` | 1,714 | 16,142 | 811 | 213 |
| `merkle` | its `main` with `18n` for `22n` | 3,133 | 1,231 | 612 | 151 |
| `mandelbrot` | `rend(14n, 51n)` | 553 | 1,754 | 446 | 132 |
| `gameoflife` | `batch(14n, 0, 32n)` | 15,181 | 11,617 | 1,157 | 208 |
| `kmeans` | `rbatch(6n, 0, 15n)` | 29,240 | 3,432 | 493 | 180 |
| `editdist` | `batch(8n, 0)` | 803 | 2,602 | 53 | 18 |

Against the untrusted C on one thread, the module is 1.4 times faster on `tree-radix`. It is 1.2 to 2.1 times slower on `mandelbrot`, `symreg`, `queens`, `tree-bitonic` and `lexer`, 5 times slower on `merkle`, 13 on `gameoflife`, 15 on `editdist` and 59 on `kmeans`. On 4 threads the untrusted C is 1.8 to 5.6 times faster than on one. The 5.6 is `gameoflife`, and 4 cores cannot give it: the times have that much noise. Against the untrusted JS, the module is faster on 7 benchmarks and slower on `merkle`, `gameoflife` and `kmeans`. Each benchmark also has a C program that a person wrote (`main.c`); none was measured. Seven benchmarks were not tried against the C and the JS: `nbody` and `raytrace`, which use `F32`; `bfs`, `hashmap`, `histogram` and `terrain`, which use arrays, as `editdist` does; and `tree-matmul`. PR #22 has the times of 13 programs against `main`: 1.8 times faster in the geometric mean.

On the programs of `src/Compiler/bench/progs/`, which work on bytes and were measured at the same time, the module is ahead of the untrusted C, on its 4 threads, on 6 of 8: 86 times on `word`, 11 on `sort`, 10 on `text`, 6.8 on `tree`, 1.7 on `deep` and 1.3 on `inc`. `rev` is equal, and on `count` the C is 2.7 times faster. The untrusted compiler does not keep a `Word(8n)` in a machine word, and the backend does.

How it was measured: each benchmark got a `main` of README 1.3 that does not read its input and gives the 4 bytes of the checksum, and the module and the JS were timed as `src/Compiler/bench/bench.ts` times them. For the C, an IO `main` took the time of the call with `IO.now`, in the binary of `bend -o`, run with `+RTS --threads 1 -RTS`, and without, which gives 4 threads. The module's time has the making of its instance in it; the C's time is the call alone, in whole ms. The scripts are not in the tree and not in `handover/`: write them again from this paragraph.

- [ ] **Measure the C that a person wrote:** the `main.c` of each benchmark, at the sizes of the table.
- [ ] **Calls on the machine's stack: not now.** Measured on 2026-12-25 in a form that keeps the frames in memory for the collector, and uses the machine's stack only to come back from a call. The compiler: 3% slower in bun, 1% faster in node. `queens`: 24% and 7% slower. `fib`: 19% slower in bun, 28% faster in node. Modules 16% larger. The full version, with no frames in memory, was only written by hand (2.4 to 2.6 times on recursion in V8, 1.4 to 1.6 in JavaScriptCore). It needs a collector that finds pointers without those frames.
- [ ] **Loops with known arguments,** then the decision on a tiered JIT. Prototype, against the tree of PR #12: an interpreter 9.6 times, an expression tree 6.9, an automaton 2.9, a table 2.8, names 1.8. A program that gains takes up to 3 times as long to compile. Ten proof files pass; the others are open. (`handover/known.md`)
- [ ] **The longest pause** is one full collection. Each module has the collector that the backend has. The only number is from the backend in a session: one collection moves 5.5 million words, in the most expensive edit of a book of 11,690 defs. No time is known for a module. No design yet.
- [ ] **Floats and SIMD.** A program with `F32` compiles, and gives wrong numbers with no warning. `bend -o` writes each operation of `F32` that Base leaves to the machine (`F32.add`, `F32.mul`, `U32.to_f32` and others) as an opaque def whose body is 0, and the backend does what the book says. So `raytrace` at its small size gives 0, where the right checksum is 402971, and `nbody` gives a wrong one too. The backend does not refuse such a program (the owner, 2026-12-25). Until floats work, the benchmarks leave both out (`src/Compiler/bench/real.ts`).
- More ideas for the speed of a module are under "Tentative": loops that build a list in order.

### Backend: native code, threads and the GPU

The owner moved this step up from the end of the plan. It belongs to the speed of compiled programs: a module has one thread and no GPU. Its place is point 3 of 1.5. The text of the step is from before PR #12 and keeps the words of its time.

- **Step 9 (100% Proven Composite Native + GPU Backend — Zero Unproven Targets):**
  - **Formalized GPU (`src/Spirv/` + `src/Ptx/`):** formalize pure data-parallel subsets of **SPIR-V** (universal GPU target across Vulkan / Metal / DX12 / WebGPU — NVIDIA, AMD, Intel, Apple Silicon) and **PTX** (NVIDIA's CUDA ISA, backed by NVIDIA Research's formal PTX memory model, for direct CUDA execution with zero Vulkan translation) in Bend2 (disjoint buffers indexed by invocation/thread ID, zero locks/races — much smaller than `src/Wasm/`) and prove the same 4 `README.md` 2.5 laws for `on simt(gpu):` kernels. Large buffers stay GPU-resident behind opaque `GpuBuf` handles across `Do` turns to avoid copy overhead.
  - **Formalized Native CPU (`src/X86/`):** adapt an **x86-64** formal subset from `anthropics/rattle`'s Apache-2.0 `x86-model/` (avoiding any unproven C compiler in the trust chain), delivering real OS threads (`fork_join(cpu)`), native SIMD, and direct zero-copy DMA submission into Vulkan/SPIR-V alongside the already-proven Wasm 3.0 host target.

### Backend: the first compile

The aim: 10 to 100 times faster. Today a first compile takes about 0.5 to 0.6 s for each MB of book, on one core: 1.6 to 1.9 s for the backend's own book of 3.2 MB, and 5.2 to 6.2 s in a session for a book of 11,690 defs. The profile is flat: the collector takes about a fifth, comparing and hashing names about 16%, and loading the book 13 to 26%. The ideas below that are measured give about 3 to 6 times together, on 4 to 8 cores. That is less than the aim. The rest must come from ideas that nobody has measured, in this list or not.

- [ ] **Profile a first compile** by phase and by def, on three books: the backend's own, a book of about 1,000 defs, and one of 10,000. Pick by the numbers.
- [ ] **Start from a saved session.** The idea: a host keeps a saved session for each project, restores it, and sends only the defs that differ. A restore took 0.09 s for the backend's own book, where its first compile took 2.1 to 2.4 s. `src/Session/host.ts` can save and restore a session; what is left is to keep one for each project. The laws allow any requests before a compile, so this needs no new law. That a restored session goes on as before is tested, not proven.
- [ ] **A store of what the optimizer made, by content,** that can ship with the standard library. A first compile of known defs is then a lookup.
- [ ] **One book on several cores.** Most of a first compile is work on one def at a time; two measurements put that share at 81% and at about half. Estimate: 2 to 3.4 times.
- [ ] **Names as numbers.** Not a large gain in the backend alone: all work on names is 10.9% of a compile, 27% of an edit and 28% of what the solver keeps (counts of instructions, 2026-12-25). The best prototype, short names made from the hash, saves 10.5% of a compile and up to 24% of an edit, but its module differs, and its proof must say that no meaning depends on a name. The number must come from the name itself and not from the order in which names arrive, because of `incremental_equals_fresh`. Do it once for all parts, with the store (1.1).
- [ ] **An edit compares all functions of the runtime again** (`Homes.patches`, `Parts.same` in `src/Compiler/Link/impl.bend`), and they never change: 6.6% of a small edit.
- [ ] **Update in place** the backend's own tables.
- [ ] **The backend's own tables as flat memory,** and **a reader that makes no cell for each byte of input** (a twin that is proven equal to the pinned reader). SIMD has nothing to work on until text is flat.
- [ ] **Specialize the backend's own loops** for their known arguments (see "Loops with known arguments").
- [ ] **Cheap code first, optimized code later.** This needs a new law, which the owner must approve. Fuel 0 is not that cheap code: it costs more than twice what fuel 1 costs.
- [ ] **Two small defs that cost 111 KB of code:** `Ctor.sort.u32` and `Pack.u32` match on the literal `32n`. With a comparison: module -3.3%, the backend's own compile -2.5%. (`handover/literal.md`)

### Backend: other tasks with a decision or a design

- [ ] **Scale: the memory of a session after an edit that makes nearly all sides again.** A session of 11,690 defs holds 673 MiB after its first compile, and 1,009 MiB after two such edits. A WASM memory never gets smaller, and it ends at 4 GiB: by a straight line that is about 70,000 small defs after a first compile, and about 47,000 after such edits. The second collector patch (`b42a1d4`: the old space may grow by half before its next large collection) gives 152 MiB of the rise. It saves about 7% of the time of each of those edits, which is 0.6 s of the 15.3 s that the 200 edits take, and nothing that shows elsewhere (one run each). The other 184 MiB come without it; where they come from is not known. Take the rule out or put a limit on it, and find the rest. A saved session has 558 MiB with the rule and 481 without. The owner kept the patch in PR #12 and put this task next; the queue is newer.
- [ ] **Lists of bytes.** Paused, with a prototype and a part of its proofs: one word holds 1 to 3 bytes, and the end of the list or the address of the word with the rest. A byte takes 2.7 bytes of memory where it took 16. The prototype against the tree without it, in ms: `rev` 295 to 94, `sort` 332 to 196, `deep` 163 to 86, `inc` 158 to 82, `tree` 742 to 598; the compiler about 5% faster, which is about the noise, and its module 9% larger. Cells of 7 bytes and a link were the first design. An address and a count over shared blocks is ruled out by a counterexample: either the memory law becomes false, or a collection writes more than it reserved.
- [ ] **The binary's book in the order of the names.** The owner said yes. Then `src/main.wasm` depends on the backend's code alone, and a change of proofs never changes it. That holds as long as `src/main.bend` imports `Compiler/impl.bend` first, because Bend numbers the copies of a def as it meets them. The fingerprint of `prune_gives` changes. (`handover/prune.md`)
- [ ] **Scale: an edit of a def that nearly all others use** makes them all again: 7,688 sides and 5.4 to 8.7 s in a book of 11,690 defs, which is as long as its first compile. No law covers it, because the group is touched.
- [ ] **Edits.** A median edit takes 2 to 11 ms, and 95 of 100 edits take at most 0.11 s. The optimizer on the one edited def is about half of a median edit, and names 13 to 15%. To measure edits: `bun src/Compiler/bench/edits.ts COMPILER.wasm`, where `COMPILER.wasm` is a binary of the backend (`src/main.wasm` when it is left out); compile each server with the backend of its own tree; give the sum of the edits beside the median; use more than 20 different defs. (`handover/edits.md`, `handover/engine.md`)

### Backend: what it needs from the parser and the solver

- [ ] **When Std replaces Base, move what the backend knows of Base.** The backend finds 87 functions of Base by name, compares their bodies exactly, and gives machine instructions for them. It keeps numbers in a machine word when their constructors have the names of Base's number types. A def that does not match is compiled as ordinary code: right, but slow (one U32 division takes 267,492 instructions in place of 17), with no failure that shows it. So point the table at Std's functions, and prove again the lemmas of those whose body is different in Std. The text of Step 8a above asks for no names of the library in the backend; what was built uses the name only to find a def, and the exact body to accept it. (`handover/prims.md`)
- [ ] **Facts on types for the backend.** The backend reads a def's term and drops its type, and its proven law `no_wrong_result` holds for each book that it compiles, also one that is not well typed: so the backend must not assume what only a typed and live book has. With the supersolver's facts it could.
  - **What a fact lets the backend and the optimizer do.** A value that is proven to have one owner is updated in place, and freed with no collector. Its quantity 1 does not show that; the kind of its type does (section 6, "The backend: facts and memory"). An argument of quantity 0 is erased: do not pass it or store it. A term of a type is always one of the type's constructors: drop the test for the other cases, and what only a stuck term needs. A value stays in a range: a narrower number (this needs a reasoner on intervals, which does not exist). For the optimizer, a proven fact is a rewrite that it may apply; a fact that is not proven stays a suggestion.
  - **How, with no change to a proven statement.** "In the backend", under "The PR that finishes it".
  - **Measured so far:** only the tests that never decide anything, with an upper limit of 19.7% of the cycles of a compile. A first use, which drops the test whose other branch is "no result", made the compiler's module 11.2% smaller and a compile 2 to 4% faster, inside the noise. Ownership is not measured; the collector took about 12% of a cold check of `proofs_3200` in one profile.
- [ ] **Literal patterns.** A match on a literal such as `32n` becomes one test for each unit, and the cost grows with the square of the literal. A parser should write a comparison.
- The parser and the solver must meet two things of the backend: the book's byte format (README 1.4) and the session's requests. The frozen statements pin both. So work on the parser and the solver need not wait for the backend's tasks, except for item 1 of the queue.

### Standard library, linter and formatter

- **Step 8a (Core — Checker, Refuter–Synthesizer & `std://` Stdlib):**
  - Proven Bend2 type-checker (`bendtt.lean` rules) + 5-domain refuter–synthesizer under `parable`'s Solver Contract (`src/solver_contract/`), wired directly into the live multi-agent session server and feeding typed facts to the optimizer — operating purely on Core `Book` / `DefDelta` with zero surface-syntax coupling.
  - **Generic structural lowering & proof-carrying rewrite rules (zero hardcoded stdlib names):** hardware layouts are driven by *shape*, not stdlib names (0-field enums -> unboxed `i64` tags, 1-ctor structs -> unboxed registers, `List<Word(8n)>` -> packed `ByteSlice` + `v128` SIMD, fixed-width `Word`/`F64` -> native ALU ops), so user types compile as fast as `std://` types. For domain-specific identities (in `std://` *or* user libraries), modules attach **proof-carrying rewrite rules** (GHC `RULES`, backed by a checked Bend2 `{lhs == rhs}` proof + non-worsening check so `enough_memory` holds and a buggy rule can never miscompile).
  - Reasoning runs over the whole loaded `Book` across all loaded URIs (`file://...`, `ws://...`, `mem://...` in-memory buffers), so a single atomic **Patch proposal** (`List<DefDelta>` + checked evidence `New` | `Equivalent` | `Strengthens` | `Subsumed` | `Refuted`) naturally spans multiple modules/files while only targeting **writable** URIs (never read-only/pinned imports). Proposals are never silently applied: the calling agent decides whether to accept or reject code/proof proposals (and can dry-run them in O(1) via persistent-trie session forks without touching disk), while any proposal touching a `law` requires human acceptance.
  - **`std://` standard library namespace** (`std://base`, `std://eval`, `std://https/...`, `std://ws/...`, collections, etc. — all imported with mandatory aliases and uniform capability policies). In particular, **`std://eval` (Proof-Carrying Mobile Code)** exposes the self-hosted proven checker + supercompiler + sandbox as `Std.eval(ExpectedType, fuel, mem_cap, caps, wire_bytes) -> Result<EvalError, ExpectedType>`: untrusted code + proofs sent over the wire (e.g., player/LLM-generated game spells pinned to a server/P2P fairness `law` via `&fn -> FairLaw(fn)`) are (1) verified by the Bend2 kernel against the host's exact pinned law hashes (rejecting `@unsafe`, holes, and unfilled laws before any code compiles), (2) compiled once and cached by content hash, and (3) executed at native/Wasm speed inside strict `fuel`, `mem_cap`, and `Do` capability bounds—with zero external compiler binary needed on clients, servers, or P2P peers.
- **Step 8b (Surface — Custom-Syntax Frontend + Native In-Session Linter/Formatter):**
  - Incremental custom-syntax CST frontend (`parse_opt_fuel` for lowering/decision trees), plugging straight into the `DefDelta` boundary and printing Step 8a `Patch` proposals back into clean surface syntax.
  - Native first-class in-session linting & formatting built directly on that ONE CST + the Step 8a checker/solver (an equivalent, far faster engine built natively into the session—reusing `../bend-lint`'s directive syntax/grouping and `Finished | Pending` query pattern with zero external linter binary or TCP seam, unlocking provably safe `--fix`, plus an optional, toggleable monotone top-level section-order lint rule (project-configured, e.g. `imports` -> `types` -> `laws` -> `defs`, never bolted into the compiler, whose reorder fixes are provably `Equivalent` with zero cache invalidation)).
  - The checker is always the single source of truth, and each lint/format rule declares its cheapest **`Needs` tier**: (0) syntax/formatter only (CST, spans, written names — runs in microseconds even on broken files without waking the checker), (1) decls/call-graph (resolved canonical names & SCC index from `EngineState`), (2) type-aware (`Show`/`Same`/`Normal`/`TypeOf` queries on cached `TypeRef`s), or (3) proof/synth (verifying `Equivalent` fixes or synthesizing compliant patches). Lint rules query checked types/refuter and feed forbidden-construction constraints back into synthesis.
  - Directives follow `../bend-lint`'s exact syntax and grouping: `# bend-lint: expect-<scope> <rule>@<severity> -- <reason>` (pinned severity, unmet = error), `# bend-lint: disable-<scope> <rule> -- <reason> not-expected-because: <why>` (no severity, unused = warning), scopes `file` / `begin`…`end` (LIFO paired grouping) / `next` / `line`, stacked-directive ordering (`rule` -> `severity` -> `keyword`), and unsuppressible `bend-lint/...` meta-findings.

### Backend: more tasks from the branch `backend-handover`

The notes are on that branch, in `handover/`. Read the note before you start a task: it has the design, the traps and the scripts. Shares are of the instructions of a compile of the backend's own book.

**Compiled programs**

- [ ] **A filter, a map and a fold in a row as one loop:** 1,038 instructions for each element against 65 by hand. (`handover/known.md`)
- [ ] **A constant list as data of the module.** It is made again at each use: about 78 instructions and 250 bytes of code for a name of 4 bytes. (`handover/known.md`)
- [ ] **A compile on request before any JIT.** For a value that is known at compile time, no JIT is needed. (`handover/known.md`)
- [ ] **The test "is it ready" by the sign of the word:** -1.3% of a compile. (`handover/todo-long/TODO-long.md`)
- [ ] **"Is it data" and "is it ready" travel with a jump:** at most 1.5%. (`handover/optimizer.md`)
- [ ] **A program that bounds its memory by its types.** (`handover/todo-long/TODO-long.md`)

**The first compile**

- [ ] **Give the host the functions as they are made,** so that the engine makes machine code meanwhile. Not measured. (`handover/todo-long/TODO-long.md`)
- [ ] **Count the nodes of a book while the reader makes them:** -1.9%. (`handover/prims.md`)
- [ ] **Share equal names when the book is read.** By an older estimate, up to 628 M fewer instructions in the collector. (`handover/optimizer.md`)
- [ ] **A writer of objects that writes whole instructions.** Three versions were built, and each was a loss: a new one needs less than about 40 KB of code. (`handover/edits.md`)
- [ ] **`End.code` looks up the called def twice:** about 0.4%. (`handover/optimizer.md`)
- [ ] **Fuel 1, not fuel 0, as the quick tier.** Fuel 0 costs 2.7 times as much. Measure it for the edit of one def first. (`handover/drive.md`)

**Edits**

- [ ] **Keep something smaller than a def.** The optimizer on the one edited def is 47% of a median edit. (`handover/edits.md`)
- [ ] **Do not compare the code of defs that did not change** (`Parts.same`): 40% of one edit. (`handover/edits.md`)
- [ ] **A cheaper move of a function at a page border.** (`handover/edits.md`)

**Scale**

- [ ] **Many values that stay alive in one def:** 400 values take ten times the work of 200. (`handover/drive.md`)
- [ ] **The memory of the engine depends on the book, not on its history.** False today: a deleted name leaves an empty node. (`handover/engine.md`)

**Traceability**

- [ ] **Time and the most memory in what the backend reports.** (`handover/todo-long/TODO-long.md`)
- [ ] **The names of the runtime's functions in a profile:** `Rt.move`, not `rt(10)`. (`handover/runtime.md`)

**Could be proven, and is not.** Each is a new law, so ask first: the optimized program never takes more steps than the plain one; a bound on the words that all collections move together; a bound on the size of the optimized code; each of the 87 machine functions is recognized. (`handover/drive.md`, `handover/runtime.md`, `handover/optimizer.md`, `handover/prims.md`)

**Cleaning**

- [ ] **Delete the defs that nothing names:** 70 in 43 files. (`handover/optimizer.md`)

**Measured, and not worth a second try:** see "Tried" in `handover/drive.md`, `handover/edits.md`, `handover/optimizer.md`, `handover/runtime.md` and `handover/prims.md`. **How to measure an edit or a compile:** the rules are in `handover/edits.md` and the traps of `handover/drive.md`.

### Tentative: measure before any proof

Ideas without a decision. Each needs a measurement, or a second one, before any proof.

- The collector packs byte cells while it copies them: -10.8% of a compile in a prototype. It needs the lists of bytes first. (`handover/runtime.md`)
- An address and a count for a text that no other list shares, as a later form of the lists of bytes. The counterexample above is only against shared blocks. (`handover/bytes/blocks.md`)
- **The sizes of the collector's areas** (`Layout.main` in `src/Compiler/Runtime/impl.bend`). A nursery of 2 MiB with 8 MiB of slack makes a compile 5 to 9% faster in bun and 1% in node, for 17 MiB more memory. A nursery of 4 MiB does the same, and most small programs get 3 to 10% slower. More slack alone gives nothing. The second size of each program was not measured.
- Branch hints: two measurements disagree. `fix` in the code generator: modules 1.0% smaller. (`handover/stack.md`, `handover/emit.md`)
- In the optimizer: a pair of the two parts of one name as that name (-3.1%, the prototype is not exact); the hash of a template computed once (-0.4%); a smaller look for loops (it costs 80 KB of the module); `Body.limit` 20 or 24 (a faster compile, slower code); the hash of the code after a call, which is quadratic only for many equal calls in a row. (`handover/drive.md`, `handover/optimizer.md`)
- Loops that build a list in order, such as map: a loop that fills the tail later could give 3 to 4 times (estimate).
- A search for better choices of the optimizer outside the compile. The laws hold for every log.
- Arithmetic: words of 33 to 64 bits; shifts by constants as one shift. (`handover/prims.md`)
- One copy of functions that are equal: 75 KB in one module that was measured.
- Edits: an undo that keeps the tables from before the last edit; a small module with only the changed functions, which needs a new law. (`handover/engine.md`, `handover/small-module.md`)
- Tools for the trace: a tool over the replay of a log that says in which block a choice was made, where a constant was put in place, and which defs were taken as machine arithmetic. The trace has no times and no memory.
- What could be proven and is not: a bound on time; that each function in the table of machine arithmetic is recognized; that the counts in the reply to `W` are right; that an edit sends only pieces that changed; that a session after `save` and `load` goes on as before.
- The Lean kernel gives 400,000,000 steps to each single comparison. Four defs stand at 283 million; the next is at 70 million. (`handover/kernel.md`)

---

## 3. Decisions of the owner

- **Order:** speed and scale first, then the proofs.
- **A certain answer implies the kernel's theory** (`Book.WellTyped`, `Book.Live`), not its function `Book.check`. Accepted by the owner on 2026-12-23. Consistency was proven again in Lean from these two alone, in a scratch file.
- **Three kinds of output.** A fact (`found`, `none`) is proven. A hint comes with `unknown`. A suggestion is a change that the caller takes or not; a change to a law needs the owner. Only facts go to the backend.
- **The solver never changes the user's code** (the owner, 2026-12-25). It works like a linter: it shows a body, a fix or a hint, and a person or an agent decides. The client writes only to its own cache. A body that the search found is told as "not in your file". For laws as rewrites: the compiler uses `fast` in place of `slow` only where the user said so, and a law alone is no consent. How the user says it is open.
- **`unknown` is always allowed** by the contract, and no law speaks of progress, with one exception planned for our own solver: ownership (section 4, with item 8). Measure the share of questions that get an answer.
- **One solver** checks, refutes, fills and suggests, under one Solver Contract.
- **Two claims:** Proven, and True (no counterexample). Each `none` on True comes with a counterexample that the page lists.
- **What goes past the kernel** (eta) comes as a hint with a fix.
- **A law may rest on README 1.6** for what compiled code gave.
- **Frozen statements** (`src/statements.txt`) may gain lines and never change.
- **No easy form first.** The work of a proof is no reason for a weaker design.
- **No network front before the parser exists.** So the parser comes before `bend3`.
- **Agents write source code** and never speak the server's protocol.
- **Merging is for git and the file system,** not for the server (proposed on 2026-12-23).
- **The second Lean law:** try to prove it for each larger book; if that is false, state it for the kept book.
- **The form of a Lean statement is free** when the meaning is the same and Lean checks it.
- **A partial suggestion is a big lever,** and each search works in rounds until nothing changes or the work ends, and says which of the two it was.

---

## 4. Laws

### To prove

The files have the exact statements. "In a clone" means proven there and not merged yet (2026-12-25).

| Law | Where | It says | State |
| --- | --- | --- | --- |
| `found_def`, `found_book` | `src/Solver/Laws.lean` | `found` is true, for a def and for the whole book (1.6). The ones to freeze. | proven for the proposed bytes; not frozen |
| `counter_has_no_proof` | same file | A counterexample means that no proof exists. **In doubt** for books larger than the kept one: prove it, or state it for the kept book. | open |
| `Law.Meets` | `src/Solver/Core/solver_laws.bend` | The Solver Contract: each verdict of the solver is true. | **proven**, in the book of the verdict (`proven` of `proofs/solver_main.bend`, 2026-12-25) |
| `Law.Answers`, `Law.Reads`, `Law.Bodies`, `Law.Once` | same file | "What is left, in PR #21" (section 1). | as `Law.Meets` |
| `Law.Edit` | same file | A change of a def or of a hole gives the changed book. | as `Law.Meets` |
| `Law.Hints` | same file | An `unknown` has a hint, and each hint is true. No law says how good a hint is, or that a goal can be proven; "gave up" says only that the core stopped at that def. | as `Law.Meets` |
| `Law.Checks` | same file | With no hole: one unit of fuel for each def that the question rests on, and 2048 more, on each of three pages, brings the answer. | as `Law.Meets` |
| `Law.Costs`, `Law.Adds` | same file | The page says the exact price of what comes next; fuel in two parts leaves the news that the same fuel leaves at once. Both got stronger words, since a useless solver met the old ones. | as `Law.Meets` |
| `Law.Takes` | same file | A new session goes on with a search that another one paid in part. Not covered: a change of the book in between, other questions, a first page that is too small, two sessions at once. | as `Law.Meets` |
| `Law.Keeps` | same file | A `found` is kept after changes of defs that it does not rest on, and that the question does not name. | as `Law.Meets` |
| `Law.Keeps`, `Law.Reads` of the shared store | `src/Solver/Store/spec.bend` | Opening or editing a book gives that book, and each book that was open before stays as it was. An answer is true in each book that agrees on what the answer read. | stated; for item 5. To add, with the exact text for the owner to approve first: up to one renaming (1.7) |
| **Our solver must answer on ownership** (not written; with item 8) | Bend2 | When a def is well typed, uses its array once, and has enough fuel for its size, the answer is `found`. A law of our solver alone: the Solver Contract does not change, and there `unknown` stays allowed. | not written |

**Dropped by the owner on 2026-12-23;** `laws2.bend` still has them: `Law.Fill` (the contract's rule on witnesses, in `Law.Meets`, covers it), `Law.Closed` (only a lemma), and `Law.None` (it asks more than the Solver Contract).

**The laws of the old solver** (`src/Solver/laws.bend`, and `Law.Settle` and `Law.Fact` of `laws2.bend`) are proven in part, and the work on them has stopped: the laws of the new core take their place. The heads of the files in `src/Solver/proofs/` and `src/Solver/Terms/proofs/` say what is proven.

The domain is `src/Solver/spec.bend`. `Proven<ds, k>` asks for a set of defs that holds `k`
and in which each def is good: so a def is proven only with each def that it rests on.
`found` means that some world matches the question.

### Proven and frozen

The 15 laws. Their exact texts are in `src/Compiler/spec.bend` (the first eight), `src/Incremental/Engine/spec.bend`, `src/Session/Server/spec.bend` and `src/Compiler/Build/spec.bend`. `src/Session/spec.bend` defines the four properties that the laws for sessions state of the backend.

| Law | It says |
| --- | --- |
| `no_wrong_result` | A result of the compiled program is the result of `Eval`. |
| `no_other_failure` | When `Eval` gives a result, the compiled program gives it, or runs out of memory or of call stack, or the WASM engine refuses the module. |
| `enough_memory` | With the memory that README 3.1 asks, the compiled program gives the result. |
| `in_subset` | The compiled program uses only the part of WASM that the model covers. |
| `no_wrong_trace`, `no_other_failure_in_sessions`, `enough_memory_in_sessions`, `in_subset_in_sessions` | The four above, for a program that works in turns with its host, and for every fuel. |
| `incremental_equals_fresh` | After any edits, the engine's module is the module of a fresh compile. |
| `a_client_has_the_fresh_module` | A client that sees only the bytes of the replies holds that module. |
| `a_module_has_a_last_part` | The last part of a module comes when the client asks often enough. |
| `an_untouched_group_is_not_optimized_again` | A closed group of defs that the edits leave alone is not made again. |
| `the_log_is_the_truth` | A replay of the log gives the same code. |
| `every_function_has_the_right_origin` | Each function of a module belongs to the def and the form that its number says. |
| `the_server_tells_the_log` | The reply to `G` is that log. |

No law speaks of time. The WASM engines and the host are trusted (README 1.6).

---

## 5. The syntax to come

Baseline rule: **assume current Bend2 syntax unless stated differently below.** All custom syntax features desugar cleanly to the proven Core (`DefDelta` + `Step = Halt | Do`) with zero changes to `bendtt.lean`.

1. **URI/URL Paths as Fallible Bidirectional Streams (Universal Security + Explicit Names):**
   - Every import path is a typed URL/URI stream in double quotes (`"file:./math.bend"`, `"mem://..."`, `"https://..."`, `"ws://..."`, `"std://..."` such as `"std://base"`, `"std://eval"`, `"std://https/client.bend"`, etc.), never a bare string.
   - **Files:** `"file:./math.bend"`, with no `//` before a relative path, since a URL reads what follows `//` as the name of a machine. `../` and absolute paths are allowed. Paths are POSIX and case-sensitive on each system: a `\`, or a letter in the wrong case, is an error that shows the right text. Two traps: Windows opens a file in any case, so compare with the real name on disk; and the standard URL parser turns `\` into `/`, so look at the text first.
   - **Import what you want, as in TypeScript:** `import { List, Nat } from "std://base"`, `import { sort as sortFast } from "file:./math.bend"`, `import * as Math from "file:./math.bend"`. No name enters a file unless its import shows it, also for the standard library.
   - **Bidirectional live modules:** an imported module stream (local file, web resource, or WebSocket peer) can push live `DefDelta` updates into the importer session and vice-versa. Inside the pure core, each stream tick lands as an immutable content-hashed revision so proofs, caching, and replay stay 100% deterministic.
   - **Fallible by default:** paths point to external resources that may be unreachable, unauthorized, or version-mismatched; resolution is explicitly fallible (returns structured error/capability state rather than crashing the compiler).
   - **Universal capability security:** because all external URI streams cross the `Do` host boundary, uniform capability policies (allowlists, read/write permissions, hash/lockfile pinning) apply equally to local files, remote URLs, WebSockets, and stdlib.

2. **Order-Independent Definitions & Mutual Module Imports:**
   - Top-level `def`, `type`, and `law` declarations may appear in **any order** in a file or module, and **mutual module imports** (`foo` imports `bar` and `bar` imports `foo`) are allowed whenever the **definition-level** graph is acyclic (or forms a valid terminating SCC). Projects that prefer strict file-level import DAGs can enable an optional `no_import_cycles` lint rule.
   - **Cheap lowering with zero incrementality/traceability penalty:** a linear skeleton pass extracts def names + free refs across all loaded URI streams -> runs per-definition SCC topological sort (the tree has no SCC sort: write one) before checking/lowering.
     - Non-cyclic defs (even across mutually importing modules) reorder automatically to satisfy Bend2's termination order.
     - Mutually recursive SCCs desugar into a single tagged-mode def (or emit a clear cycle diagnostic if non-terminating).
     - Because the engine tracks by name what each def read (not by file or line position), reordering defs or splitting across mutually importing modules triggers **zero extra cache invalidations** and preserves exact origin traces.

3. **Matching on Computed Terms (`match expr:`):**
   - **Non-dependent code:** desugars directly to a local scrutinee binding / immediate lambda (`(scrut => match scrut: ...)(expr)`) with zero kernel changes.
   - **Dependent proofs (`match h : expr:` / auto-generalized `.of`):** desugars into an auto-generated `.of` helper abstracting `scrut` with an equality witness `h: {expr == scrut}`, eliminating manual `.of` boilerplate while remaining 100% inside Bend2's kernel rules.

4. **Explicit Execution & Offload Policies (`on <policy>:` blocks, replacing bare parallel calls and `foo!()`):**
   - Two orthogonal axes: **strategy** (`auto`, `sequential`, `fork_join`, `simd`, `simt`; plus `concurrent` for host-batched `Do` effects) and optional explicit **device** (`(cpu)`, `(gpu)`, extensible; no bare `gpu` without a strategy).
   - **Ordered fallback chains:** e.g. `on simt(gpu) | fork_join(cpu):` tries each strict policy in order and fails loudly at compile time if unsupported; `auto` or `sequential` may only appear as the terminal fallback (never earlier).
   - **Block syntax with zero scope leaking & syntactic branch independence:**
     - Single sequential binding stays plain (`x = f(y)`).
     - Multi-binding parallel assignments require an explicit `on` block (`a, b = on fork_join(cpu):\n  e1\n  e2`), keeping `a, b` in the outer scope while preventing branch 2 from referencing branch 1.
     - Single-binding offload uses the exact same block (`res = on simt(gpu) | fork_join(cpu):\n  pow2(20n)`), visually marking the device boundary.
     - Concurrent external effects use `a, b <- on concurrent:\n  req1\n  req2` (lowering to batched `Do{Batch{...}, k}`), while compute strategies (`fork_join`, `simd`, `simt`) reject external effects at compile time.
   - **Zero proof cost:** all compute policies preserve exact `Eval` semantics (`README.md` 1.2 untouched) and need a seam for work that runs elsewhere, which the tree does not have.

### An alternative: a syntax without indentation, likely better for incrementality

Exploratory alternative for Step 8b: a **TypeScript-like, brace-delimited (`{ ... }`), non-indent syntax** with consistent casing (only types are `PascalCase`; values, fields, functions, and tags are `camelCase`), utility types replacing sigils (`Erased<T>` for `Q0`, `Shared<T>` for `Q2`, default linear `Q1`, `Comptime<T>` for compile-time folding), dependent indexed types (`type Vec<T, n: Nat> = switch (n) { ... }`), dot-call sugar (`x.f(y)` -> `f(x, y)`), `device.strategy([...])` for explicit parallelism, pure fluent proof expressions (`equalIf(...)`), and `law` + TypeScript's `satisfies` (plus intrinsic `Erased<...>` return fields) for proving one or many laws. Eliminates whitespace sensitivity for incremental parsing, error recovery, mechanical formatting, and multi-session AI patching while lowering 1-to-1 to BendTT Core:

```ts
import { List, Nat } from "std://base"

type List<T> =
  | "empty"
  | { tag: "node", head: T, tail: List<T> }

// Dependent indexed type (value inside a type)
type Vec<T, n: Nat> = switch (n) {
  case 0: "empty"
  case k + 1: { tag: "node", head: T, tail: Vec<T, k> }
}

// Default = linear (Q1, guaranteed in-place Perceus reuse)
// Shared<T> = multi-use (Q2)
// Erased<T> = compile-time only, 0 bytes at runtime (Q0: types, ==, bounds, logic, Never)
// Comptime<T> = folded at compile time

const maxMana: Comptime<Nat> = 100

const both = (p: Shared<Nat>): [Nat, Nat] =>
  cpu.forkJoin([pow(p), pow2(p)])

const reverse = <T>(items: List<T>, acc: List<T>): List<T> =>
  switch (items) {
    case "empty": acc
    case { tag: "node", head, tail }: reverse(tail, { tag: "node", head, tail: acc })
  }

// Spec — human-owned laws (erased Q0 automatically)
law reverseTwice = <T>(items: List<T>) =>
  items.reverse("empty").reverse("empty") == items

law preservesLength = <T>(items: List<T>) =>
  items.reverse("empty").length() == items.length()

// Impl — proving ONE law with `satisfies`
const proveReverseTwice = (<T>(items: List<T>) =>
  switch (items) {
    case "empty": equalIf()
    case { tag: "node", head, tail }: equalIf(reverseAppend(tail, { tag: "node", head, tail: "empty" }))
  }
) satisfies reverseTwice

// Impl — proving MULTIPLE laws in one verified bundle
export const reverseProofs = {
  reverseTwice: proveReverseTwice,
  preservesLength: <T>(items: List<T>) => ...,
} satisfies [reverseTwice, preservesLength]

// Mixture — runtime function carrying multiple erased proofs inline (0 runtime cost)
const sort = (items: List<Nat>): {
  result: List<Nat>,
  sorted: Erased<IsSorted<result>>,
  sameItems: Erased<IsPermutation<items, result>>,
} => ...
```

---

## 6. Reference

Read a part when an item needs it.

### Dictionary

Each term has one sense in this file. An entry says what the thing is, and no more.

- **Supercompiler:** the whole system. It takes source code and compiles it, in many sessions.
- **Parser:** the part that reads source code.
- **Supersolver, also called the solver:** one part under the Solver Contract. It checks, refutes, fills and suggests. A check is a call of it with a question that leaves nothing to search.
- **Backend:** the part that takes a book and gives its WASM module. This is what PR #12 built.
- **Book:** the flat list of defs that a file and its imports give.
- **Def:** one named definition of a book.
- **Module:** the WASM that the backend gives for a book.
- **Session:** one run of one Bend program that works in turns with its host and keeps its memory (README 1.3). This is the sense of the laws. It is not an agent, and not a call.
- **Server:** the one running program that answers all calls below its root.
- **Client:** one call of `bend3`, by an agent or a person.
- **Store:** what the server keeps: the defs and their answers, shared by all books.
- **Fact, hint, suggestion:** see section 3.
- **First compile:** the compile of a book that the session has not seen.
- **Edit:** a change of defs in a session, with the compile that follows.
- **Fuel:** a limit on work, given by the caller. For the optimizer: how many defs it may put in place of calls. For the solver: how much it may try before it answers `unknown`.
- **Law:** one of the 15 frozen Bend2 statements that the owner approved. `src/statements.txt` pins 26 names: these 15, and 11 of the Lean side. All other statements are lemmas, also where the source writes `law`.
- **Frozen statements:** the texts of the 15 laws and of the Lean theorems whose fingerprints are in `src/statements.txt`.
- **Untrusted compiler:** the TypeScript compiler of the `bend` submodule, with its JS and C targets.

### What exists: the backend

PR #12 built the backend and deleted the compiler that was in `src/Compiler/` before, with the older of two models of WASM. The model in `src/Wasm/` stays, and the laws speak of it.

- **The backend** (`src/Compiler/`): a reader of the book; an optimizer that runs the code of one def at a time on symbols, puts defs in place of calls under a fuel, and jumps back to a state that it has seen; a code generator; a runtime with a copying collector; a linker.
- **The session server** (`src/server.bend`, `src/Session/Server/`, `src/Incremental/Engine/`): it keeps a book, compiles it, sends the module in parts, and after an edit sends what changed. It tells the log of a def (`G`) and what the last compile made (`W`). `src/Session/host.ts` is one host for it, of several possible; it also saves and restores a session.
- **The binary** `src/main.wasm` is the backend compiled by itself. It was made in two steps: the `src/main.wasm` before it compiled the backend, and the result compiled the backend again. Node and Bun each ran both steps, and their results have the same bytes (`src/selfhost.ts`).
- **The Lean side** (`src/Joining/`): theorems that say what the laws mean for `src/main.wasm` and for the server (`trusted_binary`, `next_binary`, `trusted_server`).

Where PR #12 differs from the decisions below:

- One optimizer for one def at a time, with one fuel and fixed limits. Not two tiers for each group of defs, and no generalization of states.
- A function that calls itself last is a WASM loop; other loops are tail calls. Each call that is not a tail call makes a frame in the heap.
- A copying collector, not reference counts. Cells never change; the elements of flat arrays do.
- Names are lists of bytes in binary tries, by a 32-bit hash. No interned numbers, no SIMD, no wide tries.
- Fuel 0 is no quick tier, and no tiers are swapped while a program runs.
- A module has six exports: `memory`, `alloc`, `run`, `save`, `load`, and since PR #14 `flat`, the memory of arrays.
- The log is the list of the optimizer's choices for a def. It is not a table of events with origins.

Choices that someone may question:

- **No Wasm GC.** In the measurement of Step 5, a heap in linear memory was 2.4 to 8.4 times faster than Wasm GC structs and arrays.
- **The fuel is 1000 and is no lever.** From 300 on, the backend's own module is the same.
- **`save` and `load` are functions, not exported globals.** Exported globals cost 3.5 to 4.1% of the time in Bun.
- **`Name.is_eq` in `src/Shared/shared.bend` stays slow.** The Lean side pins its text, so the backend has a twin that stops at the first difference and is proven equal.
- **A page of function numbers flips at its border.** A border that waits would make the numbers depend on the history of edits, and then a module after edits would differ from a fresh one.
- **The session server never ends with a result.** Its answer to a halt is one last reply.
- **The binary is built in two WASM engines, not in the Lean interpreter.** The interpreter is too slow for the new backend; two engines that give the same bytes stand in its place.

### The old solver: how an answer comes

This part and the two after it speak of the solver in `src/Solver/impl.bend` and `src/Solver/Terms/`. It stays in the tree until the yardstick of 1.7 is met. The new one is in `src/Solver/Core/`.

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
  host in one request, and settles from the answers ("The old solver: compiled code in the check").
- **A fill** looks for a body by the type: λ, split, `{==}`, rewrite with a rule matched to
  the goal (the def itself as the hypothesis of an induction, a variable, a law of the book
  above the def), pair, label, variable. Work is counted, and the caller can give it. A body
  with no hole counts only when the check accepts it. Else the reply is a body with holes
  and each hole's goal as the statement of a lemma, or a body that the check refuses.
- **A refuter** runs before a fill: small values of a law's variables at which its sides
  differ. The reply names them.

The header of `src/supersolver.bend` lists the commands (B keep a book, C ask all, A ask a
range, E edit, R trace, F and G fill, S fill every def).

### The old solver: compiled code in the check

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
the host has that key), and the input. No proven law covers `compute.bend`.

### What the proofs taught

The theory's metatheory is proven in Bend2 (`src/Theory/proofs/`, checked by `bun run bendcheck FILE`): the laws of shift and substitution, the diamond property, confluence, `Conv` as a transitive congruence, and typing under shift, substitution and a change of the context. The core's proofs rest on it.

What the next proofs must respect:

- **A function is used once in Bend2.** A hypothesis that a proof uses many times is a
  template parameter (`~h`) or comes as `Many(n, P)` (as many copies as the fuel). A
  derivation that must be used twice needs a `Data` copy of its relation (`Step` for `Par`
  in `meta_par.bend`, `Run` for `Pars` in `meta_fits.bend`). `TypedD` in
  `typed_data.bend` is the one for `Typed`; there is no way back from `Typed`, so a proof
  builds a `TypedD` and maps it once, at the end.
- **Conversion is sound only for well scoped values.**
- **For a let:** let a scope with a let mean a context plus a substitution of the let's
  value; then `Typed.lett` needs only `typed_shift` and `typed_let`.
- **A generator in `tools/solver-dev/scratchpad/` wrote some of the proof files,** and hand-written parts are
  sometimes only in the repository file. So read a generator before you run it over a file.

### The backend: facts and memory

**How the compiler may change under the frozen statements.** A fingerprint hashes a Lean
statement and each Lean definition that it reaches, never a proof. The Lean laws hold for each
book that the kernel accepts and that has certain defs; those defs are Lean data in
`src/Joining/Generated/`, written by `src/Joining/generate.ts` from the book of
`src/main.bend`. Its `VERSIONS` list is all that is pinned: by full text `Compiler.compile`,
`Bytes.build`, `Bytes.build.of`, `Bytes.are_few`, `Bytes.few.go`, `Own`, the server's `Cmd`,
`Reply`, `Put`, `Live`, with the defs that read and write them (`Cmd.read`, `Reply.put`,
`Choices.put` and others, so `Choice` can have no new case), and each def of `Session/impl`, `Session/spec`,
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

**Ownership of cells, by types (design only).** The owner's prize: a value with one owner is updated in place
and freed with no collector. Finding: "bound at quantity 1" does NOT give one owner
(`src/Solver/impl.bend` passes one table twice to `Table.set`). One owner follows from the
type's KIND: `Type`, not `Data`; and `Table` is `Data`. `Table.put` is 2 to 3% of a cold
check; `Table.at`, 6 to 9%, would need flat arrays. The runtime's inner proofs assume that
cells never change; the proof for this needs types in the simulation, and its cost is not in
sight. It comes with the facts of item 8.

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

### The old solver: speed, and what was learned

One session, cold, keep the book and ask all, against the JS
checker's load and check: `trees_400` about 0.23 s against 1.63 to 1.71 s; `compute_1600`
about 0.47 s against 1.06 to 1.21 s; `proofs_3200` about 1.66 s against 1.62 to 2.23 s;
`defs_12800` about 0.63 s against 0.63 to 0.94 s; `generics_3200` about 0.90 s against 0.78
to 0.90 s. These come from modules of the development loop on a loaded machine.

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

The largest lever that is NOT built: the check of a def of a shape that is checked already
(books with copies, swarms that send near copies). The hard point: two defs have one shape
only under ONE renaming of the defs and labels of all that they rest on. A class for each def
is not enough, and a number for a label by its first place in the def is not enough:
`(.A, ...) : T` and the same def with a label of another copy of `T` would get one key, and
only one of them is typed. The owner warned against fitting the benchmarks; this technique is
general only with a sound key.

### The old solver: edits, saves and searches in numbers

Modules of the development loop. Measure again before a decision rests on one.

- **An edit**, 40 on each book: median 0.08 ms on `defs_12800` (one def asked again) and 0.64 ms on `proofs_3200` (about 6 defs). The slowest took 17 to 66 ms. An edit of the def that 21,168 defs rest on: 0.2 to 0.3 s.
- **Four copies of the program on four cores**, whole time, against the JS checker's load and check: `trees_400` 0.94 to 1.14 s (JS 1.63 to 1.71); `compute_1600` 0.69 s (1.06 to 1.21); `proofs_3200` 1.41 to 1.48 s (1.62 to 2.23); `generics_3200` 0.89 to 0.98 s (0.78 to 0.90); `defs_12800` 0.75 to 0.77 s (0.63 to 0.94). These are from before compiled code in the check.
- **A whole body from the type alone**, at most 200 tries for each def: 12,805 of 25,614 defs of `proofs_3200` in 23 to 28 s; 21,337 of 21,350 of `defs_12800` in 0.18 s; 25,606 of 32,017 of `generics_3200` in 0.63 s. For a def that is a program and not a law, the type says little.
- **Small laws by induction:** the associativity of `add` in 1.0 ms, its commutativity in 4.5 ms. A false law, `not(b) == b`, gives its counterexample in 1.1 ms, as a hint.

### The solver: files

| File | What it has |
| --- | --- |
| `src/solver_contract/` | the contract, copied from `parable`; `proofs/nums.bend` is ours |
| `src/Theory/impl.bend`, `live.bend` | the kernel's relations and live check as Bend types and functions |
| `src/Theory/proofs/` | the metatheory ("What the proofs taught") |
| `src/Solver/spec.bend` | the domain, for both solvers |
| `src/Solver/Core/` | **the new core:** its laws (`laws.bend`, `run_law.bend`, `solver_laws.bend`), its program (`main.bend`), the solver around it (`solver.bend`), the proofs (`proofs/`), and `bench/run.ts`, which runs it on a book |
| `src/Solver/*.lean`, `src/Solver/Sound/` | the laws in Lean (`Laws.lean`), the proposed bytes (`Protocol.lean`), and the proofs (`Verdict.lean` has the last step) |
| `src/Solver/Store/` | the shared store (1.1), which only its trial uses |
| `src/Solver/laws.bend`, `laws2.bend` | from here to `src/supersolver.bend`: the old solver. The solver as a `Contract.Solver`, and the laws as types |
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
| `src/Solver/Terms/proofs/` | the proofs of the files above, in part |
| `src/supersolver.bend` | the session program |
| `src/Solver/scripts/` | `drive.ts`, `shards.ts`, `computehost.ts`, `computeworker.ts`, `book.ts` (a fast writer of a whole book, for development only), `WriteAll.lean` (the same by the reference writer), `Missing.lean` (does our whole book have what the Lean laws ask) |
| `src/Compiler/Facts/` | what the compiler asks our solver about the defs of a program, and the proof of what the answer allows |
| `tools/solver-dev/` | scratch of the last session, for you ("A new machine") |

Proofs rest on the existing defs: a change of what one of them does breaks proofs. Add defs beside them, or change the
def and its proofs together.

### A new machine

```sh
git clone <the repository> && cd bend-bootstrap
git checkout feature/speedup             # until PR #21 is merged, then main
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

### How to build, check and measure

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

**To test a change of the old solver** (this is what caught each wrong
verdict so far): against the module before your change, with the compiled path on and off
(`COMPUTE=0`), the same replies on: each def of the five benchmark books (`C`, all `1`); the
380 edits with right and wrong defs and the laws file (`nbe/diff.sh`, `nbe/laws.sh`); the
one-def edits with 60 false comparisons (`compute3/diff.sh`); the doubled names
(`speed2/two/run.sh`); and the edit of the def that 21,168 defs rest on (`drive.ts ...
B:defs_12800.book C E:edits/hot.bad.book E:edits/hot.same.book E:edits/hot.type.book
E:edits/hot.same.book`). All under `tools/solver-dev/scratchpad/`.

**To measure:** compare two modules in the same minute, the least of five runs
(`speed2/bench.sh`). One other job on the machine moves a number by a tenth.

### Bend2, as this work met it

- `match` takes only parameters and variables of a pattern, in the order of the binders, and
  a parameter cannot be matched after a match on a later one. A computed value goes to a
  helper def.
- No mutual recursion: a def calls only defs above it. A group becomes one def with a type
  of jobs, and a `Nat` of fuel as its first argument.
- A recursive call takes a smaller part of the first argument that shrinks; the check wants
  `Con{sub, rest}` with the same `rest`.
- A variable that is used more than once needs `+`, a pattern variable too. In a λ:
  `x => (+y = x; ...)`. A function is used once ("What the proofs taught"). A pair's last component that is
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

### The owner's words

Quotes, older than the queue. The queue gives the order.

> The first time to compile thing is unacceptable. The next PR must smash this.

> Also, to aim for 10x to 100x

> the multiagent thing; agents will write whatever syntax I come up with, just to be clear. They wont directly interact with the compiler itself

> The supercompiler itself of course will be the thing that takes source code and compiles and whatever at multinsession. I hope thats clear?

> Swarms can be composed of dumb bots who cant reason well hence "more than one failure at a time" and "alien algorithms" and very important a synth/refute as part of the feedback loop which can suggest changes to anything: laws, defs, etc.

> I cant stress this enough: the feedback loop for swarms must be pristine.

> And the solver likely needs to be the fastest most scalable of all components.

> Left alone, the supercompiler should be able to itself fill defs and possibly even complete programs from the laws alone; agents step in when the solver fails at it.

> Whats interesting is linters could provide proven-equal safe changes.

> I would like my own checker to reason about floats; which is the first difference from normal bend i suppose.

### Locked Architectural Decisions, from before PR #12

Old. Its step numbers are those of an older plan, and some facts have changed: a module has six exports today, not three.

These are the plans from before PR #12, word for word. They keep the words of their time: in them "supercompiler" names the optimizer, and "backend" a code generator that no longer exists. "What Exists" above says what PR #12 built of each.

1. **Sessions & Effects (`Step` Protocol):**
   - Pure Bend2 `Eval` (`README 1.2`) stays untouched.
   - Top-level session/effectful programs evaluate to `Step.halt{bytes}` or `Step.do{req, k}` where `k` resumes on response bytes.
   - Host ABI stays 3 exports (`memory`, `alloc`, `run`):
     - `0` = `result` (`Halt`, bytes at `mem[0..8]`, done)
     - `1` = `out_of_memory`
     - `2` = `no_result`
     - `3` = `effect` (`Do`, request bytes at `mem[0..8]`; continuation `k` and heap stay live in memory; host calls `alloc` + `run` with response bytes to resume).
   - Batch programs never return `3` (1-turn special case).
   - Internal effects (`State`, `Trace`, `Fuel`) are pure algebraic handlers fused away by the supercompiler; external effects (`AgentMsg`, `Reply`, `ParallelEval`, `Persist`) cross the boundary via `Do`.

2. **Three Fuels (Strictly Separated):**
   - `checker_fuel`: controls type-checker / Solver Contract effort (decides acceptance; never alters optimization semantics).
   - `parse_opt_fuel`: controls surface-to-core lowering optimization (Step 9; resumable to fixpoint).
   - `compiler_opt_fuel`: controls per-SCC core supercompilation (resumable to fixpoint; `0` = direct unoptimized compilation).

3. **2-Tier Per-SCC Supercompiler (Target-Independent):**
   - **IR:** ANF with Join Points (preserves strict `Q1`/`Q2` and erased `Q0` evaluation order, prevents code blowup on commuting conversions).
   - **Tier 0 (linear, low fuel):** `Q0` erasure, beta-v, known `Mat`/`Prj`/`Rwt`/`Ann`/`Min`, constant folding, single-use `Let` inlining, worker/wrapper unboxing.
   - **Tier 1 (targeted, higher fuel):** Driving (positive constructor/tuple propagation into branches), MSG generalization on whistle, alpha-hashed memoization, and **Sands' strong-improvement guarded folding** (back-edge must consume >= 1 strict `Eval` step eliminated in the residual loop).
   - **Loops:** Tail-recursive folded SCCs lower to structured loops in target-independent CIR (`O(1)` stack on Wasm, Native, and GPU).
   - **Untrusted heuristics, proven rules:** Whistles, generalization, and cost/size budgets are untrusted selectors over a tiny proven-sound atomic rule set + fold tick witness.
   - **Typed fast path (Step 8):** Checker-certified SCCs attach proven non-stuck / `Rwt` / totality facts to unlock tag erasure and stronger drops.

4. **Incrementality, Interleaved Check+Compile, Multi-Agent Sharing, Traceability & Linting:**
   - **Core Delta Boundary:** `DefDelta` (`UpsertDef` / `RemoveDef`), fed either directly by agents/synthesizer/refuter, via linear-time per-def hash diff on `bend -o` books, or streamed per-def from skeleton/lazy parsing (Step 9).
   - **Hash-Consed Arena:** Interned `u32`/`u64` IDs + SIMD structural hashes in persistent 16/32-way radix tries.
   - **Interleaved Per-SCC Check + Compile (Native NbE):** In topological SCC order, check SCC `X` using already-compiled native NbE closures of its dependencies `Y`, then supercompile + codegen `X` so downstream SCCs and agents get native-speed `{==}` normalization, refutation, and driving—without `compiler_opt_fuel` ever altering `checker_fuel` acceptance.
   - **Tiered JIT Supercompilation:** Just-edited/cold defs compile immediately at `compiler_opt_fuel = 0` (microseconds); profile-hot SCCs re-supercompile at higher fuel (Tier 1 driving/folding) and hot-swap into the live function table (proven sound because every tier preserves `Eval`).
   - **Salsa Query Engine:** `parse -> elab -> check -> supercompile(scc, fuel) -> lint(def) -> codegen(target, def) -> link(session)` with early cutoff and exact read sets.
   - **5-Domain Bolted-In Refuter–Synthesizer (Step 8, `parable` Solver Contract):** One shared `CompiledInstance` + shared learned lemmas/cores/normal-form cache + per-agent `Solver.Session` cursors covering: (1) proof `?TODO` holes, (2) data-def/function synthesis with native opaque-hole evaluation, (3) refutation (`none` + minimal `Core`), (4) micro-budget supercompiler side-conditions, and (5) multi-agent shared sketch search.
   - **Custom Type-Aware Tiered Linting & Formatting <-> Synth/Refute Loop (Bidirectional):**
     - Pure Bend2 rules `(Origin, Cst?, CoreDef, TypedFacts?, OptReport?, SolverHandle) -> List<Diagnostic{severity: Info | Warning | Error, rule_id, origin, message, fix: Maybe<DefDelta>}>`, compiled inside the session itself for microsecond execution on every edit.
     - **Linter -> Synth/Refute:** Pluggable lint/format rules can register forbidden constructions or style/complexity constraints directly into the Solver Contract, so synthesis never emits lint-violating candidates and lint auto-fixes can delegate repairs straight to the synthesizer.
     - **Synth/Refute -> Linter:** Lint rules can query checked types, quantities, reachability, and refuter counterexamples directly to emit zero-false-positive diagnostics.
     - Severity config (`Off | Info | Warning | Error`) gates session `Build`/`Commit` at the policy layer without altering `README 2.5` compiler laws.
   - **Traceability & Flamegraphs:** `OriginId` side-table excluded from equality/hashing; logical origin chains in Wasm name sections; lazy deterministic per-SCC rewrite logs; structured profile spans `(agent_id, span_id, parent_span_id, origin_id, kind: Host | Worker | GpuKernel, ticks, alloc_bytes)` exporting flamegraphs and parallel breakdowns.

5. **Multi-Target & Composite Execution Seam:**
   - Per-def `CompiledUnit` (relocatable target code + symbol refs + origin map) decouples incremental caching from target linking.
   - Pure `Offload` seam lets future composite targets (e.g., `Native C + WGSL/SPIR-V/PTX` + tagged fallback) run pure parallel kernels / Solver Contract candidate batches on GPU with compositional `Eval` simulation proofs.
