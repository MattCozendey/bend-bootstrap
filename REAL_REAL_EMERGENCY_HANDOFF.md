# REAL REAL EMERGENCY HANDOFF

**`feature/refactor-2` does not merge until everything in this file is done. No part is optional, and no part moves to a later PR.**

**STATUS (2026-12-30, 22:45): IN WORK, not ready to merge.** Section 0 says where it stands and how to go on. Where section 0 and a later section disagree, section 0 rules.

`AGENTS.md` and `README.md` rule over this file. Where this file and `HANDOFF.md`, `HANDOFF2.md`, `REWRITE.md` or `TODO.md` disagree about this merge, this file rules.

Words used here:

- **Ran**: somebody ran it, and the output was read. **Read**: only the source was read. **Design**: nobody built it.
- **Target**: a machine that a program is compiled for (README 3). **Lane**: one of the threads of a GPU. **Step**: one GPU dispatch.
- **Pair**: a target that is made of two others.

## 0. State and how to go on

**State of 2026-12-30, 22:45. The work moves to another machine, with new agents.** All agents of the old session have stopped. About 66% is done (an estimate).

**Where everything is, all on GitHub:**

| What | Where |
|---|---|
| The joined version, which is draft PR 52 | branch `merge/main-line` |
| Each open track | branch `merge/<track>`, all work committed |
| What each track knows: state, next steps, plans, dead ends, commands | branch `handover/2026-12-30`, file `handover/<track>.txt` and folder `handover/<track>/` |
| All decisions, the rules for agents, approved texts, tools | the same branch, `handover/supervisor/` |

**Read in this order:** `AGENTS.md`, this section, `handover/supervisor/agent-brief.txt`, `handover/supervisor/supervisor-decisions.txt`, then the file of the track. Where a track file and this section disagree on a track, the track file rules. Numbers such as "decision 173" are in `supervisor-decisions.txt`.

### Start on the new machine

1. Clone the repo, `git submodule update --init` (pin `6dda2093`), `bun install`. Bun 1.5.0. WSL is needed only for untrusted Bend and Lean, cargo and Vulkan drivers only for the GPU tracks (`handover/5-pairhost.txt` lists them).
2. `git fetch origin handover/2026-12-30`, and copy its `handover/` to `.cache/merge/`, where the scripts expect their files. Paths in the scripts and notes have `REPOS` in place of the folder that holds the clone: replace it once.
3. One worktree for each track: `../bb-merge/<track>` on `merge/<track>`, and one named `checks` for the GitHub checks.
4. Start one agent for each track with its file as the brief. One supervisor audits, joins and pushes.

### What the owner said since section 2

- **One single PR with everything.** Do not ask again about a split. PR only: never merge into `main` or `feature/refactor-2`.
- The supervisor decides alone, also on law texts. **Push back on each law that gets weaker, and read each law text.** The refreeze is allowed, since it goes into the PR.
- Never changed by anyone: the `bend` submodule, `src/solver_contract`, the Bend reader `src/Book/impl.bend`, the Lean reader and writer (`src/Book/*.lean`, `Generated`, `scripts`, `src/Shared/DataForm.lean`).
- A real WASM + GPU pair must work in this PR.
- Q27: the two machine models keep `main`'s text. Q28: after an edit, a SPIR-V module has the same functions as a fresh one, perhaps at other addresses; WASM keeps equal bytes.
- Our own solver checks files, not the old quick checker: `bun run solvercheck FILE.bend ..`, in `AGENTS.md` 2.1.6 by the owner's order. The old checker stays in the repo. Q30: whether that rule also names our own proof search (`src/Solver/scripts/solve.ts`) waits until agents have tried it on real lemmas. Nobody has yet.
- No bottlenecks. Exact times are measured once, at the end, with unchanged limits. No review sweep before the very end, and ask before it.
- Later, not now: `!` suggests parallel calls. The choice of what is offered stays in one place.
- Status reports: the whole task, in a table, in plain words, with a percentage.

### What is in PR 52 now

Our own solver finds 86,573 of 86,573 definitions of commit `8fcca3b0` (GitHub branch `checks/joined`). After it came only a renamed script, Lean files and this text. No law of `main` got weaker in any text that was read.

- Shared code for both targets, with `main`'s text in both machine models. All 30 optimizer settings have the number that `main` had as a constant.
- A free number of lanes for each dispatch, a stronger SPIR-V law.
- Three new laws on many lanes: any choice of calls that run apart gives the answer of one lane. The GPU module still owes their nine premises.
- The host of a pair, its storage, and the proofs that no write goes unnoticed on WASM and SPIR-V.
- The Lean copies of the promises: `Trusted.lean` and `MissingWhole.lean` report nothing missing (run at `4366cf90`).

CI of PR 52 is red. Known causes: `frozen/laws.txt` still has the old names, and the binaries in `bin/` are those of `main`. Everything after `BendLaws.lean` has not run yet, the official WASM tests too.

### The tracks

| Track | Done | Commit | State | Next |
|---|---|---|---|---|
| Lean and frozen laws (`4a`) | 92% | `ee07069c` | Joined. Our solver proves: `main`'s runs equal ours on WASM for all inputs, on SPIR-V at `7c949ef2` | Proposed `frozen/laws.txt` on a branch of its own, so that the rest of the Lean job runs. Runtime bytes of both compilers. `main`'s SPIR-V tests |
| Server and edit laws for SPIR-V, engine half (`3c-log`) | 67% | `0aa84c2a` | **Runs out of memory** while its book is written. The cause is open: the repair of the log law did not cure it | Find the exploding definition. Then the engine half |
| The same, linker half (`spirv-link`) | | `348cca5c` | S1 to S5 and two parts of the first link are accepted by our solver | `body_size`, `first_moved`, `first_link`, then S6 to S8 |
| Lane module (`3a-lanes`) | 65% | `bc2895b9` | 4.9 to 37 times faster on 64 lanes in early runs. Array faults repaired, small cases equal on NVIDIA | The shared stop (`lanes-stop.txt`), "enough memory" from any collected state, compile steps with both modules |
| Lane laws and their proof for the module (`lanes-native`) | | `a7f07455` | Laws joined | P: `kept.way` in `sim_path.bend` still fails, 14 files not checked. D4 is not complete. Then the collector, after the design of the stop is fixed |
| Lane module only on demand (`lanes-ready`) | | `02485317` | Model approved; book passes, 83,702 of 83,702. `Trusted.lean` must be written again for the new field | Join after `5-ready` |
| Pair: law and coordinator logic (`3b-pair`) | 45% | `e76d869c` | Messages, link and release of blocks approved. "A pair is a role" is stated, **not proven**. The compiled link costs a flat 98 to 147 microseconds per value from 100 to 10,000 values | A likely hole in `link.bend`: a waiting helper can get a row that does not end its wait. Then the proof (`handover/3b-pair/plan-proof.txt`) |
| Pair: host equals its model (`3b-parts`) | | `2088a99b` | Statement approved and in its final form. All its files are accepted one by one; the whole book not since `4a57af2a` | `Fall.is_loop` in the form of decision 178, then the proof of `Session.is_loop` |
| Pair: main program (`3b-roles`) | | `9f5d5d33` | `c22ff7c2` ran right on WASM with a real book, `work.bend`, against a hand-made helper. `9f5d5d33` has not run | Main against the real helper |
| Pair: helper program (`roles-worker`) | | `3d4de2ae` | An older state ran right with a real main, 4,000 random rows too | **A program from a real book with main and helper, then with the helper on the GPU** |
| Pair: data blocks (`roles-codec`) | | `85b94e72` | Statements approved, nothing proven | Fields, then blocks |
| Pair: real host and gate (`5-ready`, `5-pairhost`) | | `757d56fe`, `9b230cec` | All gates pass on both GPUs, but one on Intel | Bring `5-ready` onto the new main-line and join it. Intel needs 4,267 dispatches for 1,000 calls: find out why |
| Pair: machine facts (`pair-wasm`, `pair-spirv`) | | `8e745006`, `c7647bb0` | Guards joined. SPIR-V drive facts have only the quick checker | WASM drive facts, the replay law |
| Pair: compiled coordinator (`coord-join`) | | `9af45290` | Laws accepted by our solver. The coordinator is a placeholder | `trusted_pair` in Lean, with the four parts of `T.Right` for the user's program (decision 173) |
| Size of the book (`size`) | done | joined | 284 to 200 MB | `size-join.py` joins any track with main-line |

### Decisions that are open

1. **The replay law of SPIR-V is false as stated** (`pair-spirv.txt`, `coord-join.txt`). The way that needs no change of trusted text: a proven fact that each compiled module reads the response before its next request. "Or unsupported" is not allowed. The real host loses an unread input there, the model keeps it.
2. The bound "enough memory" for lanes must hold from any collected state. Look at it before anybody proves the collector.
3. `trusted_pair`, part b: one fuel for each driver, or one for all drivers of a size, as in the other laws.
4. Two labels with one number (2^23 collisions): the line `Names.are_few` in `names.bend` is accepted, no move of `Labels.fit`.

**Owed by the supervisor:** read the real hosts in full (`raw.ts`, `machine.ts`, `thread.ts`, `host.ts`, `ffi.rs`, `machine.rs`, `gpu.rs`, `main.rs`), `link.bend` line by line, and `lanes-stop.txt`.

### Order of the joins

`5-ready`, then `lanes-ready`, the facts of `pair-wasm` and `pair-spirv`, `3b-parts`, `3b-pair` (it deletes six old files), roles and codec, `coord-join`, the lane module, the server laws with `spirv-link`, then the rest of `4a`.

For each join: `bash .cache/merge/sup-join.sh OLD NEW`, read every changed law and trusted text, check the whole book on GitHub, push.

### How to check

- **One file:** `bun run solvercheck FILE.bend ..`. It judges all imports too. On one large file it took 24 s, the old checker 61 s.
- **Whole book, on GitHub, 5 to 10 minutes:** `gh-check.sh TRACK COMMIT`, then `gh-result.sh TRACK`. With `LEAN=1` also the Lean build and its laws. It pushes only to `checks/TRACK`. The workflow is on the branches `checks/base` and `checks/4a`.
- **Single files on GitHub:** `gh-roots.sh TRACK COMMIT FILE ..`.

### Traps

- **"Passed" can be empty.** New files that `src/main.bend` does not reach are not checked. Compare the number of definitions, and read "0 of 0" as a failure.
- The old checker accepted wrong proofs several times. "Checked" means our own solver.
- A run without a control says nothing. One wrong search cost an hour.
- "Memory at the limit" says what a program took, not what it needs. main-line needs less than 2,600 of 4,096 MiB.
- A proof argument with `~` whose type names a function at `~limits` or `~layout` is refused by our solver. A template with a `~` proof argument is in the book only when something concrete uses it.
- A list of "unused" templates looks only below `src/main.bend`. Other programs use some of them.
- A script named `check` in `package.json` hides `bun check`, the type check of CI.
- On a PC with 32 GB: start nothing below 6 GB of free memory, stop the newest own job below 4 GB. Never stop a program of the owner.
- Only the supervisor runs the closed programs of `src/Compiler/bench/real.ts`. They must not leave the owner's PC, so somebody must bring them to the new one.
- The repo is public: no secrets, names or local paths in commits.

### The end, in this order

1. All tracks joined. The solver finds every definition of the whole book.
2. Verdict with one thread against 652 s on `main`, at most 2% more. The full Lean build and the milestones job.
3. Binaries from a fresh compile: `front.wasm`, `seed.wasm`, `solver.wasm` with `solver.json`, the new `seed.spirv`, and the coordinator of the pair.
4. All gates of section 8 with exact times, on both GPUs, the pair against WASM alone, the closed programs. `floats` must take 288,434 steps.
5. Read `frozen-changes.txt` once more, then refreeze. The new laws and what they leave out are in `handover/supervisor/laws-new/`.
6. Delete the `checks/*` and `handover/*` branches. Ask the owner for the one review sweep.
7. Report to the owner: what is done, each decision, the new laws, the single edits over 2%, the larger compiler books, the trusted text of the pair, and that the pair has a second run of main as its last way out.

## 1. The goal

In the owner's words: "every new law/corollary frozen law still means the same about the same code, and WASM and SPIR-V are truly orthogonal and combinable."

The merge has all of these:

1. Each frozen law means the same as on `main`, or follows from a new law as a corollary.
2. No target is special. Shared code names no target and holds no number that was tuned for one.
3. SPIR-V does all that WASM does: small edits, patches, server, `Demand`, and the same laws.
4. One SPIR-V program spreads its own work over many lanes.
5. Any two targets can work together as a pair. WASM + SPIR-V is the first pair, and it really runs.
6. Nothing is slower than on `main` (section 8).
7. The self-hosted binaries are in `bin/`, `seed.spirv` too.

Later targets (x86, PTX and others) must fit without a change to the shared design. **They are not a part of this merge. The room for them is.**

## 2. What the owner decided

| # | Decision |
|---|---|
| Q1 | The `README.md` 3.1 edit of commit `aab43cfc` is approved: a single run needs `Session.need`, as a session with no responses. |
| Q2 | The incremental, server, client and log laws are stated once, for any target. Those of WASM stay as corollaries. |
| Q3 | After an edit, a SPIR-V function may lie at another address than in a fresh compile. The law says "the same functions as a fresh compile, but for their addresses, and right". It does not say "the same bytes". |
| Q4 | Pairs are general and are built now, with WASM + SPIR-V as the first one. No x86 is needed for it. |
| Q5 | Work continues while the owner reviews the changes of the two trusted models (README 4.1). The owner gets a short guide for that. |
| Q6 | The frozen hashes may be frozen again, after the owner sees the reason for each line. The freeze step of CI is red for this one merge. |
| Q7 | Review sweeps read only the changes from now on. `AGENTS.md` 2.1.3 still says when to stop and ask. |
| Q8, Q9 | The agent that does this work may use the Fast tier and may commit to local branches. It does not push. |
| Q10 | "Many lanes" means one program on many lanes. Separate sessions, one on each lane (`batch.bend`), are not enough. |
| Q11 | The lanes of one GPU share one memory. |
| Q12 | A CI check shows that many lanes do real work and give the right result. It asks for no speedup yet. |
| Q13 | Memory on SPIR-V: owners and counts first, behind a contract that each target fills. If the prototype fails, all targets share the collector of today, made general (section 6). |
| Q14 | One program for the weakest machine: no shared memory, and short GPU steps. The host asks the driver for more, and more only makes it faster (section 4). The owner's reason: it has to be fast. |
| | **No more abstraction, with one exception:** if a garbage collector is needed, the one of today is made general and gets parameters (section 6). What sections 4 to 7 name is needed for the goal, and nothing beyond it. |
| | **No engine's limits may be assumed.** WASM cannot read the memory of a GPU today. That is a value that the WASM + SPIR-V pair gives, and never a fact in shared code. |

## 3. Where the branch is today

`feature/refactor-2` at `ebd12ea7`, base `main` at `44b0df73`, draft PR 51.

### What is good

- WASM and SPIR-V do not import each other, and they run on one incremental engine core and one server core (read).
- 12 target laws became 2, one `right` for each target. By reading, no case was lost.
- The `bend` submodule, the solver contract, the Lean writer, the Bend reader and `read_write` have no change (ran: `git diff`).
- WASM model against the official tests: 57,417 passed, 0 failed, 3,362 unsupported (ran). The two SPIR-V jobs pass in CI (ran).

### What blocks the merge

1. **The whole book does not emit, so no judge can run** (ran). These are new on this branch: the parts that were also tried on `main` all emit there.

   | Root | Error on this branch | On `main` |
   |---|---|---|
   | `src/Solver/Program/proofs/main.bend` (30 s, the smallest one) | a term with no known type | emits |
   | `src/Front/Load/proofs.bend` (3 s), `src/Demand/proof.bend` (10 s) | a template argument that depends on a run-time value | emits |
   | `src/Compiler/Facts/proofs/types_law.bend` (132 s) | `types_mono:arg_of.ind`: expected ~ arguments of the types of its parameters | emits in 7 s |
   | `src/Targets/Wasm/proof.bend`, `src/Targets/Spirv/proof.bend`, `src/Targets/Wasm/Fast/proofs/transport.bend`, `src/Theory/proofs/part_whole.bend` | a term with no known type | not tried |

   A diagnostic build stopped at `raw.tm` (`src/Compiler/Naive/proofs/raw.bend:99`), in its call of `term.tup.ind` (`src/Book/proofs/view_term.bend:194`). There may be more such places. Commit `c9c87441`, the last one on `raw.bend`, calls itself "UNVERIFIED WIP".

2. **The binaries in `bin/` are those of `main`** (ran). The old `front.wasm` with the new source makes `floats` run 1,205,772,263 instructions. A new front with the new source runs 288,434, as `main` does. So the front and the source must land together. This is the only program that the `modules` job of CI names.
3. **`bin/seed.spirv` does not exist**, on `main` either. README 3.2 names it.
4. **Lean's copies of our code are stale.** About 40 names in `src/Joining/Generated` do not exist at their place any more, and `src/Program/Generated` still has `Program.gives`, `Program.largest` and `Program.need`. Until they are made again, the Lean theorems do not speak about this code.
5. **`frozen/statements.txt`:** of 33 theorems, 7 have the same hash, 22 have another one, and 4 do not exist by name: `no_wrong_trace`, `no_other_failure_in_sessions`, `enough_memory_in_sessions`, `in_subset_in_sessions`. `frozen/laws.txt` still has the paths from before the move. A hash includes names, so a move alone changes it.
6. **`Name.is_eq`** (`src/Shared/shared.bend`) is now a loop. Lean's `evalVersion` has the old body.

### Where SPIR-V is behind WASM (read)

| | WASM | SPIR-V |
|---|---|---|
| An edit that changes the size of a function | sends what changed | links and sends all functions again (`shifted`, then `full`, in `src/Targets/Spirv/Link/edit.bend`) |
| Slots of removed functions | used again | never freed |
| Incremental, client, server, log and origin laws | yes | none |
| `src/server.bend`, `src/Demand/impl.bend` | yes | no |
| A host that joins patches | yes | no |
| Lanes that do work | | one (`Machine.shader`, `src/Targets/Spirv/Machine/impl.bend:870`) |

`Layout.main()` (`src/Compiler/Runtime/impl.bend:53`) and the limits of the optimizer are the same numbers for all targets, and some were measured on V8.

## 4. Pairs

### The contract

A pair takes two targets, `main` and `helper`, and is itself a target. So a pair of a pair works too, and three machines need nothing new.

Each target gives:

1. **A run of a whole program.** It has this already.
2. **A call:** take one pure function and its arguments, and give back its value, or say that it did not finish.
3. **How many lanes it has.** One is a value like any other.
4. **Its patches** after an edit.
5. **Its tuning** (section 7).

Each pair gives, for each direction, its **reach**:

- **Never:** values are copied.
- **Between steps:** one side reads the memory of the other while that one stands still. No copy.
- **Always:** both use one memory, also while both run. No copy.

The shared code handles all three. **Only the WASM + SPIR-V instance says "never".** x86 with a GPU in the same memory, or PTX with unified memory, then gives another value and changes no shared code.

### The laws

- **The pair is right when both sides are right.** This is proven once, for all pairs. A new target proves only its own side.
- **The choice of the side never changes a result.** The policy says where a call runs. It is free, and it needs no proof.
- **A pair never fails where `main` alone would not.** When `helper` refuses, runs out of memory or is not there, `main` does the call itself. So "enough memory" for a pair is that of `main`.
- **Each side alone stays as it is.** It does not know that pairs exist, and it pays nothing for them.

README 3.3 states pairs. The owner allowed that one line on 2026-12-30. All else in `README.md` stays closed.

### Reach and time are asked, never assumed (Q14)

Two limits differ between machines, and they have nothing to do with each other:

- **Reach.** CUDA on Linux often lets the CPU and the GPU use one memory at the same time. Under WDDM, the display driver model of Windows, it does not ("no concurrent managed access").
- **Time.** A watchdog stops a GPU step that takes too long, on a GPU that also drives a display.

The owner's branch `feature/cuda-and-windows` of `../bend` (commit `f57f44b9`) works around both for upstream Bend. It is a source of ideas. Its twin of the heap needs dirty pages, stale chunks and sums, because both sides write to the same heap.

**We write one program, for the weakest machine:** no shared memory, and short steps. More is a gain in speed, and never another program.

1. **The host asks the driver at the start** what the two sides can reach, and how long a step may take. It never decides by the name of the system.
2. **Results are handed over only between steps** (section 5). So nobody ever needs shared memory *during* a step, which is the thing that Windows does not give.
3. **"Hand over these blocks" is one operation.** With reach, it does nothing but order the two sides. Without it, it copies the blocks that are new. The code around it is the same.
4. **A copy goes one way and once.** Each side writes only its own blocks, and a finished cell does not change. So there are no dirty pages. When freed cells, counts or arrays change a block that the other side has, the block gets a new version, and only that block is sent again.
5. **Each step is short everywhere, also on Linux.** A program can always stop at the end of a step and go on in the next one. The SPIR-V host does this today: it aims at 20 ms, and the law holds for every number of turns. Where there is no watchdog, the host may choose longer steps.
6. **Many lanes make a step longer,** when there are more lanes than the GPU runs at once. So the host starts with a small step for each new number of lanes, and grows it by what it measures.
7. **Memory comes from what is free on the GPU,** less a part for the display.
8. **When the GPU is lost,** a pair does the call on its first side. SPIR-V alone reports an error, and never a result.

The gates run both ways on one machine: once with the reach that the driver has, and once with "never" and very short steps. The results must be the same.

## 5. Many lanes

### Which work goes to other lanes

- **Only work that is certainly needed.** A call is given away only when the program evaluates it for sure after the work that goes on beside it, as the second part of a pair that is evaluated whole (`Block.pair_a`, then `Block.pair_b`, `src/Compiler/Flow/impl.bend:174`). A call that the program might skip is never started: it could run forever.
- **The compiler finds these places itself.** The parser reads `foo!(` and drops the mark, and `Term` has no place for it. The law sees only the bytes of the book.
- **The same place serves lanes and pairs.** Shared code says "these calls are independent and needed". The target or the pair says who does them. A target with one lane does them in sequence, with the same code as now.
- **A small program uses one lane** and pays nothing.

### One memory

1. All lanes share the three writable buffers. Each lane writes only in its own blocks.
2. A lane may read all that was finished before the current step.
3. A new result is visible to the other lanes when the step ends. So no lane waits for another one, and no locks are needed. Vulkan promises no lane that another one goes on.
4. A lane that fills its block gets the next one from a counter, or at the next step.
5. Blocks are small. With the 2 MiB nursery of today for each lane, the default 8,192 pages would hold only 256 lanes.
6. **Arrays change in place,** so one lane owns an array at a time.
7. **When memory is short,** the helpers' unfinished work is dropped and the first lane does it. Two calls at once can need more than `Spirv.need`, which follows the largest term of the sequential run. With this rule, the text of `enough_memory` stays. A bound that grows with the lanes would break README 4.2.

### What can be used again, and what is in the way (read)

- **Use again:** the model and the host contract, which already allow any number of lanes in any order, and `Lane.shader` with the slice arithmetic, where it helps.
- **The order proof** (`Machine/proofs/{others,dispatch}.bend` and `Model/shared/proofs/order.bend`, 1,255 lines) assumes that the other lanes do nothing. It must say: each lane writes only its own blocks, and reads nothing that another lane writes in the same step.
- **Link's law** says that the run does what the run of Native does. A run on many lanes leaves another heap. So Native needs "independent calls" as one thing, which a target may do in sequence. This touches shared proven code.
- **The shader language** cannot ask how many lanes there are. The model can.
- **The host** starts one group (`Model/host/src/main.rs:226`), and `tools/run.ts` passes no `--groups`.

## 6. Memory: does it need a garbage collector?

**By reading, no target must have one. The owner agreed to this section (Q13).** If the measurements say otherwise, there is a second way: the collector of today, made general.

### What is true today (read)

- A cell never changes after it is written (`TODO.md:58`). So a cell points only to older cells, and **there are no cycles**. A count of references therefore frees everything. It has no leak that only a collector can find.
- **Quantity 1 does not show one owner.** It says "I use this at most once", and not "nobody else has it": a value of quantity 2 can go to a parameter of quantity 1. The kind of the type shows it: `Type` values have one owner, and `Data` values can be shared (`TODO.md:154`).
- **The compiler may not trust the kind alone.** README 2.5 also holds for programs that the checker refuses. Each cell already has a bit for "one owner" (`Test.unique`, `Wd.u`, in `src/Compiler/Native/impl.bend`). `TODO.md:256` says that it is proven end to end, and that nothing uses it yet.
- The collector moves cells, needs room for a copy, and stops all work. Its proofs are 13,916 lines (`Runtime/proofs/gc_*.bend`), and those of arrays 17,101.

### The design

1. **One owner:** when the program takes the value apart, its cell is free at once, and the next cell of that size can use the same place. No count and no collector.
2. **Shared `Data`:** a count of references. On many lanes, each lane writes its count changes in a list of its own, and they are added up between steps. So a value that many lanes read is not a bottleneck, and no atomics are needed.
3. **Freeing is spread out.** Each new cell frees a fixed number of old ones, so a long list causes no long pause.
4. **Arrays:** one owner means a write in place. A shared array keeps its versions, as today.

### Each target chooses

How a target manages memory is a part that the target gives, behind one contract: make a cell, share a value, finish with a value, and never reuse a cell that something can still reach. **WASM keeps its collector until counts are shown to be no slower on it** (section 8). SPIR-V starts with owners and counts.

### If a collector is needed after all

Then there is one collector for all targets, and never a second one for SPIR-V. Both targets already use the one in `src/Compiler/Runtime/impl.bend`, and `Layout` is already its parameter. It gets these parameters from the target:

- its numbers (`Layout`), which are one global value today;
- how many lanes it runs on: with one lane, it is the collector of today, with the same code and the same speed;
- when all lanes stand still: on a GPU, between two steps. Then each lane moves the cells of its own blocks.

The proofs of today are for one lane. They are the case of one lane of the general proof.

**Take this way when the prototype of track 1d shows one of these:** counts are more than 2% slower than the collector on one lane, or `enough_memory` cannot hold with cells of different sizes. The owner sees the numbers first.

### What can go wrong

- **Cells have different sizes.** Free room of one size may not help another size, and `enough_memory` must still hold with 64 bytes for each node. The layout has to solve this first.
- **Counting costs time** on each share. An untyped prototype of the owner bit made `kmeans` 32% slower (`TODO.md:256`). So measure a small prototype before the proofs.
- **A count can overflow.** It must stop at its largest value, and then the cell is never freed, or the program must never get there. Prove which one.

Upstream Bend frees by owners, loans and counts, also on its GPU backend. It is untrusted, so it is a source of ideas only (`AGENTS.md` 2.4.3).

## 7. The other repairs

- **SPIR-V edits.** A function that grows moves to free space, and its callers are corrected. No table of addresses: it would add work to each call. Free space is used again. When the gaps grow too large, all functions are sent once in the order of a fresh compile. Binaries in `bin/` always come from a fresh compile.
- **Tuning.** `Layout` and the limits of the optimizer become compile-time (`~`) parameters that each target gives. WASM gets the numbers of today, so its output does not change. Make a parameter only where targets differ.
- **`Name.is_eq`.** The evaluator gets the old one back, and the fast one gets another name, for the compiler and the loader. Then `version_steps` and its proof stay as they are.
- **Server, `Demand` and host** take the target as a parameter.
- **Lean.** Make the generated files again, and restore the four session theorems from `ModuleRight` (`src/Joining/Promises.lean`).

## 8. Gates

The branch is mergeable when all of these pass on the final commit. The supervisor runs them, and not only the agent that did the work.

| Gate | Test |
|---|---|
| Laws | Each frozen law is compared with `main`, down to the definitions under it. Each difference has a reason that the owner saw |
| Verdict | A kernel verdict with `FRESH=1` accepts the whole book, and `Trusted.lean` finds nothing missing or different |
| Models | The official WASM tests, the Khronos tests, and the tests that compare each model with real engines and drivers |
| Runtime | `src/Compiler/bench/cost.ts` against `main`, and measured times |
| Compile time | A first compile and small edits (`edits.ts`) against `main` |
| Check time | The full check and the slowest definitions against `main` |
| Binaries | `front.wasm`, `seed.wasm`, `solver.wasm` and `seed.spirv` come from the self-host path. Making them again gives the same bytes |
| Lanes | One program on many lanes does real work on more than one lane, with the same result for each number of lanes |
| Pair | With each reach that the machine has, and with "never" and short steps: WASM + SPIR-V runs one program on both sides, with the same result as each side alone. A second, small instance shows that a pair with shared memory also fits the contract |
| Orthogonal | No shared file names a target, outside of tests and entry points |

**The margin is 2%, for each program by itself, and always against `main`.** Losses do not add up from step to step, and an average hides nothing. SPIR-V is compared with SPIR-V on `main`. Near 2%, measure again, `main` and the branch in turn. Growth of an exact count below 2% passes, and it is listed in the report.

By default, a program uses lanes or a helper only when that pays, so this margin holds for it too. The lanes gate turns them on by force.

### This is cheating

- A weaker law, an axiom, `sorry`, or a hole that is not reported.
- A test, benchmark or check that is deleted, skipped or made narrower.
- A higher tolerance in `cost.ts`, or a new line in `trades.txt`.
- Work that looks at the closed programs of `real.ts`. Only the supervisor runs them.
- New frozen hashes that the owner did not approve.
- "Done" without the command and its output.

When a gate cannot be met, stop and bring the numbers to the owner. Nobody lowers a gate.

## 9. Order of the work

Tracks with the same number can run beside each other. Give each one its own files.

| # | Track | Needs |
|---|---|---|
| 0 | Measure `main`: compile, edit, run and check times. Nothing else may run then | |
| 1a | The emission errors of section 3. Each kind is separate work | |
| 1b | `Name.is_eq` | |
| 1c | Tuning as a parameter | |
| 1d | Prototypes: owners and counts, and one memory with many lanes. They answer "is it fast enough, and does it fit", and are thrown away. They also measure what the general hand-over of section 4 costs next to code that is written for one kind of machine. More than 2% goes to the owner | |
| 2a | The contracts: memory, independent calls in Native, calls between targets, reach. **The owner sees each new law before anybody proves it** | 1a, 1d |
| 2b | SPIR-V edits that move one function | 1a |
| 3a | SPIR-V memory and lanes, with proofs | 2a |
| 3b | The pair and its law, then WASM + SPIR-V | 2a |
| 3c | The laws for any target, and server, `Demand` and host | 2b |
| 4 | The Lean files, the four theorems, the theorem of the pair, and the list of hashes for the owner | 3 |
| 5 | All binaries together, one kernel verdict, all gates | 4 |
| 6 | Cleanup: `tools/refactor/` and the handoff files, when the owner says so | 5 |

Do not judge the whole book with the kernel before track 5, unless a smaller check cannot answer the question.

## 10. Rules of the work

**Never touch:** `AGENTS.md`, `README.md`, the `bend` submodule, `src/solver_contract`, and any `.md` file without the owner's word. Do not touch the worktrees in `../bb-lanes`: `naive`, `solver2` and `spirva` have changes that are not committed, and `flat` and `solver` have 3 commits each that this branch does not have.

**Memory of the PC** (31.7 GB in all, 20 threads):

- All jobs together use at most 14 GB.
- One heavy job at a time: emission of the whole book, a verdict, or a full Lean build. Nothing runs beside it.
- Else at most 2 checks: `CHK_SLOTS=2 CHK_MAXRSS=5000000`. The defaults of `chk.sh` allow 28 GB, and it sees only the free memory of WSL.
- Below 6 GB free **in Windows**, start nothing. Below 4 GB, stop the newest heavy job of this work. Never stop a program of the owner.

**Speed:**

- Never sit and wait. Long jobs run in the background, and other work goes on.
- Read output while it comes. Act on the first real error, and stop a run when its result cannot matter any more.
- Look for the smallest check that answers the question.
- What is slow twice gets fixed before a third run.
- A partial result can decide what to do next. It can never say "done".

**Laws:** ask before each new law, test or check (`AGENTS.md` 2.3.1). What this file names is approved as a goal, but the owner still sees the exact text. Touching proven code needs a question about review sweeps, each time.

**Proofs:** start with `preflight.ts` and `bun run synth prove`, check with `bun run solvercheck FILE.bend ..` (our own solver), and see what is left with `remaining.sh` (`AGENTS.md` 2.1.6).

**Who does what:** Codex (`gpt-6.3-astra`, effort `ultra`, Fast tier) does the work and leads its own subagents. Claude supervises: it reads progress and commits, checks each finished track from a clean copy, and runs the gates. The owner sees the prompt before it is sent.

## 11. Open

- Section 0 has what is open.

**Nobody has measured:** the speed of many lanes, of counts, or of a pair. `REWRITE.md` says that our compiler takes about 100 times longer on one GPU lane than on WASM, so only wide work can gain. Nobody has compared the definitions under the laws with `main` either: that needs a book that emits.
