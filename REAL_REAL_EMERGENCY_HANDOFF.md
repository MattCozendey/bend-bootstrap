# REAL REAL EMERGENCY HANDOFF

**`feature/refactor-2` does not merge until everything in this file is done. No part is optional, and no part moves to a later PR.**

**STATUS (2026-12-31, 21:15 UTC): IN WORK, not ready to merge.** Section 0 says where it stands and how to go on. Where section 0 and a later section disagree, section 0 rules.

`AGENTS.md` and `README.md` rule over this file. Where this file and `HANDOFF.md`, `HANDOFF2.md`, `REWRITE.md` or `TODO.md` disagree about this merge, this file rules.

Words used here:

- **Ran**: somebody ran it, and the output was read. **Read**: only the source was read. **Design**: nobody built it.
- **Target**: a machine that a program is compiled for (README 3). **Lane**: one of the threads of a GPU. **Step**: one GPU dispatch.
- **Pair**: a target that is made of two others.

## 0. State and how to go on

**State of 2026-12-31, 21:20 UTC.** The main session updates this section with every push.

### In one minute

- **The goal:** one PR, number 53, from `claude/pensive-turing-ksfraf` into `main`. It must have the shared code of WASM and SPIR-V, the pair WASM + GPU, and the many lanes of the GPU, all proven.
- **In the PR and checked:** everything but the lanes. Our solver finds 178,399 of 178,399 definitions.
- **Not in the PR:** the lanes. Their code is finished and runs. Their proof is not finished: the last theorem, `right`, is proven from a list of laws, and some of those laws are open (table below).
- **The work left, in order:** 1) prove the open laws on the common version `wip/lanesbase`; 2) join all branches into one book and let our solver find every definition; 3) the last steps (kernel, Lean, binaries, gates, refreeze, clean-up, review), which nobody has started.
- **CI is red and that is expected** until the last steps. Do not repair CI before.

### Go on here

1. Read `AGENTS.md`, then this section. Then on the branch `wip/orchestrator`, folder `handover/orchestrator/`: `how.txt` (commands), `base.txt` (what is in the common version, and which lemmas are there for everybody), the end of `final-report-notes.txt` (the last decisions).
2. **If the sessions still exist** (Claude app, tag `pr-52`): the limit stopped them. The 5-hour limit comes back at about 00:10 UTC, the weekly one on 2027-01-01 at 19:00 UTC. Then send each one: "go on with `handover/STATE.txt`". The main one is "MAIN CHAT". Whoever is done gets closed; about 20 are enough.
3. **If they are gone:** start one session for each row of the table of open laws, with the branch of that row. Its first task: read `handover/STATE.txt` on that branch (goal, done, open, next three steps, traps, commands). `cloud-brief.txt` in the notes is the brief that each one got.
4. Work first on what the first complete kind of turn needs (`joins`), then on `Turns.law`. These two decide when the PR is done.
5. Only a version in which our solver finds every definition goes to `claude/pensive-turing-ksfraf` and to `merge/main-line`. Every push there updates this section.

### Where everything is, all on GitHub

| What | Where |
|---|---|
| The checked version, which is PR 53 (51 and 52 are closed) | `claude/pensive-turing-ksfraf`; `merge/main-line` is kept equal |
| **The common version of the lanes:** the finished rules and the final GPU code | `wip/lanesbase`, now `5e49954b7` |
| Each open track, with its `handover/STATE.txt`. **Look at its first line:** a merge can bring in the file of another track. The right ones are collected in the notes, folder `states/` | `wip/<track>` |
| All tracks joined, not accepted | `wip/codec` (last round `9d713624b`, before the common version; the next round is on it) |
| The link that everybody uses | `wip/workroom` `f3f7823c6`. It builds whole; it is not judged as a whole yet. Do not take `6f51692f7` of `wip/linkgo` alone: that does not build |
| Notes, decisions, changed laws, tools | `wip/orchestrator`, folder `handover/orchestrator/` |
| Cures that make proofs cheap for the kernel, for the end | `wip/engine` `a32210af2` and `wip/kernel2` |
| The random runs of the lanes, with a reader that checks the rules after each step | `wip/random`, folder `handover/random/` |
| Old, not needed | `merge/<track>`, `checks/*`, `handover/2026-12-30` |

### What the owner said

- **One single PR with everything, the lanes too.** PR only: never merge into `main` or `feature/refactor-2`.
- The main session decides alone, also on law texts, and asks nothing. **It reads each law text and pushes back on each law that gets weaker.** The refreeze is allowed, since it goes into the PR.
- **Our own solver is the judge of the work. All Lean and kernel work waits for the very end.** Then ONE agent makes the heavy proofs cheap enough for the kernel.
- The one review sweep is at the very end.
- Never changed by anyone: the `bend` submodule, `src/solver_contract`, the Bend reader `src/Book/impl.bend`, the Lean reader and writer (`src/Book/*.lean`, `Generated`, `scripts`, `src/Shared/DataForm.lean`), `AGENTS.md`.
- A real WASM + GPU pair must work in this PR.
- Q27: the two machine models keep `main`'s text. Q28: after an edit, a SPIR-V module has the same functions as a fresh one, perhaps at other addresses; WASM keeps equal bytes.
- Nobody loosens a gate. The limits in `src/Targets/Pair/tests/gate.ts` stay (`dispatches < MANY`, `requests === 3`), and the PR does not bring its own CI judge.
- Do not look for a slower WASM now: the gate at the end answers it (at most 2% for each program).
- Not in this PR: reuse of cells in place. A prototype of the "one owner" mark made `kmeans` 32% slower.
- Status reports: the whole task, in a table, in plain words, with a percentage.

### What is in the PR now

The solver that finds 178,399 of 178,399 on `b3e4bea1` is a newer build of ours (`solver/new.wasm` in the notes), not yet the accepted `bin/solver.wasm`. After `b3e4bea1` came only this file.

CI is red because `frozen/laws.txt` has the old names, the binaries in `bin/` are old, and some proofs are too heavy for the kernel. The run on `f7c03ea2` was stopped with 106,124 of 178,377 done and 233 failed; 170 of these are in files that `b3e4bea1` cured.

### Where the parts stand (estimates)

| Part | Done |
|---|---|
| Checked version in the PR | 178,399 of 178,399 with the newer solver |
| Pair WASM + GPU | 99%; its speed on real hardware is not known |
| GPU code of the lanes | 98%; final code `dd27accc4` on `wip/stop`: 1,253 runs with little memory and 31 of 31 tests, 0 bad. Its product gate gives only the 9 FAIL lines that were known before (no wrong value). Its whole book is found, 111,271 of 111,271. **Its times against `main` do not meet the limit of 2%:** `keep` +4.2%, `share` +3.8%, `bitonic` +3.6% (2.3 to 3 ms of 60 to 70 ms, on a software GPU); the long programs do. The compiler with one lane is within 0.4%. The limit stays. `stop` tries one cure on `wip/stop-slices`; the owner decides with the numbers |
| Rules of the lanes (what is true between two steps) | finished, but for one last change that `lanescells` writes now (`L.Watches`) |
| A turn does not disturb the other lanes | 90%: the parts and `Tasks.law` are proven on the common version; the join (`lanes_rest_join.bend`) is in repair |
| Kinds of turns | 72%, **none complete** |
| Whole run of the lanes, and the link | 80% |
| Last steps | not started; the owner's PC is needed for the gates |

### The proof of the lanes, in plain words

- The GPU works in **steps**. In a step each **lane** makes some **turns**: it loads its words, runs a piece of the program, and saves.
- The **state** (`N.*` in `lanes_now.bend`, `lanes_state.bend`) is what is true between two steps: the "rules". `L.Knows` is what one lane knows during its turns.
- A **kind** is what happened at the end of a turn: a call goes on, a fork joins, a lane takes work, a lane fails, and so on. `Turn.law` must be proven once for each kind: after the turn the state is true again.
- `Turns.law` says that the words that a lane computes are the ones of the source program.
- `right` (`wip/link3`) puts all together: on many lanes a program gives the value that it gives on one.
- A **named premise** is something that a proof uses and that another file must still prove.
- **Files** without a folder below are in `src/Targets/Spirv/Build/proofs/`.

### What happens at this moment

1. **The common version is out** since 21:00 UTC. Each track merges it once, repairs its files and goes on. Its STATE file says how far it is.
2. **It does not build as one book yet.** `lanes_rest_join.bend` needs `deal` of `lanes_rest_boards.bend`, which `rest-root` is proving. After it, build again with the front end that names the definition, and repair the next one. The single files are judged as small books and most hold; what does not is listed under OPEN in the STATE files of `simrole` and of the owners.
3. **Still to put on it:** one last change of the rules by `lanescells` (`L.Watches` must hold for a lane that is not in a collection; two clauses for `leaves`), `Rest.law` and `Fill.law` (`rest-root`, `lanesproof`), then the finished files of each track.
4. Then `codec` joins the common version, the one link and the finished tracks, builds the whole, and judges it IN PARTS of at most 70,000 definitions: more does not fit in the 4 GB of one session of the solver.

### Proven once for every kind of turn: use it, do not prove it again

| What | Where |
|---|---|
| The end of a turn that is in a call again (`quiet`, `tail`, `turn`): the kind shows only `Behind` | `lanes_lane_quiet.bend`, `wip/lanesmajor` `18d88da2c` |
| The turn on the memory of the lane is the turn of the plain machine (`turn`) | `lanes_turn_fit.bend`, `wip/simsteps` `a41a8ed62` |
| The turn touched only what is its own (`keeps`); the save too (`saved`) | `lanes_turn_keeps.bend`, `lanes_save_keeps.bend`, `lanes_save_quiet.bend`, `wip/rest-root` `8ef6276af` |
| The other lanes stay as they are (`Rest.law`), and the state is whole again (`Fill.law`) | `lanes_rest_join.bend` on `wip/lanesproof` (`Tasks.law` is proven on the common version), `lanes_rest_whole.bend` on `wip/rest-root`; the join is in repair |
| Sizes after a turn (`sizes`) | `lanes_sizes_on.bend`, `wip/simflow` |
| From the state to the next call (`Opens.law`) | `lanes_next_opens.bend`, in the common version |
| No lane touches the memory of another: from the lists of what the turn reads and writes | `lanes_stay_words.bend`, `wip/lanesorder` |
| What a program does between two calls (`Block.law`) | `lane_law.bend`, 11,642, `wip/lanesflow` `0f5f6b38b` |

### The open laws: this is the work

| Law | What is left | Branch |
|---|---|---|
| `Turn.law` for `joins`, **the first to finish** | **three** laws of `lanes_joins_law.bend`. Lens, the state is whole again: `rest-root`, after `Rest.law`. Comes, there is a next call: `simsteps` and `simflow`. Count, how many turns are left: proven for any kind that keeps the entries (`lanes_went_next.bend`); it takes `Steps` (the program went on), which Comes must give. Proven: Own (`lanes_own_law.bend`, `wip/simrow`), After (`lanes_joins_after.bend`, `wip/simflow`), Knows, Sizes | `simflow` |
| `Turn.law` for `leaves`, `enters`, `ended`, `away` | `Reads` or `Runs` (what the turn reads or runs), and `After` (the state behind it), for each. `enters`: `Runs` is proven, only `After` is left. `leaves`: `Reads` is proven, only `After` is left, with two small premises on the registers and on the notes (`lanescells`). `After` of `ended` needs THE ROOM, see below | `lanesboard`, `simspirv`, `engine`, `lanesslice` |
| `Turn.law` for `fails` | from three laws in `lanes_fails_law.bend`: Quits (`engine`; needs THE ROOM), Place and Settles (`packet`) | `packet` |
| `Turn.law` for the others | shows: `spirv`. notes: `simoutput`. pops and skips: `simflow`, after `joins`. pushes: not begun, `simflow` or `simoutput`. last: `simsteps`. again: `built`. back, park: `lanesheap`. The way of the first lane when it decides: `packet2`. Stops and collections (`Halts.law`): `lanesmajor` | as named |
| **THE ROOM**: a lane that fails in the middle of a call still has room in its registers and its two counts (`N.Room.rests`) | **nobody has it.** It is an invariant of the walk `N.Since`. Give it to `lanescells` | none |
| From the state of a lane to `Here` and `Lane.tight`, the premises of `Turns.law`. Every kind needs it | first lane: next is `lanes_stands_first.bend`; then the other lanes | `lanescells` |
| `First.law`, `Meets.law` (the next call of a lane), `Behind.law` for `last` | from `Turns.law` and `Block.law`: next is `lanes_firsts.bend` | `simsteps` |
| **`Turns.law`, the biggest risk** | 1) the text of `Follow.law` (`c2a4b7816`), for which the steps in `host/sure.bend` must get stricter: `linkgo`. 2) `Ways.law` from it: `turnsend`. 3) long copies that a step cuts in the middle: `lanes_scans.bend` is proven, next on the state of the link: `workroom`. `Turns.law` must also say what `simsteps` needs: no sure jump before the next call, the way ends with a turn, and a lane beside the first whose block makes an array | `turnsend`, `linkgo`, `workroom` |
| `End.law` (the end of a step) | the rules were false for the first lane; repaired in the common version (`N.Far.on` names `last`). Now 16 files go over to the new rules, and `Still` (`lanes_went_still.bend`) is put in | `simrow` |
| `Goes`, `Ends`, `Touch` (a block that keeps a rule) | next are `checked_pass.bend` and `lanes_kept.bend`, then the same on the new `Block.law` | `simwasm` |
| `Stay.law` (no lane touches the memory of another) | is a matter of one lane now; `Out` is proven, `Deal` and `One` are open; each kind must give the list of the words that it touches | `lanesorder` |
| `Boots.law` (the start) | the end of the first stretch, the first call, `Apart`, `Word`, `Over` | `simfacts` |
| `Done.law`, `Ahead.law` (the program ends) | proven from `Ways.law`; open: the code `Turn.out` around the three functions with the questions 1, 2, 3 to the host, and the count of the steps | `rolecall` |
| `right` (the last theorem) | proven from the laws above, 41,507. In repair: the limit of the memory (`x.max`) must be free for each lane (65,536 pages for the first one, the end of its piece for each other) | `link3` |
| Finished, only to be joined | valid code (`wip/rolemsg` `ef389a414`), `Module.law` (`wip/lanesslice` `7973938b6`) | `codec` |

**No own STATE file when this was written** (asked for twice; look at the head of the branch first): `link3`, `linkgo`, `simfacts` have an older `handover/state-<track>.txt`. `packet` and `spirv` have none: read the table above and the commit messages of the branch (`git log origin/wip/<track>`). The `STATE.txt` on `wip/spirv` is the one of `simrole`; it came with a merge.

### How to check

- **One file:** `bun tools/bend-synth/preflight.ts FILE.bend`, then `bun tools/check.ts FILE.bend`. Never the old quick checker.
- **A whole book:** `UNCHECKED=1 bun tools/compile.ts src/main.bend OUT.bendtt`, then the solver as `how.txt` says. The book of the PR: about 5 minutes, two threads, 12 GB. The joined book: about 6 to 10 minutes to build, then in parts (`tools/split.ts` in the notes).
- **When a build says "the kernel cannot say this program":** build with the front end that names the definition (`front_diag.patch`, see `how.txt`), and run `tools/refs.ts` and `tools/missing.ts` first: they find names that are not there in seconds.
- The accepted `bin/solver.wasm` has its turn once, at the end, in parts of 1 to 2 hours.

### Traps

- **"Passed" can be empty.** Files that `src/main.bend` does not reach are not checked. Compare the number of definitions, and read "0 of 0" as a failure.
- **A proven law can say nothing**, when its premises never hold together. Show all premises of each big law on one written-out real state. This was true for `Turns.law` and for `N.Check.ends`.
- One name, two files: two tracks wrote a file with the same name several times today. Look the name up on all branches first.
- "an application past its head's known type" in a build means that two files from different heads do not fit.
- Never take alone: `62fe628cc` and `9c90794d5` (`packet`), `facbc8c6a` (`lanesheap`), `2e3c0a5c8` (`rolemsg`). Each has a repair behind it.
- A checkout in a worktree replaces the link `bend` by an empty folder: make the link again.
- A proof argument with `~` whose type names a function at `~limits` or `~layout` is refused by our solver.
- For the kernel: no `{==}` on numbers above about 10,000 or on a run of the decoder or linker. Prove it once, in a definition without parameters.
- Only the owner's PC has the closed programs of `src/Compiler/bench/real.ts`. Nobody else runs or reads them.
- The repo is public: no secrets, names, e-mails or local paths in commits.

### The end, in this order

1. All tracks joined in `src/main.bend`. The solver finds every definition of the whole book, first the newer one, then the accepted one. For each big law one real state has all its premises.
2. ONE agent makes the heavy proofs cheap for the kernel. Its input: `wip/engine` `a32210af2` (our solver finds 178,457 of 178,457 with its cures; `handover/kernel-left.txt`, `handover/tools/count.*`), `wip/kernel2` (`handover/kernel-open.txt`, `flow_text-half.patch`), and `ci-fails.txt` in the notes.
3. The Lean copies (`src/Joining/generate.ts`), `trusted_pair`, the full Lean build, the milestones job, and the verdict of the kernel in CI.
4. Binaries from a fresh compile: `seed.wasm` first, then `front.wasm` and `solver.wasm` with `solver.json` made by the new seed, then `seed.spirv` and the coordinator. Without Lean: `handover/scripts/binaries.sh` on `wip/spirv`.
5. All gates of section 8 with exact times. **The owner's PC is needed for these:** NVIDIA and Intel, the real GPU times, the closed programs. `floats` must take 288,434 steps.
6. Read `frozen-changes.txt` once more, then refreeze.
7. Delete `handover/`, and the branches `wip/*`, `checks/*`, `handover/*` and `merge/*`. Then the one review sweep; its list is in the notes.
8. Report to the owner: what is done, each decision, each changed frozen law with its reason, the single edits over 2%, the larger compiler books, the trusted text of the pair, and that the pair has a second run of main as its last way out.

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
