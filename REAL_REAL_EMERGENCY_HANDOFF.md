# REAL REAL EMERGENCY HANDOFF

**`feature/refactor-2` does not merge until everything in this file is done. No part is optional, and no part moves to a later PR.**

**STATUS (2027-01-01, 11:50 UTC): IN WORK, not ready to merge. 176 laws of the lanes have no proof.** Section 0 says where it stands and how to go on. Where section 0 and a later section disagree, section 0 rules.

`AGENTS.md` and `README.md` rule over this file. Where this file and `HANDOFF.md`, `HANDOFF2.md`, `REWRITE.md` or `TODO.md` disagree about this merge, this file rules.

Words used here:

- **Ran**: somebody ran it, and the output was read. **Read**: only the source was read. **Design**: nobody built it.
- **Target**: a machine that a program is compiled for (README 3). **Lane**: one of the threads of a GPU. **Step**: one GPU dispatch.
- **Pair**: a target that is made of two others.

## 0. State and how to go on

**State of 2027-01-01, 11:50 UTC.** The owner stopped the work with many agents. All agents and sessions were told to stop and to commit their work.

### In one minute

- **The goal:** one PR, number 53, from `claude/pensive-turing-ksfraf` into `main`: the shared code of WASM and SPIR-V, the pair WASM + GPU, and the many lanes of the GPU, all proven.
- **In the PR and checked:** everything but the lanes. Our solver finds 178,399 of 178,399 definitions there.
- **Not in the PR:** the lanes. Their code is finished and runs. Their proof is on the branch `claude/lucid-cori-bykx9j`.
- **The count:** 481 laws of the lanes are written down. 229 are proven. 65 are proven from laws that are still open. 187 have no proof, and 11 of these are not needed. So **176 are left**, and the list below has each one. Seven of them say the same as another one in the list. Some more laws are not written down at all yet: see the end of the list.
- **The work left, in order:** 1) the open laws; 2) build the whole book and let our solver find every definition; 3) the last steps (Lean, final binaries, refreeze, the owner's GPU run).
- CI is red, and that is expected until the last steps.

### Go on here

1. Read `AGENTS.md`, then this section. The branch is `claude/lucid-cori-bykx9j`.
2. Counts: `python3 handover/tools/open_laws.py x`. It reads only the texts, so a law counts as proven when a lemma for it exists, not because the solver accepted that lemma. Broken names: `python3 handover/tools/names.py`. Circles of imports: `python3 handover/tools/cycles.py`. Each takes seconds.
3. What a group found out, its missing clauses and its next steps: `handover/gaps/NAME.txt`. What each number (such as "number 48") means: `handover/worker/round.txt`. Changed law texts: `handover/law-changes.txt`. Proof rules and commands: `handover/worker/brief.txt`.
4. **First mend the shared texts** (next list). Then prove. Much work was lost because texts changed below finished proofs.

### Mend these first

| What | Where | State |
|---|---|---|
| Number 38 (`again` in `Far.on`, `Roomed`) | `origin/claude/lanes-behind2`, `e7e3985e1` | Done there, but not joined: conflicts in 7 files |
| Number 43 (premises of `Go.Puts.law`) | `origin/claude/lanes-behind`, `70d95db0f` | Done there, but not joined: conflicts in `lanes_behind_goes` and `lanes_calls_vars` |
| Numbers 4 and 19, and `alone_law` | joined | Most of their users are not judged. `alone_law` was joined by hand: it builds, no verdict yet |
| The last work of INSIDE | `origin/claude/lanes-inside`, `30edd680f` | Not joined: the users of `lanes_quits_recs` are refused until GAP 7 of `INSIDE.txt` is done |
| Number 41 (sizes in `N.Call.at`) | joined | Half judged. `lanes_done_arrive` (`call`) and `lanes_arrives_real` (`arrives`) are refused |
| One clause on offers (number 45, GAP 3) | `origin/claude/lanes-touch`, `0782b01ff` | Begun. Its texts are not in the branch: the users of `N.Saids.now` do not follow yet |
| Number 34 (the order of new frames) | joined | `moved`, `next.any` and `split` of `lanes_road_law` are refused |
| Number 48 (the walk keeps its room) | `6491616b9` | Half done. In the history, its texts are not in the branch. The files that start a walk are not repaired |
| Number 20 (which word is the last watched one) | `3ed3e6471` | Half done. In the history, its texts are not in the branch. `goal` of `lanes_lane_quiet` is refused |
| The proof part of `Turns.law` | `lanes_turns_whole.bend` | The last commit lost 290 lines. They are in `4fd33e9d3`, for an older text. `lanes_done_rule` needs four of its definitions |
| Number 57 (premises of `Limits.law`) | joined | Not judged in `lanes_behind_goes`, `lanes_behind_own`, `lanes_inside_call` and their users |
| Numbers 44, 53, 54 (where the machine stands) | joined | About 25 users are not repaired: list in `TURNS.txt`, "STATE AT THE STOP" |
| `lanes_behind_last` | joined | Does not build: it still asks for `Rw.New.law`, which is gone |
| `Runs.law` of `lanes_away_law` is false as written | `handover/away/due_false.txt` | In `N.Room.idle` the first case may be for helpers only |
| `Boot.law` is false as written | `BOOT.txt`, GAP 2 | One more clause in `So.Early.near`: what was 0 in buffer 1 stays 0 |
| A new frame is at no watched place, also when a block makes none | `INSIDE.txt`, GAP 6 | Not decided. Needs: a collection keeps two roots apart |
| The exact page count, and a stop owes no word | `OWNER.txt`, GAP 1 and 2 | Not decided. Two new clauses of the state |
| Two clauses on the steps of a path | `HOPS.txt`, GAP 3 and 4 | Tried in a copy, not put in |
| A run that never asks for pages of buffer 2 | `OLDER.txt`, GAP 1 | Accepted, not put in |
| `Asked.law`: premise `Fits`, and the case "a step is wrong" | `GUARD.txt` | Accepted, not put in |
| Files that do not build | | `lanes_done_rule` and `lanes_part_behind` (both need the lost part of `lanes_turns_whole`), `lanes_behind_last`; `lanes_calls_puts` is repaired on `claude/lanes-behind` |
| Refused when last judged | | `lanes_calls_slot` (`slot`, `after.of`), `lanes_calls_written` (`frame.of`, `frame`), `lanes_enter_begins` (`new`), `lanes_paid_lane` (`task.words`), `lanes_part_op` (`turn`), `lanes_owed_due` (`waits.at`), `lanes_wants_wrote` (`keeps`, `ws.of`) |

The counterexamples here were found by reading. No solver has judged them.

### Where everything is, all on GitHub

| What | Where |
|---|---|
| The checked version, which is PR 53 | `claude/pensive-turing-ksfraf` |
| **The lanes, all joined** | `claude/lucid-cori-bykx9j`. The joined state was not judged as a whole |
| The last work of each session | `claude/lanes-*`. All are joined but the branches `lanes-behind` and `lanes-behind2`, and the last commits of `lanes-inside` and `lanes-touch`. Look with `git branch -r --no-merged` |
| The final GPU code and its random runs | `wip/stop`, `wip/random` |
| Cures that make proofs cheap for Lean, for the end | `wip/engine` `a32210af2` and `wip/kernel2` |
| Older tracks and notes | `wip/*`, `wip/orchestrator` |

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
- **Since 2027-01-01:** the GPU code may be up to 10% slower than `main` (this replaces the 2%). Lean comes only after our solver accepts everything. Then the owner runs the GPU tests. No review sweep for this PR: it can merge when all proofs check. No work with many agents.

### What changed in programs, to tell the owner at the end

- X10: `Wait.start` and `Wait.end` keep the control words 4 and 3.
- X6: `Slice.pages(n)`. Only programs whose largest function has 253 or 254 values ask for one more page.
- X13: `Top` writes 0 also in the mode `new`. X15: `Back.go` and `Leave` write 0 to `At.short`.
- X22: the arrays of `Machine/group.bend`. W25: `Left.code`; check if this one is in the program or only in a proof.

### The proof of the lanes, in plain words

- The GPU works in **steps**. In a step each **lane** makes some **turns**: it loads its words, runs a piece of the program, and saves.
- The **state** (`N.*` in `lanes_now.bend`, `lanes_state.bend`) is what is true between two steps: the "rules". `L.Knows` is what one lane knows during its turns.
- A **kind** is what happened at the end of a turn: a call goes on, a fork joins, a lane takes work, a lane fails, and so on. `Turn.law` must be proven once for each kind: after the turn the state is true again.
- `Turns.law` says that the words that a lane computes are the ones of the source program.
- The top law (`lanes_x2_join.bend`) puts all together: on many lanes a program gives the value that it gives on one.
- A **named premise** is something that a proof uses and that another file must still prove.
- **Files** without a folder below are in `src/Targets/Spirv/Build/proofs/`.

### The 176 open laws

`*` marks the 105 laws that the top law uses already. The others belong to lemmas that are not joined to it yet, so this mark does not say that a law can be left out. "Found" and "refused" are counts of our solver, mostly from before the last joins. A name in capitals such as `TURNS.txt` is a file in `handover/gaps/`.

#### A. The way from one call to the next: what the lane does is what the program does (36)

| # | Law | File | What it says | State, next step |
|---|---|---|---|---|
| 1 | `Turns.law` * | `lanes_turns` | The turns of a lane come to the same next call, or the same end, as the source program. | Proof exists from the 11 laws below it, but the last commit of `lanes_turns_whole.bend` lost it (290 lines). Take it from `4fd33e9d3` and fit it to the new text. |
| 2 | `Frames.law` | `lanes_turns_whole` | The frames that wait on the way to the next call are the lane's own, in order. | Take it from `Next.call`. |
| 3 | `Land.law` | `lanes_turns_whole` | Where the machine stands when it is at the next call. | From `Begins`. |
| 4 | `Forks.law` | `lanes_turns_whole` | The forks made on the way wait at the next call, in the order of the frames. | After `Frames.law`. |
| 5 | `Clear.next.law` | `lanes_turns_whole` | What each turn on the way to a next call is (sure jump, hop, or neither). | From `Ways.hops.law` and `Ways.order.law`. |
| 6 | `Clear.end.law` | `lanes_turns_whole` | The same for a way that ends. | With `Clear.next.law`. |
| 7 | `Whole.next.law` | `lanes_turns_whole` | There is one collection on the way to a next call, or none. | `again_law.bend` and `lane_law.bend`. |
| 8 | `Whole.end.law` | `lanes_turns_whole` | The same for a way that ends. | With `Whole.next.law`. |
| 9 | `Quit.law` | `lanes_turns_whole` | Where the machine stands at an end. | From `Ways.order.law`. |
| 10 | `Cut.law` | `lanes_turns_whole` | A helper that gives up on the way comes to no call. | Such a turn contradicts `Poor` of `Hosted`. |
| 11 | `Apart.law` | `lanes_turns_whole` | Each function of the program is in the module, and no other one has its place. | The linker's facts. |
| 12 | `Laid.law` | `lanes_turns_whole` | No function starts inside the code of another one. | The linker's facts. |
| 13 | `Hop.law` * | `lanes_follows_law` | One hop of a lane does what the run of the program asks. `Follows.law`, the biggest single law, comes from it. | The last two definitions of `lanes_follows_law.bend` do not hold yet; 77 others do. `WALKS.txt`. |
| 14 | `Meet.law` * | `lanes_hops_law` | The way goes on until the model has made its steps, and the lane meets it there. | Shut the bad cases of `Cuts` and `Goes.on` with the path. |
| 15 | `Flat.law` * | `lanes_hops_law` | A helper at the next call still has its arrays as at the start, or it gave up when it wrote one. | Begun in `lanes_hops_arrays.bend`, not judged. |
| 16 | `Gets.law` * | `lanes_hops_law` | The lane's count of its pages is true where no answer waits. | From `Turn.tells` of each turn. |
| 17 | `Good.law` * | `lanes_hops_law` | At each request the host gave as many pages as the model needs. | Go along `Par`. |
| 18 | `Ready.law` * | `lanes_hops_part_said` | At each step of a path the frame is not 0, and a frame at a mark has room for 8 words. | Needs the two clauses GAP 3 and 4 of `HOPS.txt`. Both were tried in a copy: 7 found, 0 refused. |
| 19 | `Ways.quiet.law` | `lanes_part_laws` | As `Ways.hops.law`, for a run that never asks for pages of the flat arrays. | Two clauses are missing in `Hm.Runs` (accepted, not written). See `OLDER.txt`. |
| 20 | `Asked.law` | `lanes_hops_asked` | The real run of a lane keeps to what its rule allows (`Asked`). | Proven from the five laws below; its text needs the premise `Fits` and the case "a step is wrong" (both accepted). |
| 21 | `Sets.law` | `lanes_hops_asked_law` | For a helper: what may go into each register. | The engine `lanes_hops_asked_shut.bend` holds (100 found). |
| 22 | `Zero.law` | `lanes_hops_asked_law` | For a helper: nothing is stored in the word 0. | The same engine. |
| 23 | `Ends.law` | `lanes_hops_asked_law` | For the first lane: what the end of the memory is. | The same engine. |
| 24 | `Count.law` | `lanes_hops_asked_law` | For the first lane: what goes into the count of the watched frames. | The same engine. |
| 25 | `Frames.law` | `lanes_hops_asked_law` | For each lane: where the frames are. | The same engine. |
| 26 | `Guard.law` * | `lanes_more_whole` | A turn that stays in its call is a turn of the way, with its guard. | After `Follows.law` and `Asked.law`. |
| 27 | `Words.law` * | `lanes_more_whole` | One turn stores only plain, lawful words. | Number 55 (wider guard). Parts hold in `lanes_words_turn.bend`. See `WORDS.txt`. |
| 28 | `Stays.law` | `lanes_more_words` | A helper's turn leaves certain control words as they are. | The same. |
| 29 | `High.law` | `lanes_more_words` | The control words before the word 16 keep their upper halves. | The same. |
| 30 | `Count.law` | `lanes_more_words` | The upper half of the count of the watched frames is right. | The same. |
| 31 | `Ends.law` | `lanes_more_words` | The end of the memory and the number of pages are right. | The same. |
| 32 | `Blank.law` * | `lanes_more_whole` | In a helper the upper halves of the named control words are 0, and so are its page counts. | See `GUARD.txt`. |
| 33 | `Free.law` * | `lanes_more_whole` | The turn touches no free place of the collector. | As `Frees.law` in group D. |
| 34 | `Way.law` * | `lanes_near_frames` | The next call is the last call on the way, and the two frame banks are those of one depth, 12 at most. | `Road.law` must carry the depth. |
| 35 | `Stuck.law` * | `lanes_next_turn` | A helper's turn that gives up keeps its rule. | Read it from `Tells`. |
| 36 | `Same.law` * | `lanes_stay_mine` | The turn of the lane and the turn of the plain machine are the same. | `WATCHED.txt`. |

#### B. Limits and counts (6)

| # | Law | File | What it says | State, next step |
|---|---|---|---|---|
| 37 | `Limits.law` * | `lanes_behind_goes` | The registers stay in their limit on the way to the next call. | Number 57: the premises of its text are to be mended first. `LIMIT.txt`. |
| 38 | `Leg.law` * | `lanes_limit_whole` | One leg of that way, from one call to the next one. | Then the whole limit follows by induction (proven). |
| 39 | `Exact.law` * | `lanes_walks_first` | When the first lane is back at the call, its page count is exact. | Number 58: `Lane.comes.far` says that the memory has the same length. Not written. |
| 40 | `Home.pages.law` * | `lanes_x2_ask_pages` | The home knows the number of pages when it asks the host. | A clause for `Sized` of `lanes_solo_call.bend`. |
| 41 | `Memory.law` * | `lanes_x2_laws` | With a free driver no step ends for want of memory. | `X2.txt`. |
| 42 | `Boots.memory.law` * | `lanes_x2_begun` | The same for the step in which the first call comes. | After `Memory.law` and number 38. |

#### C. A jump to the next call: what the lane leaves for it (33)

| # | Law | File | What it says | State, next step |
|---|---|---|---|---|
| 43 | `Free.law` * | `lanes_behind_goes` | The turn touches no free place of the collector. Used in 28 places. | From `Frees.law` in group D. |
| 44 | `Less.law` * | `lanes_behind_less` | For `pops`: the lane is at the next call with one entry less, and the state holds. | Split by what the last frame is. |
| 45 | `Gathers.law` * | `lanes_behind_empty` | For the same kinds: the turns that go through the collector alone. | As `odd` of this file. Nobody had it. |
| 46 | `Late.law` * | `lanes_behind_late` | The search for a late value comes to its end. | `BEHIND.txt`. |
| 47 | `Stuck.behind.law` | `lanes_behind_last` | As `Stuck.law`, for a call that does not collect. | After `Stuck.law`. |
| 48 | `Asked.law` | `lanes_behind_asks` | The same turn passes `Asked`, for the jump with a question. | After `Asked.law` in group A. |
| 49 | `Alone.law` * | `lanes_behind_trap` | The program itself is not stuck, so the lane of its own task has no trapped jump. | From `M.Right`. |
| 50 | `Site.law` * | `lanes_behind_trap` | A lane with an offer stands at the stop of its pass. | For each kind. |
| 51 | `Bounds.law` * | `lanes_calls_puts` | The lane is one of those that run. | `lanes_behind_goes.bend` has the fact; hand it through. |
| 52 | `Named.law` * | `lanes_calls_puts` | The next call fits the lane that walked to it. | `BEHIND.txt`. |
| 53 | `Told.law` * | `lanes_calls_puts` | What the lane saves behind the pass says that it waits for no entry. | `BEHIND.txt`. |
| 54 | `Runs.law` * | `lanes_puts_whole` | The pass runs to its end, with the words of the next call there. | Pieces for `joins` are proven. |
| 55 | `Named.law` * | `lanes_puts_whole` | The next call fits the lane, and what it watches is below. | Open for each kind. |
| 56 | `Told.law` * | `lanes_puts_whole` | The entries that the lane saves are those of the next call. | Open for each kind. |
| 57 | `Head.law` * | `lanes_gives_open` | For a jump that takes a value from another lane: what the code does. | One proof for each kind. |
| 58 | `Last.law` * | `lanes_gives_open` | The same kinds: what the lane saves, and what the tasks say then. | One proof for each kind. |
| 59 | `Away.law` * | `lanes_gives_open` | The same kinds come only when the lane is on the way of a call. | Short. |
| 60 | `Head.law` * | `lanes_beside_open` | For a lane that runs the offered call itself: what the code does. | `FIVES.txt`. |
| 61 | `Last.law` * | `lanes_beside_open` | The same kind: what the lane saves, and what the tasks say then. | `FIVES.txt`. |
| 62 | `Walk.law` * | `lanes_passes_open` | For turns that end a call on their own way (collected, learns, adopts): what the code does over all passes. | `FIVES.txt`. |
| 63 | `Last.law` * | `lanes_passes_open` | The same kinds: what the lane saves, and what the tasks say then. | `FIVES.txt`. |
| 64 | `Case.law` * | `lanes_rest_firm` | For a marked jump that is not firm: the four cases behind the walk, joined. | From the six laws below. |
| 65 | `Enter.law` * | `lanes_rest_firm` | Case: the lane is at the start of its own offer. | As `Enter.law` in group D. |
| 66 | `Site.law` * | `lanes_rest_firm` | Case: the lane makes a turn. | For each kind of place. |
| 67 | `Bulk.law` * | `lanes_rest_firm` | Case: a turn in bulk. | Show that it cannot be. |
| 68 | `Past.law` * | `lanes_rest_firm` | Case: the program has ended. | As `Past.law` in group D. |
| 69 | `Gave.law` * | `lanes_rest_firm` | Case: a helper gives up. | `BEHIND.txt`. |
| 70 | `Away.law` * | `lanes_rest_firm` | The lane is on the way to a call, or in a collection. | From the state. |
| 71 | `Comes.law` * | `lanes_joins_law` | For `joins`: the state goes on with the next call. | The join `lanes_joins_top.bend` may make these three needless; check first. |
| 72 | `Count.law` * | `lanes_joins_law` | For `joins`: the first lane's count of turns is right. | The same. |
| 73 | `Lens.law` * | `lanes_joins_law` | For `joins`: the state is whole again. | The same. |
| 74 | `Ends.law` * | `lanes_leaves_chain` | For a lane that leaves or parks its task: what is behind the pass at the next call. | `LEAVES.txt` or the head of the file. |
| 75 | `Fill.law` | `lanes_rest_all` | With the lane's own two clauses, the state of all lanes is whole again. | Nobody had it. `lanes_rest_whole.bend` uses it. |

#### D. A turn that stays inside its call (19)

| # | Law | File | What it says | State, next step |
|---|---|---|---|---|
| 76 | `Runs.law` | `lanes_inside_top` | For the five plain kinds: the pass makes the turn. | The join of the laws below. |
| 77 | `Halts.law` | `lanes_inside_top` | The same kinds: what a stop behind the turn leaves. | After group E. |
| 78 | `Mark.law` * | `lanes_inside_cases` | The bulk kind makes its turn with a mark. | Show that it cannot be here. |
| 79 | `Free.law` * | `lanes_inside_cases` | Where a helper gave up, it loads no word that it had noted. | `INSIDE.txt`. |
| 80 | `Case.law` * | `lanes_inside_goes` | The cases of one turn more, joined. | After the next two. |
| 81 | `Enter.law` * | `lanes_inside_goes` | At the start of the lane's own offer, its last entry is not below the call. | `owned` of `lanes_enter_runs.bend`. |
| 82 | `Past.law` * | `lanes_inside_goes` | The turns of the first lane behind the end of the program. | `past` of `lanes_solo_past_law.bend`. |
| 83 | `Ground.law` * | `lanes_inside_call` | The state before the turn, in the form that the next call needs. | Write it out. |
| 84 | `Left.law` * | `lanes_inside_call` | What the pass leaves. | From `lanes_inside_hop_ran` and `lanes_inside_hop_pass`. |
| 85 | `Reach.law` * | `lanes_inside_call` | The walk with this turn is one hop to the next call. | Needs numbers 1 (in) and `Mt.First.law`. |
| 86 | `Spares.law` * | `lanes_inside_call` | The next call takes no frame that the lane watches. | After number 20, which is half done in `3ed3e6471`. |
| 87 | `Ends.law` * | `lanes_inside_stay` | Each walk of a lane comes to an end. | Numbers 36 and 48, then `lanes_ends_whole.bend`. |
| 88 | `More.back.law` * | `lanes_inside_back` | The facts of one turn (`More.law`), for a return to a frame. | After `Guard.law` and `Words.law`. |
| 89 | `Six.law` * | `lanes_inside_trap` | A turn that stops with status 6 writes the 6 and no more, in the lane too. | Part C holds (1,561 found); parts A and B are open. |
| 90 | `Stuck.law` * | `lanes_inside_trap` | After such a stop in the program's own lane, the program is stuck. | `means` of `lanes_stuck.bend`. |
| 91 | `Rest.law` | `lanes_inside_owned` | The touches of a turn in the call are the lane's own. | `INSIDE.txt`. |
| 92 | `Frees.law` * | `lanes_jump_rest` | The turn leaves the words that the lane noted since its call. | From a clause of `Turns.law`. |
| 93 | `Past.law` * | `lanes_place_law` | A lane on the way to an offered call makes no return to the frame that it watches. | `INSIDE.txt`. |
| 94 | `Turn.law` * | `lanes_place_watch` | When the turn gives a value to a frame, the lane's last watched word is known. | Needs numbers 20 and 34, and GAP 6 of `INSIDE.txt`. |

#### E. Stops, collections and giving up (17)

| # | Law | File | What it says | State, next step |
|---|---|---|---|---|
| 95 | `Runs.law` | `lanes_halts_law` | A lane that calls a stop: the pass, and where the first lane stands behind it. | `HALTS.txt`. |
| 96 | `Lanes.law` | `lanes_halts_law` | The other lanes are as they were. | `HALTS.txt`. |
| 97 | `Links.law` | `lanes_halts_law` | What the first lane tells the others is in place. | The frames behind a stop are in the last commits. |
| 98 | `Asks.law` | `lanes_halts_law` | No question to the host is open at a stop. | Needs a clause of the state. |
| 99 | `Joined.law` * | `lanes_halts_open` | A stop that is due just before an offered call. | `HALTS.txt`. |
| 100 | `Kind.law` * | `lanes_halt_laws` | For each kind of turn in a stop: which pass makes it. | One proof for each kind. |
| 101 | `Next.law` * | `lanes_halt_laws` | In a stop the collection goes on, and its walks end. | From `Ways.hops.law`. |
| 102 | `Kind.law` * | `lanes_gathers_whole` | As `Kind.law` of a stop, for a collection in the middle of a call. | The same work as `lanes_halt_laws`. |
| 103 | `Next.law` * | `lanes_gathers_whole` | In such a collection the next turn is known, and its walks end. | The same. |
| 104 | `Stop.law` | `lanes_near_frames` | Where the lane is in the collection of a stopped call. | From the collector's own laws. |
| 105 | `Deep.law` * | `lanes_near_places` | The lane is on the way from its call, and its last entry is not below it. | From the entries. |
| 106 | `Gathers.law` * | `lanes_near_places` | As `Stop.law`, for the collection before a call. | With `Stop.law`. |
| 107 | `Past.law` * | `lanes_near_places` | The last call has ended, and the machine is at the return. | From `Turns.law`. |
| 108 | `Counts.law` * | `lanes_near_stop` | A lane in a stop has at most 24 entries, and no offered call comes next. | Number 42 is in the state now: read it out. |
| 109 | `Takes.law` * | `lanes_near_stop` | The turn of a lane in a stop. | As `lanes_near_takes.bend`. |
| 110 | `Did.law` * | `lanes_near_plain` | The turn of a plain kind does one step of the machine on the lane's slice, and touches only what is its own. | The last work of FIVES, not judged. The other kinds still owe the same (`Act.law`). |
| 111 | `Gives.law` * | `lanes_fails_kind` | A lane that gives up puts its words back, and the state holds again. | The chain `lanes_quits_*`. |

#### F. The room: what a lane has when it shows calls to the others (12)

| # | Law | File | What it says | State, next step |
|---|---|---|---|---|
| 112 | `Begin.law` * | `lanes_room_walk` | At the start of a call the registers are those of the lane's own space. | Take `goes.far` apart. |
| 113 | `Step.law` * | `lanes_room_walk` | One step leaves the room as it is. | By the cases of `Keeps`. |
| 114 | `Walk.law` * | `lanes_room_walk` | So do all steps. | Falls away when `goes.far` says it (number 48, in `6491616b9`, not joined). |
| 115 | `Done.law` * | `lanes_room_walk` | From there to what the next pass needs. | From `Memory.now` or `Paged`. |
| 116 | `Front.law` | `lanes_more_roomy` | At a call, the lane's memory, frames and words are known. The largest of this group. | `lanes_behind_facts.bend`. |
| 117 | `Vars.law` | `lanes_more_roomy` | The variables of a lane that shows calls. | `lanes_told_vars`, `lanes_told_looks`. |
| 118 | `Far.law` | `lanes_more_roomy` | The lanes behind this one have their state. | `Open.far`. |
| 119 | `Slots.law` | `lanes_more_roomy` | The same with the cells, in both modes. | `lanes_more_on`, `lanes_more_off`. |
| 120 | `Place.law` | `lanes_more_roomy` | The jump still goes to the call, and the buffers have their sizes. | 41 found with the new text; hand the facts through. |
| 121 | `Went.law` | `lanes_more_roomy` | The offers that the lane makes count as one step. | `lanes_grown_next.bend`. |
| 122 | `Means.law` | `lanes_more_roomy` | The new offers are calls that the task would make itself. | `Pj.offers`. |
| 123 | `Kept.law` | `lanes_more_roomy` | The first lane keeps its places, and only its own task has more offers. | `Skd.Grows`, `Skd.Tasked`. |

#### G. The kinds that decide at the start of a pass (14)

| # | Law | File | What it says | State, next step |
|---|---|---|---|---|
| 124 | `Runs.law` | `lanes_away_law` | The first lane is away: how the pass runs. | **False as written** (`handover/away/due_false.txt`): `Room.idle` must let the first case only for a helper. 10 of 11 cases hold. |
| 125 | `After.law` | `lanes_away_law` | The same way: the state right after the pass. | After `Runs.law`. |
| 126 | `Reads.law` | `lanes_ended_law` | The task has ended: what the lane reads. | `lanes_ended_top.bend` proves this kind already (11,508 found): these two may be needless. |
| 127 | `After.law` | `lanes_ended_law` | The same way: the state right after the pass. | The same. |
| 128 | `Ends.law` | `lanes_enters_case` | The lane takes an offer: the pass ends with the offer taken, or dropped. | From the two runs in `lanes_enters_piece.bend`. |
| 129 | `Board.law` | `lanes_enters_case` | The state of all lanes behind a taken offer, in both modes. | New in the last commit of ENTERS. |
| 130 | `Rest.law` | `lanes_enters_case` | The words of the step behind a taken offer. | The same. |
| 131 | `Gone.law` | `lanes_enters_case` | The state behind a dropped offer, without its task. | As `lanes_ended_case.bend`. |
| 132 | `Runs.law` | `lanes_owner_at` | The first lane gives a value to its owner: how the pass runs. | Whole from 5 named parts. Needs GAP 1 and 2 of `OWNER.txt`. |
| 133 | `After.law` | `lanes_owner_at` | The same way: the state right after the pass. | The same. |
| 134 | `Runs.law` | `lanes_owner_law` | The first lane starts its step: how it runs to the place where it decides. | The same. |
| 135 | `State.law` | `lanes_owner_law` | The state behind its writes is the same one. | The same. |
| 136 | `Kept.law` | `lanes_owner_law` | The words that it keeps are those that it read. | The same. |
| 137 | `Sole.law` | `lanes_touch_start` | Before the first lane, no two lanes owe the same offer. | Number 45, GAP 3: a clause of the state. |

#### H. The end of a turn of the program, and the next input (29)

| # | Law | File | What it says | State, next step |
|---|---|---|---|---|
| 138 | `Native.law` * | `lanes_done_rule` | The code that puts out the value returns, and keeps the rule of the lane. | 8 defs are refused; nobody has the bound of its steps. |
| 139 | `Clear.law` * | `lanes_done_rule` | No turn of this way starts a function of the program or is a sure jump. | Not begun. |
| 140 | `Never.law` * | `lanes_done_rule` | No turn of this way returns from a collection. | Not begun. |
| 141 | `Quit.law` * | `lanes_done_rule` | At the return, the returned word, the word 0 and the frame are right. | Most from `Wy.Meets`. |
| 142 | `Apart.law` * | `lanes_done_rule` | As `Apart.law` in group A. | One proof serves both. |
| 143 | `Laid.law` * | `lanes_done_rule` | As `Laid.law` in group A. | One proof serves both. |
| 144 | `Many.law` * | `lanes_done_solo` | The turn of the first lane in the many-lane module, and all behind it. | Nobody had it. |
| 145 | `Plain.law` * | `lanes_done_gtail` | One step at the end of a program turn: a plain turn. | 4 files of its touches hold; the run itself is not written. |
| 146 | `Jump.law` * | `lanes_done_gtail` | One step: the jump to the first call. | After `Plain.law`. |
| 147 | `Mark.law` * | `lanes_done_gtail` | One step: the turn in bulk. | Not begun. |
| 148 | `Comes.law` * | `lanes_done_gtail` | The arrival at the last call. | `lanes_done_comes.bend` proves the same (31,977 found); a bridge is missing. |
| 149 | `Starts.law` * | `lanes_done_gtail` | Where the first lane stands on the way of the answer. | Number 40, with `State.law`. |
| 150 | `State.law` * | `lanes_done_gtail` | Two facts on the last state of a run. | Number 40: two clauses of `L.Last`. |
| 151 | `Done.law` * | `lanes_part_whole` | The turn ended with a value: the run of `Rt.done` comes to its end. | `PARTS.txt`. |
| 152 | `Ends.law` * | `lanes_part_whole` | Behind that end the host is asked, or the run stops. | `PARTS.txt`. |
| 153 | `Gets.law` * | `lanes_part_whole` | From the length of an input to a place for it. | With the run of `Rt.alloc` (group I). |
| 154 | `Puts.law` * | `lanes_part_whole` | The question for the bytes of that input. | `PARTS.txt`. |
| 155 | `Skip.law` * | `lanes_part_whole` | For an input with no bytes the code goes on to `Rt.run`. | `PARTS.txt`. |
| 156 | `Runs.law` * | `lanes_part_whole` | From `Rt.run` to the first call. | The same as `Runs.law` of `lanes_first_part_law`: one proof serves both. |
| 157 | `Done.kept.law` | `lanes_part_behind` | The run of `Rt.done` ends and keeps the rule. | The same as `Native.law` above. |
| 158 | `Done.clear.law` | `lanes_part_behind` | No function start and no sure jump on this way. | The same as `Clear.law` above. |
| 159 | `Done.whole.law` | `lanes_part_behind` | No collection on this way. | The same as `Never.law` above. |
| 160 | `Done.quit.law` | `lanes_part_behind` | The machine at the end of this way. | The same as `Quit.law` above. |
| 161 | `Done.apart.law` | `lanes_part_behind` | Each function has its own place. | The same as `Apart.law` above. |
| 162 | `Done.laid.law` | `lanes_part_behind` | No function starts inside another one. | The same as `Laid.law` above. |
| 163 | `Blank.law` * | `lanes_first_part_law` | A lane told "no bytes" still gets room for its answer. | With `Takes.law`. |
| 164 | `Calls.law` * | `lanes_first_part_law` | A lane with its answer is at the start of `Rt.run` after 2 turns. | **Text to mend first:** place 8, not 9. |
| 165 | `Runs.law` * | `lanes_first_part_law` | That run ends at the first call, or returns "none". | From `Run.run.law`. |
| 166 | `None.law` * | `lanes_first_part_law` | Behind "none" the lane stops with status 6. | Widen `Ps.Bare.at`, then seven turns. |

#### I. The start of a program, and the runs of the runtime (10)

| # | Law | File | What it says | State, next step |
|---|---|---|---|---|
| 167 | `Kits.law` | `lanes_boot_law` | The facts on the module that all steps of the start use. | `BOOT.txt`. |
| 168 | `First.law` | `lanes_boot_laws` | The first buffers, in the round of the first step. | `BOOT.txt`. |
| 169 | `Move.law` | `lanes_boot_laws` | The place of the first lane stays between two steps. | `BOOT.txt`. |
| 170 | `Answer.law` | `lanes_boot_laws` | The host gives pages or refuses, and the start goes on with that. | `BOOT.txt`. |
| 171 | `Behind.law` | `lanes_boot_laws` | What the last step of the start leaves behind it. | New in the last commit of BOOT: `BOOT.txt`. |
| 172 | `Ends.law` | `lanes_boot_laws` | Behind the last step the heap is there and each lane has its slice, or the answer is no. | `BOOT.txt`. |
| 173 | `Alloc.keeps.law` | `lanes_x2_runs` | The run of `Rt.alloc` keeps the rule of the lane. | `X2.txt`. |
| 174 | `Alloc.enough.law` | `lanes_x2_runs` | The registers stay in the limit there. | `X2.txt`. |
| 175 | `Run.run.law` | `lanes_x2_runs` | The run of `Rt.run` keeps its rule up to the first call. | `X2.txt`. |
| 176 | `Done.run.law` | `lanes_x2_runs` | The run of `Rt.done` keeps its rule. | As `Native.law` in group H. |

**Not in this list, because no text exists yet:** `Eyes.law` (group D: the last watched word stays the last one when a turn goes to a next call), `Back.at` and `Resume.at` (group G: a lane that goes back, or goes on after a stop), the start of a step for a helper (`Start.law` for a lane other than the first, `IDLE.txt`), `Kind.law` for the kinds `last`, `returns`, `again` (`LEAVES.txt`) and `wants`, `says`, `asks` with `Wants.at` (`WANTS.txt`), and `Way.at` for a lane that works (`ENTERS.txt`).

**Not needed (11), to be deleted:** `Aims.law` and `Runs.law` of `lanes_behind_slot`, `Wrote.law`, `Bulk.fn.law`, `Quits.law`, `Saved.law`, `Enough.law`, `Touch.law`, `Done.law` of `lanes_boots`, `Behind.law` of `lanes_lane_call`, `Firm.law` of `lanes_hops_still`.

### How to check

- **One file:** `bun tools/bend-synth/preflight.ts FILE.bend`, then `bun run solvercheck FILE.bend`.
- **A whole book:** `UNCHECKED=1 bun tools/compile.ts src/main.bend OUT.bendtt`, then the solver, in parts of at most 70,000 definitions. `src/main.bend` must first import all new `lanes_*` files.
- "The kernel cannot say this program: an application past its head's known type" means that two files do not fit together. Run `names.py` first.

### Traps

- **"Passed" can be empty.** Files that `src/main.bend` does not reach are not checked. Compare the number of definitions.
- **A proven law can say nothing**, when its premises never hold together. Show all premises of each big law on one written-out real state.
- Before you make a new file, look if its name is free. Files were written over several times.
- After an edit by a script, look at the number of lines: the proof of `Turns.law` was lost that way.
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
