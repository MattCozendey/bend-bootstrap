# Refactor handoff on feature/refactor-3

This branch starts at `feature/refactor-2` commit `d4dff66c`. Draft [PR 51](https://github.com/MattCozendey/bend-bootstrap/pull/51) tracks the parent branch. Read `AGENTS.md` and `README.md` before continuing. The previous batch plan and historical measurements remain in `git show d4dff66c:HANDOFF2.md`.

## Semantic audit (2026-12-30, on `feature/refactor-2` from `8a410416`)

The owner's goal, in short: simplify and keep each module to its own domain. Deduplication is only a part of it. Prune forced eagerness, forced sequentiality, modules with several concepts, and concepts of a higher domain. Laws, runtime and proofs may all be reshaped, but what the laws state keeps its strength. No loss in instruction count, allocated words, check time or compile time. Off the table: the Solver Contract, the `bend` submodule, and the book writer and reader. WASM and SPIR-V stay orthogonal and equally capable. A shared target interface must let a pair of targets be a target too (for example SPIR-V with WASM).

Independent readers audited each area. **Everything below is a lead until its status says otherwise.** "Counted" and "read" are the reader's words, and line savings are guesses unless marked. Check a claim before you build on it.

### How to judge a module (the owner's criterion)

First across areas. For each domain, ask what is truly of the domain:

1. Is a type secretly a Bool, a Maybe, a pair or another primitive?
2. Is a shape with two (or three) values the same question as one that exists elsewhere?
3. Can a law become a corollary of a more general law, proven once for the primitive?

Then inside each area, and last inside Shared itself. The goal is a much smaller area of proof with stronger guarantees. Moving text or merging clones is not the goal.

A census of all 2,141 types by shape (counted): 618 proof-only records, 387 pairs, 49 two-way sums with one field each, 20 three-way enums, 11 two-way enums. First suspects, read but not yet changed:

- One plain pair, written again and again: `And` (`Solver/Core/solver_spec`), `Both` (`Solver/Core/proofs/array`, `Solver/Core/proofs/subst`, `Shared/proofs/tree_all`), and at a fixed type `Two` (`Shared/proofs/lin`) and `F` (`Compiler/Runtime/proofs/gc_lin`).
- A Bool under another name: `Sort` (`Compiler/Code/proofs/kinds`), `Fields` (`Compiler/Select`), `Md` (`Solver/Core/proofs/live_comp`).
- "b is false, or Q": `If`, `May` (`Solver/Core/proofs/state`) and `Mays` (`conv_ask`).
- What a slot holds: `Sort` (term, list), `Place` in `Select/proofs/rel` (value, held, fields), `Fit` in `Drive/proofs/den`.
- A binary tree of leaves: `Shared/leaf:Leaf` and `Solver/Core/shelf:Tree`.

### The same function under another big O

Two functions can give the same output for the same input and look different, because one has an accumulator or an index and the other does not. No text comparison finds that pair. So for each recursive function, ask:

1. What is the function without its accumulator? `f(xs, r)` is often `append(g(xs), r)`, and `g` is often in Base already.
2. What does it look like in the smallest big O? If that form is not in Shared, does it belong there?
3. Prove the fast form equal to the plain form one time, in Shared. Each law of a user is then a corollary on the plain form.

A scan of 9,689 runtime definitions on 2026-12-30 found these. They are leads: read each one before you change it.

- 15 functions are `List.reverse.go` of Base under another name (`Todos.rev`, `Choices.rev`, `Defs.back`, `Args.back`, `Blocks.rev`, `Bytes.rev`, `Put.lp.cat`, `Bools.turn`, `Back`, `Way.back` and others). `Edits.new`, `Edits.homes` and similar loops are a map and that function.
- 4 functions add one item at the end of a list (`Syms.snoc`, `Wds.snoc`, `Fails.add`, `Defs.add`). Each call is O(n), so a loop of them is O(n^2).
- 4 are `List.get`, 3 are `List.take`, 5 are "is this name in the list". `Code` and `Flow` have the same `Val.at`, `Val.snoc`, `Val.append` and `State.run`.
- `Select` `Code.join` appends to its environment at each step of the walk: O(n^2) in the depth.
- `Demand` reads the rest of the file again for each definition: O(n^2) in the size of a file. This is also the wrong-reach bug.
- `Targets/Wasm/Link` `Changes.sets` and `Changes.cuts`, `label` `Names.sets` and `Names.cuts`, and `Delta.put.bodies` and `Delta.drop.bodies` are pairs that differ in one function only.

### A small test at run time can hold up thousands of lines of proof

The SPIR-V batch linker tested that each function that the code names exists (`Bodies.lack`, 15 lines), and refused the program otherwise. The law `program.plain` says that a small book has a program, so somebody had to prove that the test never refuses one. That proof was 7,600 lines: `Flat/proofs/refs.bend`, `select_refs.bend`, a part of `Spirv/Build/proofs/plain_code.bend`, and more. WASM never had the test. The run proof does not need it: a run that comes to a function that is not there is `wrong` in the source as well. The test is gone, no law changed, and the link does one scan less.

So for each test, fallback, cap or second path in `impl.bend`, ask: which law needs it? What has to be proven because it is there? If the other target lives without it, it can go.

The incremental SPIR-V linker keeps its own test (`Slots.lack`). A clean block that names a missing function is not written again when that function appears, so the test is needed there. It would not be, if each name that the code uses had a slot, as in WASM.

### One walk, proven again for each property

`Flat/proofs` goes over the same two walks again for each property. The walk of `Naive` (`Nv.*.out`, `Nv.*.code`) is done by `calm`, `slim`, `few_terms`, `few_naive` and the `weight_*` files. The walk of `Code.flat` is done by `good`, `names`, `few_code`, `room` and `bytes`. Each has the same lemmas under the same names (`ops.code`, `enter`, `trim`, `wait`, `lam.code`, `prj.out`, `mat.out`). The fix is one induction with the property P as a parameter, and a record that says how P goes through each constructor. Look for the same pattern in `Naive`, `Select`, `Drive`, `Recode` and `Runtime`.

### An edit costs as much as the book

Measured with 6 small edits of a book of 1,000 definitions: the server spends about 430 million instructions to take an edit in, and about 19 million to compile it. The cause is `Kept.move` in `Incremental/Engine/core.bend`. It calls `Fx.Links.question` (`Compiler/Facts/impl.bend`), which walks all definitions of the book to find which are reached, and in what order. It has to be O(edit): keep the reach and the order between edits, and visit only the links that changed.

### What makes a proof check explode

The checker (`term_compare` in `bend.ts`) compares two terms as they are written. If they differ, it unfolds all of it, also the branches of a match that is stuck. So:

- A step of the linker from a program that is known, such as the empty one, runs the linker. Make the start program a variable. `Compiled.walked` takes it as an argument for this reason.
- A template (`~`) is checked again for each instance, with the real arguments. A proof for any target is not a proof that hides the target.
- Give a lemma on a wrapper (`En.Engine.try` is `Co.Engine.try`) one time as an equation, and rewrite with it.

### No target is special

Our solver runs in WASM, and that is the only thing that sets WASM apart. Each target must be as capable as the next: incremental edits, patches, server, and the same laws. So a law about edits, sessions or clients is stated and proven for any target, over a contract that the target fills, and never for WASM with a second copy for SPIR-V. The private WASM engine is gone: WASM and SPIR-V are now two instances of `Incremental/Engine/core.bend`. The laws are still stated for WASM only.

A type with no parameters can be used as a bare name (tried on a small file). So `Engine` in `impl.bend` can be the generic engine at WASM's types, and the pinned text of `Engine/spec.bend` stays. `Compiled` has to stay a type of its own, since the spec matches on its constructor.

Equal does not mean identical. Targets differ in shape and in tuned values: SPIR-V will have many lanes, and WASM has numbers tuned for V8. A target gives such a thing as a compile-time (`~`) parameter, which costs nothing at run time. Shared code never picks a tuned value itself. `Compiler/Runtime/impl.bend` breaks this today: it holds V8's `leap` (lines 86 to 89) and other tuned numbers, and SPIR-V takes them too. Make a parameter only where two targets really differ.

SPIR-V must run on many lanes before this branch merges. The goal is one program that spreads its own work over many lanes. Today one lane runs the program and all the others stop at once (`Machine.shader` in `Targets/Spirv/Machine/impl.bend`). `Targets/Spirv/Machine/batch.bend` is not that goal: it runs separate sessions of one program, one on each lane. Keep it and the lane relocation, although nothing uses them yet.

What the engine proofs depend on (counted by names, 21,295 lines in 88 files): about 8,800 lines name WASM only by its types or by one to eight names. About 12,500 lines (`host_*`, `quiet_*`, `one_*` and others) are about the WASM linker, so they belong to `Targets/Wasm/Link`. That gives the contract: a target proves that its linker gives the host the module of the step, and the engine proves the rest once.

### What a deletion must not take

A def that nothing reaches is not always dead. `Solver/Core/proofs/solver_ties` proves that a silent solver breaks the laws, so it guards the laws against saying nothing. Nothing calls such a theorem. Before you delete, keep each def whose comment says LAW, FACT or O1 to O3, the claims of Theory, `hint_goals`, `part_law`, `names_once`, and `Front/Host` (it goes into user programs).

Do not inline the pass-throughs everywhere. That removes 2,535 lines but adds 204,000 characters, since most are short names for long expressions. Inline one only when the text gets smaller.

### How to work faster

- Our own tools run natively on Windows. Only `chk.sh` needs WSL, because it runs the untrusted checker.
- Build the demand server with `bun tools/compile.ts src/demand.bend OUT/demand.wasm` (45 s). With `BEND_DEMAND_WASM` set to it and `BEND_DEMAND_SOCK='\\.\pipe\NAME'`, `bun tools/server.ts load FILE` and `check --scope file --fuel 1000000 FILE` use our own solver. Measured on `Compiler/Recode/proofs/run.bend`: 3.4 s to load, 1.1 s to check. A long socket path does not work on Windows.
- Clones up to renaming are only 1.6% of the text (550 KB of 35.2 MB), so merging clones cannot give the shrink.
- `frozen/laws.txt` still has the paths from before the move to `src/Targets`. It was stale before this audit. The owner has to freeze it again at the end.

### Plan, best first

| # | Move | Why | Status |
| --- | --- | --- | --- |
| 1 | Inline the defs that only pass their parameters on (914 counted, 133 of them in `Incremental/Engine/impl.bend`) | no concept of their own | done where the text gets smaller |
| 2 | **One incremental engine.** Make WASM an instance of `Engine/core.bend`, as SPIR-V is | `Engine/impl.bend` (829 lines) restates the core. The pinned `Engine/spec.bend` needs only `Engine`, `Compiled`, `open`, `load`, `edit`, `compile` | done |
| 3 | Prove the incremental law once over a backend contract | 74 of 88 engine proof files name WASM. SPIR-V then gets the law too | open |
| 4 | **One SPIR-V linker:** the batch link is a step from the empty one | `Spirv/Link/impl.bend` and `Link/edit.bend` are two linkers. Saves about 1,500 lines, not more | open |
| 5 | Containers to Shared: `Compiler/Names` (hash trie), `Compiler/Levels` (random-access list), the byte buffer of `Front/Emit/pack.bend` | generic, and used far outside the compiler. Names occur in pinned specs, so only their paths change | open |
| 6 | Split `Compiler/Drive`: loop finder first (no proof names it), then code equality and hashes, then the memo table | about 1,100 foreign lines of 6,447 | open |
| 7 | One drive loop: `Drive.run` and `Drive.fast` as instances of one def | `Drive.run` never runs, and each change is made twice | open |
| 8 | Delete proof cones that nothing reaches | up to about 6,700 lines (counted by text, not by the checker) | open |
| 9 | `Theory/suggest.bend` to Demand, `Compiler/Fast` to Theory | removes all of Theory's imports of the compiler and the front end | open |

### Compiler: Code, Naive, Flow, Face, Prims, Native, Facts, Fast

- The three intermediate forms (`Cd.Code`, `Fl.Code`, `Nt.Ins`) each earn their place.
- Prims guesses a dependency's primitive and then compares ids. Fit it to the expected one instead: about 400 runtime lines (`Flt.id`, `Prim.id`). `Engine/core.bend:481` repeats the guess and must change too.
- `Flow` `Code.fits` threads what is left through each case and repeats `Code.room`. State it as well-shaped and `room <= most`.
- Facts: `Used.walk` and `Links.walk` are one walk. `Naive.Term.arity` is the length of `Face.Term.flags`.
- Face `Term.left` builds constants that it then rejects, which is quadratic on deep terms. Test the label first.
- Foreign: the collector's `Reg.*` in Native (to Runtime), array recognition in Face (to Prims), the solver client and groups in Facts.
- Owner: "Arrays in types" in Facts (about 270 runtime and 1,425 proof lines) has no user but its own law.

### Compiler: Drive, Select, Recode, Flat

- Select holds two passes from Flow to Flow (array-walk joining, wrapped-index rewriting). They want a module of their own, and Select becomes about 900 lines. `Walk.of` is computed up to three times for one block.
- The "new blocks go as old blocks" simulation is proven twice, in Select and in Recode. Make the block relation a parameter: about 450 proof lines.
- A view of a Flow code (head, atoms, children) fits Recode. Do not use it in `Code.gen` or `Code.join`, since it allocates.
- Do not merge Flat with Drive and Select: Flat is the fallback, and the law on programs that always fit rests on its size proofs. Do not make `World.has` finer.

### SPIR-V, engine, session

| | WASM | SPIR-V | To close the gap |
| --- | --- | --- | --- |
| Patches | only changed pages and functions | a change of size or a removal sends each slot again | canonical numbering |
| Label reuse | sends only changed bodies | a new collision sends all | compare bodies before sending |
| Home number | from a hash, not from history | by arrival, never freed | canonical numbering |
| Server program | `src/server.bend` | code only, no program runs it | an entry with the target as a parameter |
| Compile from Demand | yes, whole module | none | Demand's engine as a parameter |
| Host joins patches | yes | none | one piece type in `Targets/shared` |
| Laws | `right`, incremental, client, bytes, server, log, origin | only `right` | moves 2 to 4, then state them |

- A pair of targets is blocked by: WASM not being an instance of the core, piece kinds that differ per target, Demand naming WASM, and `fits`/`plain` being one Bool for both. One program split across targets needs more: a place for each home, a call between targets, and a combined model (owner).
- `Engine/core.bend` holds a name set, two reverse indexes, a memo of solver answers and dynamic reachability besides the engine.
- `Exp.put` and `Exp.need` in `Spirv/Code` build both branches through `Bool.pick`.
- Owner: the theorems of `Spirv/Link/proofs/{edit,trail,patches,clean}` are plain defs, and main does not reach the SPIR-V engine. State them as laws, do not delete them.

### Front

- The loader's walk is copied into Demand, where it has a bug. See Demand below.
- Key reach items by file and local index instead of one global number: about 1,200 of 1,967 proof lines are about ranges and renumbering.
- Build Book, compact and solver input from the packed term. `Db` and `Db.to_ker` then go, and the whole-book unpack in `front.bend:47` and `:73` too.
- The gate is written twice, for WASM and for SPIR-V. Make the target a parameter.
- `Short/impl.bend` serves command B only, and `ids.bend` writes the same format.
- Owner: `kept_asks_exactly` proves equality, and the Load laws state less than that.
- `Short/compact` writes 12 state fields again for each output byte.
- Right as it is: Load's `walk` and `memo_*` are proofs, and `Solver/Program/compact.bend` is the reader of `Short/compact`.

### Theory and proof kits

- Proof bodies are 63% lemma calls, 16% case labels, 12% rewrites. Long defs are rare, and most of those are constructor tables.
- One typing transport between books is written three times (`Front/Gate/proofs/fast_typed`, `Solver/Core/proofs/heads_typed`, `Theory/proofs/part_typed`).
- 1,731 defs exist only to split a computed Bool with its equation. A shared split with an erased motive could replace many. Try 20 and time them. Use erased parameters, not `~`, since template proofs blocked emission.
- Records of hypotheses alone gain little: exact repeated runs of parameters are 0.4% of the text.

### Runtime, WASM, shared targets

- Leave the WASM page allocator in WASM. `incremental_equals_fresh` needs numbers that do not depend on history, and SPIR-V slots only grow. What the linkers share is edits, the link result, home sets, label counts and the piece format.
- `target`, `outcome`, `homes`, `walk` and `build` already allow a pair of targets. The piece format, `label` and `Runtime.Layout` do not, and neither do the pinned engine and server specs.
- Plan item 2: pinned text names `Lk.Edit`, so `core` takes the edit type as a `~` parameter. The file header says that the unboxed types are deliberate, so measure.
- Array set and fill have a slow path that does useful work only for scalars. A scalar case removes about 25 runtime and 500 to 900 proof lines, but changes all module bytes.
- `Fo.Is` (the float mini-language) repeats instructions of `Em`: about 35 runtime and 200 to 350 proof lines, with the same bytes.
- `Pages` is a `MonTree` and `Changes` a `BitTree`. `Parts.are_eq` and `Parts.same` are one equality.
- An edit still costs the whole program when the collision list changes, when short names, page width or the runtime end change, and when the program is too large.
- `Scope.go` has no runtime caller. The sorted set in `Targets/shared/label.bend` belongs in Shared.

### Solver search, solver program, Demand

- **Confirmed by reading both sides:** `Fill.visit` (`Demand/graph.bend:335`) gives an item the edges of all later items in its file, and `Item.bytes.scan` (`:789`) has the same fault for holes. The edges go into the kept memo and break `Memo.Good`. No law catches it, since `why_path_is_valid` holds for any graph. Call the loader's walk instead.
- A partial hint carries a whole next instance, and `Solver/Program/reply.bend` diffs it back out. Send the choices: about 260 runtime and 600 proof lines. `Partial.True` is restated at equal strength (owner sees it).
- Owner: nothing makes the hints `fix`, `cut` and `guess`. Owner: dominators in `hubs` (129 lines) have no law.
- Demand keeps two copies of each book in a record of 14 fields. A compile solves the whole part again, although the session solved it already.
- `search_kit`: five hand-written caches and two finders over bare addresses want one of each. Law heads and the goal table overlap from name number 137,856 on. That can lose proposals but not soundness.
- Right as it is: proof search and program search are two searches, and the codecs of Program and Demand differ on purpose.

### Emission is broken at `8a410416`, and it blocks our own judge

- The whole book (`UNCHECKED=1 bun tools/compile.ts src/main.bend X.book`) stops after 128 s with "a term with no known type".
- The demand server stops the same way on `Incremental/Engine/proofs/session.bend`. On `Compiler/Select/proofs/rt_fields.bend` it says "Compiler/Flow/proofs/view:val.list.rec: expected ~ arguments of the types of its parameters".
- So `chk.sh` accepts templates that our parser cannot emit. Until this is repaired, no verdict on the whole book is possible, by our solver or by the kernel.

### Solver, the checking half

- No single change removes most of the 87,447 proof lines. The largest is about 3%, and all of these about 8 to 10%. The laws do not change.
- One evidence store per def: "the core accepted this" lives in four forms (`parts`, `One`, `One.kept`, `Fails.clear`), each proven for each operation. About 250 runtime and 2,500 proof lines.
- Two fallbacks are proven dead and still there: `Rest.names` (`solver.bend:159`) and `Parts.change` (`edit.bend:230`). About 150 runtime and 900 proof lines. Start here.
- The look cache sits inside the state, so proofs need "equal but for the looks". Keep it beside `Compiled`: about 1,200 proof lines.
- `Run.left` and `Turn.paid` are one debt. Three loops ask the core and collect letters. `count`, `wcount`, `dmc` and `mulc` in `eval.bend` are one scan. Five stamped caches are one. The shelf is a `BitTree`.
- `solver.bend` holds nine concepts, and `solver_laws.bend` holds book edits that belong to `edit.bend`.

### The size target

The owner wants at least 50% below main: about 415,000 lines, so 265,000 more than at `8a410416`. The leads above add up to roughly 25,000 to 35,000 (a rough sum of guesses). They are worth doing, but they do not reach the target. Most of the text is in 57,492 proof defs.

Today: 668,615 lines of Bend against 829,057 on main, which is 19.4% less. Two measured facts on what is left:

- Definitions with the same shape, up to names and constants, can give back at most 25,786 lines (3.8%). So the rest has to come from concepts that go, not from text that repeats.
- The incremental part of the SPIR-V linker is small (about 1,700 lines with its proofs). The other 55,000 lines are the simulation: the machine code does what the Native instruction does.

## Scope and limits

- Leave `src/solver_contract/` and the `bend` submodule unchanged. The submodule stays at `6dda2093ab084e21529e1906b3d0e55b8b5ebe50`. Never rebuild it or link it into a worktree.
- Preserve every law and report changes to specifications and law statements. Keep the proof roots reachable. Do not edit frozen statements to bypass a failure.
- The 30–50% figure is a direction. Prefer eliminating duplicated structures and needless dependencies, with no loss of runtime, compile or check performance. Count both source lines and non-whitespace characters. Do not join lines or remove spacing to improve the numbers.
- Inspect shared abstractions, domain boundaries, strict evaluation, sequential dependencies and algorithmic costs between batches. Check the changes with a fresh reviewer. Work on this branch and keep the earlier branches intact.
- Keep this handoff current on each push. Only remove it and `tools/refactor/` in a dedicated cleanup commit when the PR is ready.

## What changed

- Restored compact branching in shared tree lookups, tree updates and stable sorting. Name comparison stops at the first unequal byte. The compiler and the loader use that one comparison.
- The front end skips environment lookup when two variable IDs differ. It stops at the first binding in a composed environment. The loader indexes shared file tails and only slices the bytes of reached items. The last item can reuse its tail. The emitter walks constructor fields directly, carries one budget across siblings and stops unnecessary group and scope scans.
- Selection stops on a decisive use. It constructs only the selected array path and represents skipped levels by a range. Solver search stops on the first relevant hole and reuses counts.
- Both target builds reject oversized inputs before decoding or indexing. A matching home avoids constructing the remaining users. The incremental engine uses the same membership argument.
- SPIR-V linking skips rejected bodies, keeps stable offsets for equal-sized replacements, checks live call slots and caches exact code length and local bounds. The proof root now imports the lane and edit proofs.
- Separated runtime type inspection from swap proofs to make the front compiler buildable. Removed unused structural helpers and replaced problematic proof templates with direct induction or named cases. The WASM linker's two local-count bounds share one induction.
- The checker expanded a 33-step path repeatedly during conversion. Exposing the path and the single update equation directly keeps the recursive proof symbolic. The runtime representation stays the same.

## Measurements

These counts cover tracked `src/**/*.bend` files. Count Unicode characters after removing whitespace with Python `len("".join(source.split()))`. Earlier counts in the parent handoff used a slightly different whitespace convention. The proof group here means paths in `proofs/` plus files named `proof.bend` or `spec.bend`. Some other files also contain proofs.

| Tree | Files | Lines | Non-whitespace characters | Proof and spec lines | Proof and spec characters |
| --- | ---: | ---: | ---: | ---: | ---: |
| main 44b0df73 | 2,014 | 829,100 | 45,853,084 | 724,472 | 42,608,218 |
| Parent d4dff66c | 2,058 | 694,938 | 39,633,109 | 587,936 | 36,332,923 |
| First checkpoint 9a00fe28 | 2,059 | 695,147 | 39,514,366 | 588,072 | 36,213,191 |
| Second checkpoint | 2,060 | 690,035 | 39,089,767 | 582,723 | 35,782,594 |
| Third checkpoint | 2,064 | 687,647 | 38,923,367 | 580,302 | 35,627,812 |
| Fourth checkpoint | 2,067 | 685,723 | 38,845,330 | 578,776 | 35,557,774 |
| Fifth checkpoint f25d753a | 2,072 | 685,527 | 38,677,074 | 578,545 | 35,388,463 |
| Sixth checkpoint | 2,075 | 679,939 | 38,165,735 | 572,951 | 34,876,990 |

Against main, the sixth checkpoint removes 149,161 lines (17.99%) and 7,687,349 non-whitespace characters (16.77%). Against the fifth it removes 5,588 lines, 511,339 characters and 517 top-level definitions net. This is still short of the requested pace. The three new proof files count against the savings. The separate audit utility under tools is outside the Bend totals.

### Sixth checkpoint

This batch touched 846 source files. The shared contexts in Solver replace repeated definition lists, names, marks and terms. Solver and Theory share the reference traversal and closedness proof. Compiler and target proofs reuse Native equality, flat value and instruction views, operation fit, and whole-code results. A common continuation handles the second step of Wasm operations. SPIR-V uses shared argument and tail contracts. The proof of the collector request bound keeps the upper limit symbolic and the status proof uses the layout witness directly. Both had exceeded 4.4 GB during checking.

| Cluster | Lines removed | Non-whitespace characters removed | Declarations in repeated groups | Candidates for review |
| --- | ---: | ---: | ---: | ---: |
| Solver/Core | 1,006 | 84,100 | 466 | 385 |
| Targets/Spirv/Link | 1,687 | 133,085 | 70 | 219 |
| Compiler/Select | 356 | 29,597 | 187 | 51 |
| Compiler/Drive | 687 | 20,341 | 150 | 66 |
| Targets/Wasm/Link | 346 | 74,844 | 129 | 189 |
| Compiler/Flat | 949 | 139,647 | 156 | 64 |
| Compiler/Runtime | 9 | 17,557 | 77 | 32 |
| Seven clusters | 5,040 | 499,171 | 1,235 | 1,006 |

Run `python tools/refactor/domains.py` from the repository root. Pass `files` to list individual modules, `duplicates` to find groups and source locations, `candidates` to find possible reusable declarations, or `laws` to see direct references for each law. The audit covers 116 directories including tests and the protected contract. It counts 2,166 types, 369 laws, 58,257 proof-path definitions, 474 specification-path definitions and 11,555 other definitions. Paths are a proxy. Some proofs live alongside runtime code.

The scan finds 756 groups across 992 files, comprising 1,697 proof definitions, 25 specification definitions, 438 other definitions and 32 types. No two laws match in full under this comparison. The candidate filter flags 1,885 declarations with at least four code lines and no recognized dependencies beyond themselves, Base and the shared pools. The columns overlap. Neither predicate establishes equivalence or safe removal. In particular, Compiler/Names is a byte-keyed map already used outside Compiler. The SPIR-V model has its own bit tree, but replacing it changes the model dependency graph and insertion costs. Wasm's edit merge drops a shadowed entry on equal keys, while stable sorting retains both. Only the run stack is common.

Fresh reviews found strict validation in Incremental/Engine, repeated scans of growing rings in Front/Emit, and repeated reconstruction of colliding label buckets. Shared/set deletion leaves a false-valued node visible to the empty test. A pruning trial cost more instructions and words on the mixed sample and was discarded. Shared/wire also accepts a truncated length-prefixed field. These are open findings. No such runtime behavior was changed in this proof batch.

The project checker passed 34,078 checks across all 846 changed files, using disjoint slices for SPIR-V laws and decode_prog. Preflight passed 846 files. Type checking passed 73. The remaining-law scan found zero missing laws, cycles, bad uses, double fills or duplicate definitions. The one reported placeholder is the parser's literal token. Law declarations, specifications, the solver contract and bend are unchanged. An isolated front-end rebuild produced the identical 26,202,819-byte Wasm binary with SHA-256 `de600fe9a611f75cccc187b4bbc14962860489f128013493f977ecdb6578eabe`. This establishes binary identity for that compiler. Whole-book timing parity remains unverified.

The four Theory users of `term.data_ind` now emit individually in the diagnostic front end. After named callbacks for `words:app.w`, the whole-book U diagnostic reached `Compiler/Naive/proofs/raw:raw.tm` and stopped with “expected a term with no known type”. Whole-book emission remains open. No Lean or kernel checks ran in this batch.

### Fourth checkpoint

- A slot lookup now suffices to detect a missing SPIR-V function. The proofs relate this test to the definedness of the address. Failed validations short-circuit. The runtime handle caches home references in order, including repeats. Both the edit module and its session caller emitted successfully in the front compiler.
- Primitive recognition carries one validated renaming across its dependency walk. On the 13 prefixed float definitions, all IDs matched. Instructions fell from 4,649,349,777 to 1,115,458,509 and allocated words from 37,213,819 to 4,609,346. Standalone checks still reject invalid swaps.
- SIMD dispatch uses common lane operations and computes only the selected fallback. The sampled 932 standard and 142 relaxed WASM SIMD invocations matched. The global initializer and validator now accumulate independent entries by prepending. The fixture comparison covered 53 global modules.
- Compact reference lookup no longer recounts the tail at each step. The reader proof uses the shared list lemmas for lookup, reversed indexing and bounds. The optimized reader still uses its table.
- Value and term views resolve constructor equalities across the compiler. Drive and Select now use the same Flow value sequence proofs.
- An experimental use counter computed sibling trees separately before merging them. It preserved output but cost 0.18% more instructions and 0.25% more allocated words on the fixed front input than the third checkpoint, so it was discarded.

### Third checkpoint

- Selection proofs pass one existing seven-field point through the simulation. The shared continuation and ordinary-operation proof cover tuple, constructor, list, function, expression and pick. Only proof modules changed in this pass. All 740 declarations in the 17 edited files passed the project checker, as did the seven surrounding files checked separately.
- The compiler shares the induction for edits and swaps of numeric terms. The runtime, WASM linker and SPIR-V stages use native word and test views. The SPIR-V linker and build share the upper bound on emitted test steps.
- The SPIR-V edit proof now follows linked steps, carrying the clean-slot and layout hypotheses and preserving old addresses on append. See the clean, patches and trail files under Link/proofs.
- Built the front compiler with the seed in an isolated tree and paired it with its own float library. The 19 programs matched main's instruction and allocation counts. The same 18 programs had identical binaries. The float module was 2.3% smaller. On the fixed front input, the new compiler used 111,492,119,335 instructions and 1,085,521,095 words. The compiler itself was 26,179,017 bytes, 511,928 bytes above main. No Lean or kernel run was used for this batch.

### Second checkpoint

- The machine validity theorem reuses the raw instruction and decoded module proofs. Only the validator reduces on the concrete decoded shader. This cut 4,506 lines and brought the local file check from 74.4 to 12.9 seconds. Reducing the entire theorem directly took 111.2 seconds. The theorem statement is unchanged.
- Batch.run is opt-in. Two sessions share linked code and have separate writable slices. The Bend model produced the same bytes as separate runs for echo and for deep recursion, with short turns and randomized lane scheduling. This exercise covers the model. There was no GPU run or claim of a full equivalence theorem for the host.
- Float addition selects one alignment. Integral conversion defers shifting and rounding when its argument is already integral. The primitive matcher and evidence follow those branches. The generic implementation passed 20,820 binary32 comparisons, including cancellation, signed zero and extreme exponents. Its instructions fell 6.88% and allocations fell 1.49% in that test.
- With the compiler paired with its own host float library, all 19 benchmark instruction and allocation counts matched main. The floats module shrank from 528,711 to 516,746 bytes. The other 18 binaries matched. An intentionally mixed run using the updated compiler and old host library missed the float primitive and regressed. Build and install them together.
- The requested verification path from this point is the project checker. Do not run Lean or the kernel.

### Front compiler against main at the first checkpoint

Rebuilt the front compiler in an isolated tree with Bun 1.5.0 and Lean 4.34.0. Used the repository's front build flow with `lake env lean` for the write step. The seed and self-compiled modules both passed WebAssembly validation. Self-compilation took 25.10 seconds. All 113 source files reachable from `src/front.bend` still match the measured source. The rebuilt module is 26,244,009 bytes, up 576,920 bytes (2.25%) from main's checked-in module.

The counters use one fixed source tree for both compilers. Wall times are the best of three alternating runs on this host. They are samples. In particular, the last row measures front-end translation, not a full build of the repository.

| Input | Instructions, main → branch | Allocated words, main → branch | Best ms, main → branch |
| --- | ---: | ---: | ---: |
| U Shared/shared.bend | 413,795,120 → 405,283,245 | 6,262,327 → 6,236,482 | 96 → 103 |
| M sort.bend | 1,341,838,200 → 1,291,550,760 | 8,234,060 → 7,873,594 | 190 → 190 |
| S echo.bend | 1,242,991,995 → 1,217,332,438 | 7,540,497 → 7,187,538 | 150 → 143 |
| U front.bend | 117,740,304,347 → 111,492,119,335 | 1,185,067,905 → 1,085,521,095 | 9,584 → 9,096 |

- All 19 WASM benchmark modules from `src/Compiler/bench/cost.ts` matched main byte for byte and had identical instruction and allocation counts.
- Three front outputs matched byte for byte. In SPIR-V echo, 101 words differed. They correspond to a one-to-one renumbering of 15 labels from the earlier stable-label change at `78c2528b`. The shader and packed flag bits matched. No GPU execution was measured.
- In individual `chk.sh` timings, `memo_walk` and `memo_edit` returned to 0.1 and 0.2 seconds after the conversion fix. `plain_code` took 10.4 seconds versus 12.1 on main. `arr_set` varied between runs. Main's `read_begin` exceeded the 3.9 GB checker limit while this branch finished in about one second. No complete check-time comparison is available.
- A second tree implementation with erased type parameters saved binary space but used more instructions on the large front input than the selected version. It was discarded.

## Verification and remaining work

The scan with `tools/bend-synth/remaining.sh src/main.bend` found no unfilled laws, duplicate definitions, double fills or import cycles. Its sole `?TODO` hit is inside the error message in `src/Front/Parse/grammar.bend`. This scan checks references and declarations. Only the kernel can validate the full proof.

All 600 inherited WIP files in the ordinary check list have a successful individual run, including retries. The large SPIR-V status file passed 99 declarations in slices. The gate fast-groups proof passed 95 in slices. An import-only proof root has no local definitions. Use `tools/bend-synth/chk.sh FILE [REGEX]` to check any changed file. It trusts imports. Use disjoint selections on large files to bound memory.

`bun run typecheck` passed 73 files. `lake build` completed 370 jobs on the existing generated Lean sources. These results do not validate a newly generated whole book.

The small timing samples varied. In a separate run that rotated all six execution orders for main, the earlier candidate and the final compiler, six warmups preceded 24 samples per compiler and input. Main and the final compiler had medians of 62 and 63 ms on Shared, 160 and 148 ms on sort, and 140 and 136 ms on echo. The Shared wall time remains slightly higher. The four instruction counts fell by 2.06%, 3.75%, 2.06% and 5.31% respectively. The allocation counts fell by 0.41%, 4.38%, 4.68% and 8.40%.

### Blockers before release

1. `FRESH=1 bun tools/verdict.ts WORK` refused the current solver because the Lean library did not match `bin/solver.json`. Do not edit metadata to make this pass.
2. `KERNEL=1 FRESH=1 bun tools/verdict.ts WORK` stopped during emission with “an application past its head's known type”. A diagnostic run on `src/Theory/proofs/part_runs.bend` reported `Book/proofs/view_term:term.data_ind`. Investigate the uses in `swap_walk`, `swap_back`, `swap_run` and `run_rewrite`. Check emitted books as well as local proofs. A successful local check alone missed this failure.
3. `BEND=1 KERNEL=1 FRESH=1 bun tools/verdict.ts WORK` exposed oversized template arguments in `alive_off` and `seen.cells`. Both were rewritten. The subsequent pinned-parser process exited 137 after 212 seconds on a 9.7 GiB host. The two whole-book attempts are diagnostic checkpoints. Neither accepted this branch. Further checks use the project checker.
4. The project checker is the requested judge. The earlier Lean and kernel results are historical diagnostics only. Generated sources, frozen statements and checked-in binaries remain as inherited.

## Specifications and proofs

This branch changed no `spec.bend` file or `law` declaration relative to `d4dff66c`. The shared fold lemmas accept single-use witnesses as ordinary arguments and reorder those parameters. The tree lemmas spell out the same bounded path. Internal induction helpers and their clients changed together. The parent handoff recorded the following items for the eventual PR.

- `src/Targets/Wasm/Link/proofs/num_puts.bend` strengthened `fun.fine` from `fits(32n, 1n+u)` to `fits(32n, u)`.
- `src/Targets/Wasm/Build/spec.bend` moved output names from `Bui.Out` to `Wk.Out`.
- `src/Session/Server/spec.bend` moved the walk, homes, program and output references to `Wk`, and server types to `Sc`.
- The parent reported no SPIR-V spec changes in that batch. Audit the entire lineage against main before release. The historical list is incomplete for the full diff. Include Demand, Front Gate and Load, Incremental Engine, Session, and the moved target specifications.
