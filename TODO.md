# TODO

What is open, what is decided, and what you must know to work here. `README.md` reigns, then `AGENTS.md`, then this file.
Take the first item of the queue that is not done. When something is done, delete it here: git keeps the old text.

**No sweeps and no polish, for any task of this file** (the owner, 2026-12-23). This replaces the sweeps of `AGENTS.md` (2.1.3, and the last line of its section 3): do not run them, and do not ask about them. Lint and type checks still pass before a commit. What counts is raw speed, scalability, traceability and incrementality.

**The goal, as a user sees it:**

```sh
bend3 ./foo.bend                # check and compile
bend3 ./foo.bend --check-only   # check
```

Many agents call this at the same time and get an answer at once. The first call starts a
server; each later call uses it, and uses what the calls of all other agents made.

**What exists:** the compiler, our own parser, the solver, and the on-demand server (`src/Demand`, `src/demand.bend`, host `tools/server.ts`). The server checks, synthesizes, compiles and answers per def, file or cone, and `compile` checks only `main`'s part. `src/README.md` says where each one is.

## 1. Queue

| # | Item | Done when | Needs the owner |
| --- | --- | --- | --- |
| 1 | **Flat memory in the backend.** Mostly done | the texts and tables of the shared store are flat in a module, with all frozen laws proven again | no |
| 2 | **The solver and our parser beside the kernel's verdict and `bend -o`.** Both are built, and the tools use them by default (`KERNEL=1`: the kernel, `BEND=1`: `bend -o`) | the open points of section 2 are done | no |
| 3 | **The front end, for edits.** Mostly done: `compile` parses only `main`'s reach, the kept state re-reads only the edited file, and the server re-checks only the edited cone | an edit of one def works on that def alone | no |
| 4 | **The solver for the whole workflow:** fast answers after an edit, and a better search | a new tactic plugs in with no change elsewhere; on our own proven bodies, hidden one at a time, the search finds all that `tools/bend-synth` finds, and more, in less time | the law "up to one renaming" (section 3) |
| 5 | **One server program** on the shared store | two clients check and compile two books in one server, and an equal def is checked once | no |
| 6 | **The `bend3` command** | two shells call it at once, with no server running, and one server starts | what section 5 only proposes |
| 7 | **Measure the whole workflow**, then fix the worst number | one table: cold, warm, edit, many clients; and its worst number is better than before | no |
| 8 | **Facts in the backend.** First one done: records as cells, proven, bfs 1.91× | more compiles that use the solver's answers are proven, and their code is faster | no: the frozen laws stay |
| 9 | **Speed of compiled programs** | measured against C | no |
| 10 | **The first compile** | 10 to 100 times faster than 0.5 to 0.6 s for each MB of book | no |

What "Done when" names is a proposal until the owner approves it as a check. Items 9 and 10 come last because the goal at the top needs all the others first.

## 2. Open work

An item with no number in its title enters the queue when the owner says so. A commit that is named here, but for `75987c97` and `b42a1d4`, is on no branch: fetch it by its hash. None of them may be merged as it is.

### Item 1: flat memory

1. **No log for arrays.** Paused, with a prototype. An array has one owner: `Array` is a `Type`, and the kernel accepts no def that uses one twice. So nobody can hold the old version that the log keeps. But the laws of 2.5 also cover books that the kernel refuses, and there a write with no log gives a wrong result (tried: 707 in place of 507). So:
   - The word of a flat array is not marked as Data. The test that a value passes before it is copied finds it then, and makes a tree of it. A book that the kernel accepts never comes there.
   - A book that uses a value of quantity 1 twice gets no flat arrays. This is a check of each def alone.
   - The proof must know which values the rest of a code still looks at. This is the large part.

   In the prototype, a loop of one read and one write went from 177 to 82 ms.
2. **Loops that know the shape of a record,** and small functions in place of their calls. Paused, with a prototype that has no proofs. In millions of instructions: `kmeans` 3,696 to 651, `gameoflife` 8,331 to 2,326, `merkle` 1,572 to 476, `queens` 5,082 to 3,729.
3. **Texts:** one word holds 1 to 3 bytes of a list, and the end of the list or the address of the rest. Paused, with a prototype and a part of its proofs. A byte takes 2.7 bytes of memory in place of 16, and `rev` went from 295 to 94 ms, `sort` from 332 to 196. An address and a count over shared blocks is ruled out by a counterexample.
4. **The cliffs of `src/Compiler/bench/cliffs.ts`,** in instructions for each round:
   - A sum of two `Word`s of 36 bits or more: 17,737 and up, where 32 bits take 55.
   - A read and a write of one number in an array: 635.
   - A loop with more values than a jump carries: 222 instructions and up, against 49 below the limit. A jump now carries up to 38 values (it was 15). A call takes at most 19 arguments (`Sig.limit`).
   - A match with 7 cases, 14 constructors, or a body of 10 operations: 1.6 to 2.3 times the size before it.
5. **`rev` got slower** when loops landed: 17% in bun and 29% in node. `Rt.follow` of the collector takes 12% more instructions there.

**Arrays with pointers in them stay trees.** The collector does not look in the old cells, which is right only because a cell never changes. A write in place would need a list of the arrays that were written.

### Item 2: our own tools beside the trusted ones

- [ ] The run of the interpreter that shows where `bin/seed.wasm` comes from. The last one is of 2026-12-21, for an older binary. A new one is not practical today: it had not come through its first step after 10 minutes, and the cause is not known.
- [ ] **What is left between our book and the one of `bend -o`.** About 230 of the 59,250 defs of `src/main.bend` differ, each of them a proof or a law's helper: a `+` on a variable that the source uses twice where nothing runs, and the numbers of some copies in the proofs of `src/Solver`. The checks of `src/Joining/scripts` and `src/Solver/scripts` give the same on both books.
- [ ] A table of times against the kernel on a quiet machine, with equal threads. Before the last changes: 60 to 62 s against 61 to 73 s on 4 threads, 127 against 202 s on 1.
- [ ] A command that the solver's program cannot read gets an empty reply, the same as one that it took. A reply of one byte, taken or ignored, changes `Law.Program`.

### Item 3: the front end

- [ ] **An edit of one def works on that def alone.**
- [ ] **The place of each def and term in the source,** kept for traces and messages.
- [ ] **Two syntaxes over one tree** (section 5).

**The rule for our book against the one of `bend -o`** (the owner, 2026-12-23): code that runs gives the same result, and ends or never ends as the other. A type or a law is the same text, or equal by the kernel's conversion. Each other difference is one that we chose, with a reason why it means the same.

### Item 4: the solver for the whole workflow

**Fast answers after an edit.** On 15,272 defs, one thread: one edit takes 25 to 67 ms. When a thousand defs or more rest on the edited def, the answer for all of them takes 5 to 8 s.

- [ ] Find what those seconds are, with a trace, and cut them.
- [ ] **An edit drops the paid work of all agents,** also of those that did not read the changed def. What was found stays. The code of a fix is in `adb2558`; some of its proofs are broken.
- [ ] **A failed check keeps its reads,** so that it is a user of each def that it unfolded.
- [ ] **All agents share one version of the book,** so two agents that try different changes disturb each other. And only one session can go on with a saved search.

**A first check.** On our whole book of 55,457 defs, one thread, the read took 24.4 s and the check 78.9 s. The same algorithm in C takes 1.75 and 2.8 s. So no trick in the check gives 100 times: one step costs too much in our compiled code.

- [ ] **A cheaper step from the backend:** results in registers, and more than 16 arguments with no closures. At most 27 times for the check, and other programs may gain too. The largest work here.
- [ ] **The table of terms as two flat halves** (`2f2e6ad`): 13% less for the check. The proofs are open.
- [ ] **The heaviest proofs:** three defs of `src/Compiler/proofs/big.bend` take about 10 s of the check, and 100 defs 36% of it.
- [ ] **Defs of one shape:** do not check a near copy again. Two defs have one shape only under one renaming of the defs and labels of all that they rest on. A class for each def is not enough: only one of `(.A, ...) : T` and its copy with a label of another `T` may be typed.
- [ ] **The memory of a session:** about 385 MB, also for a small book, because the reader's tables have one size.
- **Tried, with no gain:** one flat array for the state, arrays with no log, heavy defs first, small loops for the letters of a name, a memory of types over all defs, threads that skip bodies, one compiled module for all threads, a lazy index of users alone, a larger nursery, frequent cases first in `Check.go`.

**The search.** With 30,000 steps for each, it proved 264 of 1,171 laws of our own book (22.5%), and found 1 of the first 47 programs. The proofs are the limit, not the bodies: 66% of the open ones need a lemma that nothing else uses.

- [ ] **Lemmas from a stuck goal:** each goal that is left becomes a question of its own; a goal made more general when the induction is stuck; a constant made a variable.
- [ ] **What it cannot do yet:** goals with large constants, which unfold into bits; premises that are functions or `Or` types; tests that cost more than the proof; rewrites under a binder; the suggestion to put `+` on an argument.
- [ ] **Two holes that need each other:** it fills `zz_swap` alone, and not when `add.zero`, which its proof uses, is a hole too.
- [ ] **Laws that say too little get a constant as their program.** Count these apart, and try them last. By reading, no law excludes that `Place.may` and `Home.hides` (Link) are always False: the engine then does more work, with no wrong module.
- [ ] **One search for many candidates** (agreed on 2026-12-23): a body with holes stands for each way to fill them. Run it with its holes: when a test fails before it reaches a hole, all of them are dead; when it stops at a hole, split that hole next. One table of goals serves all defs. Variables for the details that a goal does not need give a general goal, which is refuted or solved once for many defs.
- [ ] **Near misses in the answer:** at which input the best body fails first.
- [ ] **Learn from a session:** general code by anti-unification and erasure. A hash of the shape of a def, with each name as a slot, finds near copies in one lookup.
- [ ] Two states of the search that did not land: `f704ee6` (a law that stays open gets a proof with its goals) and `7555a43` (laws ordered by the proofs of similar laws).

**A certain no** (planned with the owner, 2026-12-26). The contract has `None`, which says that no answer can exist. Our solver never says it. After a `None` an agent changes the code or the law, and does not search on. The contract does not change; how often the solver must say it is a law of our own for each kind of mistake.

- [ ] First a value used twice, or a recursion that does not get smaller: `Book.Live` is a computed test, so prove that our live check gives the same result.
- [ ] Then two finished values that differ, such as a proof of `True == False`. It rests on confluence, which is proven (`src/Theory/proofs/meta_diamond.bend`).
- [ ] Later the deeper type errors. Never: out of steps, and a type that is not written.
- [ ] Before each proof, measure how many refusals in real edits that kind covers.

**Where the core says "do not know" and the kernel says yes.** Our own book needs none of them.

- More than 2^23 steps for a def: a proof that counts to 524,288 is found, to 1,048,576 not.
- `f(x) == f(y)` where `f` does not use its argument and `x` and `y` take long; the same for a type that takes long to compute. The kernel compares first with no def unfolded. `855b5ed` has a design for this.
- An enum matched in the reverse order of its labels: 4,000 are found, 6,000 are not.

**Also open:** compiled answers in the check, with a law of the host's bytes (README 1.6); a proven replay of a counterexample; a checker that reasons about floats, by the kernel's rules, with ranges and rounding errors; the Lean verdict as an option beside the solver's answer; a check that the next solver proves the same frozen law.

**The theory of chunks** (the owner's, 2026-12-24). A hypothesis to think with, and not a design to follow. Work on chunks of defs until nothing changes: when a chunk shrinks, new chunks are born from what is left. And search is a bounded enumeration, symbolic where that is possible, of nested chunks of a guessed size.

- **Seen,** on groups of 300 proofs: proofs open the way for others, and the order changes the cost and hardly the result. A goal that two defs are stuck on is mostly a popular law that did not fit: to prove it first gave less than the same steps for the defs themselves.
- **Not tested:** what is left of a goal, with standard names, is the name of a chunk; chunks split and join by what they wait for; a guessed size that doubles; pay for what a chunk may unlock; what only grows (proven laws, false goals) is shared without locks; a solved chunk becomes one step.
- **What would decide it:** does the last open goal of a proof, as a chunk of its own, prove more defs for the same fuel? Does a chunk with several defs beat the same defs one by one? Do the chunks keep getting smaller on the whole book?

### Item 5: the server

- [ ] **The shared store** (section 5).
- [ ] **Share a found answer between books.** The solver's yes for a def `k` in a small book holds in each book that has `k` once and the same small book (`Law.Made`, `Law.Own`). The key is the hash of the small book and the name `k`. The small book has, for each def in order, its name, its type, and its body or the mark that the check did not read the body. The marks `opaque` count too. Keep only a yes: a refusal in a small book says nothing of the whole one.
- [ ] **Many tried changes in one call**, each in its own book; and measure what one tried change costs from end to end.
- [ ] **Run a def inside the server**, for small tests.
- [ ] **Tell what an edit touches.**
- [ ] **`dead FILE`** (the owner, 2026-12-28): takes a file and gives its dead defs, which are those that neither `main` nor a law, with its proof, reaches.
- [ ] **Write the protocol down**, with one host for it. The end state has no TypeScript.
- [ ] **The server does all that `tools/bend-synth` does,** so that those tools can go. Missing today:
  - A failed check says where it failed, what type was expected and what type was found. Today it says only `refused inc (V)`.
  - `synth` fills a `?TODO` inside a body, and shows its goal and context. Today it gives an error.
  - `check` shows the results of all other defs when one hole or one law is open. Today it shows only the first error.
  - `remaining` also reports import cycles, files that nothing imports, laws with two proofs, and laws used without an import of their proof.
  - `diagnose` also reports the binder, match and call errors that `preflight.ts` finds, not only syntax errors.
  - `check` gives a nonzero exit code when a def fails.
  - The server starts with no manual build. Today someone must build `bin/demand.wasm` first.
- [ ] **Two binaries** (the owner, 2026-12-28): `bin/seed.wasm`, the trusted compiler, and `bin/server.wasm`, the server, for everything else. `bin/front.wasm` goes.
  - `src/demand.bend` and `src/Demand` become `src/server.bend` and `src/Server`. The older `src/server.bend`, which only compiles, goes.
  - `check all` asks for every def of the book, and a law says so.
  - A Lean theorem says of the server's modules what `trusted_front` says of those of `bin/front.wasm`.
  - CI builds `bin/server.wasm`, compares it with the committed one, and tests it. All tools use it.
  - The owner changes README 5.1, and approves the changes of `trusted_front` and `trusted_server`.

### Item 8: facts in the backend

The compiler runs the solver on the defs of a program (`src/Compiler/Facts/`) and keeps the answers over edits. One optimization uses an answer: records as cells (`Code.whole`), when the solver finds the book and `Fx.Book.is_whole` holds (bfs 1.91× fewer instructions).

- **One way to compile, and no second entry** (the owner, 2026-12-25). When the solver finds all defs, the code may rely on their types; for any other book the code is today's. So `no_wrong_result` stays true for every book. An optimization that uses a fact must keep `incremental_equals_fresh` and `an_untouched_group_is_not_optimized_again`.
- [ ] **More optimizations that use a fact.** What a fact allows: a value with one owner is updated in place and freed with no collector; an argument of quantity 0 is not passed; the test for a constructor that cannot come is dropped (at most 19.7% of the cycles of a compile); a value in a range gets a narrower number. Quantity 1 does not show one owner: the kind of the type does, `Type` and not `Data`.
- [ ] **The check in an edit:** find out why the collector runs over the whole heap (50% of the one edit where it was counted); skip a group when no name that it looked at changed; read each def once and not 3.3 times.
- [ ] **Keep both versions of each group** (the owner, 2026-12-28). The code of each def depends on the solver's answer for the program. When an edit changes this answer, `Engine.redo` marks every def, and the edit that restores it marks every def again. Keep the code for each of the two answers. Done when a break and its fix optimize no untouched group again, and `an_untouched_group_is_not_optimized_again` needs the same answer only at its two compiles, not after each edit between them. This changes that frozen law and `trusted_server`, so the owner approves the new statements first. Measure the memory before any proof.
- [ ] **The linker is slow when a program loses most of its functions:** `Sorted.set` and `Sorted.cut` of `Link` look quadratic.
- [ ] Later: fill the solver's store from the terms with no bytes between, and less pasting inside the core, which makes 1.00 MB of its 2.01 MB.

### Item 9: speed of compiled programs

> the goal is as close as possible to c both in parallel and sequential

> a final compiled game is just runtime

The measure is the C that the untrusted compiler writes, and the C that a person writes. A run of 2026-12-25 on `bend/bench/runtime/`, from before item 1 was mostly done, gave the module's time as a multiple of the untrusted C on one thread: `tree-radix` 0.7, `mandelbrot` 1.2, `symreg` 1.4, `queens` and `tree-bitonic` 1.6, `lexer` 2.1, `merkle` 5, `gameoflife` 13, `editdist` 15, `kmeans` 59. On 4 threads that C is 1.8 to 5.6 times faster than on one.

What Bend guarantees and compiled programs do not use yet, the largest gap first. A guarantee that only accepted books have needs a cheap test with a slow way behind it.

| Guarantee | What it allows | Gap |
| --- | --- | --- |
| The type of a `Word` has its size | machine arithmetic for more than 32 bits | about 300 times; few programs use such numbers |
| An array has one owner | writes in place, no log | a loop of one read and one write: 21 ns, 2.8 by hand (item 1) |
| Each function is pure and ends | a filter, a map and a fold in a row as one loop, then SIMD on it | 1,038 instructions for each element against 65 by hand. No design yet; `lfglabs-dev/lean-native` (MIT) has a prototype on this shape |
| The number of rounds, or the arguments, are known | the loop is unrolled, with no record in memory | 1.8 to 9.6 times in prototypes; `kmeans` 203 to 21 ms |
| Two halves of a value have no owner in common | work on several cores with no locks, then SIMD and the GPU | not measured. A target with threads changes what the laws trust, so it needs the owner |
| Any value of quantity 1 has one owner | a cell is used again in place | at most about 1.6 times |
| Types and proofs | no tests of what is known | item 8 |

**The general forms.** Build one of these when a special case needs a proof anyway:

1. **The solver finds the cheapest equal program** (the owner, 2026-12-25). The optimizer becomes a second domain of the Solver Contract. A world is a code; the constraints are "the same result", "at most the same memory", "at most this size" and "cheaper than this". The compiler takes a code only with a `found`, so no frozen law changes, and heuristics need no proof. The first check of this kind is `Same.code` (`src/Compiler/Recode/`), for code with branches and no loops. Next: holes, then jumps and loops, then a measured cost.
2. **One description of a layout,** with one proof that reading gives back what was written, and a free choice for each type.
3. **One proof of "one owner"** for arrays with no log, cells that are used again, and work on several cores.
4. **Never answer a question twice:** one store, whose key is what was read and whose value is the answer.

**Tasks:**

- [ ] **Measure against C again,** with the `main.c` of each benchmark too, and the benchmarks that were not tried: `nbody`, `raytrace`, `bfs`, `hashmap`, `histogram`, `terrain`, `tree-matmul`.
- [ ] **SIMD, and the rest of `F32`.** Nine operations are the machine's: add, sub, mul, div, sqrt, floor, ceil, trunc, and from `U32`. `mod` is Bend code and slow. An operation that has no def, such as `F32.sin`, is refused.
- [ ] **A large product of two literals ends the compile:** `Nat.mul(65536n, 65536n)` gives "Error: out of memory".
- [ ] **The longest pause** is one full collection. No time is known for a module, and no design exists.
- [ ] **A constant list as data of the module.** It is made again at each use: about 78 instructions and 250 bytes of code for a name of 4 bytes.
- [ ] **A program that bounds its memory by its types.**
- [ ] **When Std replaces Base, move what the backend knows of Base.** It finds 87 functions by name, compares their bodies exactly, and gives machine instructions for them. A def that does not match is right but slow (a U32 division takes 267,492 instructions in place of 17), with no failure that shows it.
- **Not now:** calls on the machine's stack. With the frames kept in memory: `queens` 24% slower in bun, `fib` 19% slower in bun and 28% faster in node. With no frames in memory it was 1.4 to 2.6 times faster by hand, and it needs a collector that finds pointers without them.

**Native code, threads and the GPU** (the owner; the text is from before PR #12). An unfinished try is on the branch `explore/native-x86-wip`.

- **Step 9 (100% Proven Composite Native + GPU Backend — Zero Unproven Targets):**
  - **Formalized GPU (`src/Targets/Spirv/Model/` + `src/Ptx/`):** formalize pure data-parallel subsets of **SPIR-V** (universal GPU target across Vulkan / Metal / DX12 / WebGPU — NVIDIA, AMD, Intel, Apple Silicon) and **PTX** (NVIDIA's CUDA ISA, backed by NVIDIA Research's formal PTX memory model, for direct CUDA execution with zero Vulkan translation) in Bend2 (disjoint buffers indexed by invocation/thread ID, zero locks/races — much smaller than `src/Targets/Wasm/Model/`) and prove the same 4 `README.md` 2.5 laws for `on simt(gpu):` kernels. Large buffers stay GPU-resident behind opaque `GpuBuf` handles across `Do` turns to avoid copy overhead.
  - **Formalized Native CPU (`src/X86/`):** adapt an **x86-64** formal subset from `anthropics/rattle`'s Apache-2.0 `x86-model/` (avoiding any unproven C compiler in the trust chain), delivering real OS threads (`fork_join(cpu)`), native SIMD, and direct zero-copy DMA submission into Vulkan/SPIR-V alongside the already-proven Wasm 3.0 host target.

### Item 10: the first compile

The profile is flat: the collector takes about a fifth, names about 16%, and loading the book 13 to 26%. The ideas that are measured give about 3 to 6 times together, on 4 to 8 cores. The rest must come from ideas that nobody has measured.

- [ ] **Profile a first compile** by phase and by def, on three books: the backend's own, one of about 1,000 defs, and one of 10,000.
- [ ] **A store of what the optimizer made, by content,** that can ship with the standard library.
- [ ] **One book on several cores.** Estimate: 2 to 3.4 times.
- [ ] **The backend's own tables as flat memory,** updated in place, and **a reader that makes no cell for each byte of input.**
- [ ] **Specialize the backend's own loops** for their known arguments.
- [ ] **Cheap code first, optimized code later.** This needs a new law, which the owner must approve. Fuel 0 is not that cheap code: it costs more than fuel 1.
- [ ] **Small ones:** a program from nothing takes the general way of an edit in the linker (about 40 ms); the batch compiler gives the module as one list of bytes (about 300 ms); `Ctor.sort.u32` and `Pack.u32` match on the literal `32n` (111 KB of code); equal names are not shared when the book is read; give the host the functions as they are made.

### Edits and scale of the backend

A median edit takes 2 to 11 ms, and 95 of 100 at most 0.11 s. To measure: `bun src/Compiler/bench/edits.ts COMPILER.wasm`, with the compiler of each tree; give the sum beside the median, and use more than 20 different defs.

- [ ] **Memory after an edit that makes nearly all sides again.** A session of 11,690 defs holds 673 MiB after its first compile and 1,009 after two such edits. A WASM memory never gets smaller and ends at 4 GiB, which is about 47,000 to 70,000 small defs. 152 MiB of the rise come from a rule of the collector (`b42a1d4`); where the other 184 come from is not known.
- [ ] **An edit of a def that nearly all others use** makes them all again: 5.4 to 8.7 s, as long as a first compile.
- [ ] **Keep something smaller than a def.** The optimizer on the one edited def is 47% of a median edit.
- [ ] **Do not compare the code of functions that did not change** (`Homes.patches`, `Parts.same` in `src/Targets/Wasm/Link/impl.bend`): 6.6% of a small edit, 40% of one.
- [ ] **The memory of the engine depends on the history of the book:** a deleted name leaves an empty node.
- [ ] **Many values that stay alive in one def:** 400 values take ten times the work of 200.
- [ ] **The binary's book in the order of the names** (the owner said yes). Then a change of proofs never changes `bin/seed.wasm`. The fingerprint of `prune_gives` changes.

### Traceability

- [ ] **Time and the most memory in what the backend reports.**
- [ ] **The names of the runtime's functions in a profile:** `Rt.move`, not `rt(10)`.
- [ ] **A tool over the replay of a log** that says in which block a choice was made, where a constant was put in place, and which defs were taken as machine arithmetic.

### Ideas to measure before any proof

- The collector packs byte cells while it copies them: -10.8% of a compile in a prototype. It needs the texts of item 1 first.
- The test "is it ready" by the sign of the word: -1.3% of a compile.
- In the optimizer: a pair of the two parts of one name as that name (-3.1%, the prototype is not exact); `Body.limit` 20 or 24.
- Loops that build a list in order, such as map: a loop that fills the tail later could give 3 to 4 times (estimate).
- One copy of functions that are equal: 75 KB in one module.
- An undo that keeps the tables from before the last edit; a small module with only the changed functions, which needs a new law.
- Laws about the hot code. Rewrites by the book's proven equations gave at most −0.07% (`claude/measure-lawopt`). The law-suggestion funnel found one hot swap, which is merged (`Alias.find` → `Name.same`, −0.48%). The hottest defs (`Emit.go`, `Wnf.go`, `Map.go`) have no alternative defs to compare with, so speed there needs a hand-written fast variant plus its law. A cost model must know native ops and strictness: a static cost picked the wrong direction for 4 of 10 rules, and one rule made a lazy def strict.

### Parked on PR #41's head (41914af5): proven parts are merged, the rest waits on its branch

None of these is in `main`'s reach, so the head has no hole on its critical path (`remaining.sh`: 0 `?TODO` and 0 unfilled laws on the critical path; the one `?TODO` it lists, `src/Front/Parse/grammar.bend:271`, is the text of a parser error, not a hole). Before you resume one, copy its branch, and do not push to the old one.

- **Retry runtime for `fast` swaps** (a swap that runs out of memory falls back to the plain program). Runtime v6 is designed on `claude/superopt-compiler` 26a838e: one program whose `main` picks `%f main` or `%p main` by a tag byte, the swapped program only in the first turn, a stash of one input, no parking. The claims R5 (`claude/law-joined-founds` 7e9c324), R7 and R8 (`claude/prove-retry-r4b` 2e3904e3) are proven. Still open: R4/R9 `retry.sound`/`retry.wrong` (`claude/prove-retry-r4a` 751d7bd: `fast.traces`, then the native part) and R6/R10 `retry.complete`/`retry.enough` (`claude/prove-retry-r6` b1b63aa: side conditions, the non-host entry, the turn induction). Do not merge the retry wiring while `Retry/proofs/modules.bend` has holes. orchestrator-3's newer retry work is on its own branches: `claude/orch3-retry-r8` 55b85603 proves R8 (`retry.valid`); `claude/orch3-retry-r4a` 5b9851b6 (WIP) has 2 holes left in `sound.bend`; `claude/orch3-retry-r6` 9e3c86a9 (WIP: `book_comp`, `keep_m4*`, `side_*`) has 2 holes left in `complete.bend`. On all three, the 4 holes of `modules.bend` are R5's stubs, waiting for those claims to be imported.
- **Collector: bitmap mark-compact** (`claude/law-fresh-snapshot` 4c4aea6). It works and halves main memory (solver 1,658 → 834 MiB), but costs +9–10% CPU. The `Op.bit`/`Op.ones` patch, which should bring that to about +3%, crashes (out-of-bounds `call_indirect` in f0). The approved law `Need.words = 2·l + 2·m + Need.fixed` and the 5 collector laws are not written yet.
- **Names as numbers** (dense ids plus an id→bytes table, built once per session in `Open.of` and carried by `D.Given`). The laws NL1–NL3 and COUNT are proven (`claude/prove-stays-b` 0ff2bce, `claude/orch2-names` 380d2ca5). The compact lane's wiring (`claude/law-compact-book` e04c1ec: `Open.of` → `Instance.compact`, one re-freeze of `law__seals`) and the builder's `stay_of`/`D.Given` are not started. In the compiler's engine a number must not depend on the order in which names arrive (`incremental_equals_fresh`); the session-wide table is for the solver. In the backend alone, names as numbers save 10.5% of a compile and up to 24% of an edit.
- **Compact format (c), one pass, in Bend** (dabbb43f). It must land together with its reader and a re-freeze. Until then `src/Solver/scripts/compact.ts` packs the solver's input.
- **Arrays: F1** (a generic read keeps a flat array flat; `claude/hunt-edits` 71c0df26, WIP). It measured −3.37 G on the search repro. 13 defs in 13 files fail, all from the new runtime numbers: give the 2 new functions free numbers below `Rt.start`. Then F2 (Select recognises the read shape), the terrain cliff at inline Growth 1250+10z, and the reverted search filter f2c3b4c on top.
- **Codegen** (`claude/codegen-frames` d1be612): the F32 loop kind (nbody about 12–15%, raytrace about 5–10%), then unboxed F32 (about 2,000 sites), `!` as SIMD, big Nat, and a Mode flag so that copies spend no inline budget.
- **Backend 2** (`claude/backend-2` 819a609): `Sig.limit` 19 → 36, later 63 (kmeans about 3×). The law `sides` gets a linear term above 19, with the same bound up to 19. Then design B: a hash per code node, so that memo compares stop at shared subterms, and an indexed environment.
- **Packing round 3:** fused `Parts` instead of `List<Part>`, about −9% of the compiled-object memory.
- **Per-cell uniqueness, the types route:** P1's bit is proven end to end, and `Ty.no_array` is proven. The rewrite that uses them (in-place updates, a gate per def) is not built. The untyped prototype `W/r1/proto2.patch` must not ship (+32% kmeans).
- **Literal match at K ≥ 8,192** (still out of memory): a `Lev{d}` atom for lowered levels in `Term.lower`, which is never looked up again, guarded by byte-identical books.
- **Search:** the law-with-meta-variable move (`claude/hunt-search-const` dc69c01) loses 7 main-book laws. Bisect it first (suspect 21503c8).
- **Eta in the solver's conversion.** A fix in the parser is impossible: `bend -o` writes the same forms. It must keep the solver contract.
- **The compile cost of records as cells:** M is 97.0 G against 95.5 G before it. Cut the rest.

## 3. Laws to prove

The laws that hold are in `frozen/` and in each `spec.bend`. Open, and each with its text for the owner to approve first:

| Law | It says |
| --- | --- |
| `counter_has_no_proof` (`src/Solver/Laws.lean`) | A counterexample means that no proof exists. **In doubt** for books larger than the kept one: prove it, or state it for the kept book. |
| Keeps and Reads, for a store that many books share | Opening or editing a book leaves each other open book as it was. An answer is true in each book that agrees on what the answer read, **up to one renaming.** An older text is in `75987c97`, in `src/Solver/Store/spec.bend`. |
| Our solver must answer on ownership (with item 8) | When a def is well typed, uses its array once, and has enough fuel for its size, the answer is `found`. |
| What a printer writes, its parser reads back as the same tree | For two syntaxes (section 5). |

**Could be proven, and is not:** the optimized program never takes more steps than the plain one; a bound on the words that all collections move together; a bound on the size of the optimized code; each of the 87 machine functions is recognized; the counts in the reply to `W` are right; an edit sends only pieces that changed; a session after `save` and `load` goes on as before.

`Law.Book` in `src/Solver/Core/laws.bend` has no user any more, since `Law.Whole` covers it. The owner decides if it goes.

## 4. Decisions of the owner

- **Order:** speed and scale first, then the proofs.
- **A certain answer implies the kernel's theory** (`Book.WellTyped`, `Book.Live`), not its function `Book.check`.
- **Three kinds of output.** A fact (`found`, `none`) is proven. A hint comes with `unknown`. A suggestion is a change that the caller takes or not; a change to a law needs the owner. Only facts go to the backend.
- **The solver never changes the user's code.** It works like a linter: it shows a body, a fix or a hint, and a person or an agent decides. The compiler uses `fast` in place of `slow` only where the user said so. How the user says it is open.
- **`unknown` is always allowed,** and no law speaks of progress or says "found in the end", but for ownership (section 3). Measure the share of questions that get an answer.
- **Nothing is replaced** (2026-12-27). The solver stands beside the kernel's verdict, and our parser beside `bend -o`, as the Lean interpreter stays beside the compiler. Ours are the defaults (`src/Front/lower.ts`). A version of the compiler that only the solver accepted counts too (`README.md` 5.4).
- **One solver** checks, refutes, fills and suggests, under one Solver Contract.
- **Two claims:** Proven, and True (no counterexample). Each `none` on True comes with a counterexample that the page lists.
- **A partial suggestion is a big lever,** and each search works in rounds until nothing changes or the work ends, and says which of the two it was.
- **What goes past the kernel** (eta) comes as a hint with a fix.
- **A law may rest on README 1.6** for what compiled code gave.
- **Frozen statements** may gain lines and never change.
- **No easy form first.** The work of a proof is no reason for a weaker design.
- **Agents write source code** and never speak the server's protocol.
- **Merging is for git and the file system,** not for the server (proposed).
- **The form of a Lean statement is free** when the meaning is the same and Lean checks it.

**The owner's words:**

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

## 5. Designs of what is not built

### The Solver Contract, as the owner confirmed it

`src/solver_contract/README.md` is the authority. The solver looks for a world that matches the tags of a question. A world is one choice of bodies for the holes; with no holes there is exactly one.

| Tag | `found` | `none` |
| --- | --- | --- |
| `obey` the law | a world where it holds | it can never hold |
| `break` the law | a counterexample | nothing can break it |

`unknown` is always allowed, and never a defect. The synth is the same search with holes left open. A tactic only proposes, and the proven checker decides, so a bad heuristic costs only fuel. **A guess gives the order; only a fact cuts:** a guess may delay a candidate, but never drop it, or a `none` could be false.

### The shared store

Accepted by the owner on 2026-12-23. The solver's core has such a store for one book (`src/Solver/Core/store.bend`). One store for all parts does not exist.

1. **Each different term is stored once,** as four 32-bit numbers: a head (kind, quantity, and one more than its greatest loose variable) and three parts. Two terms are equal when their numbers are.
2. **Each name is one number,** for defs and labels, in all parts. A hash only finds: compare the thing itself on a match.
3. **A def is a row** (name, type, body, opaque), stored once too. **A book is a light table** from names to defs, with the place of each def. This table is a tree that books share, so an edit copies one path of it. A second worktree costs the defs that differ.
4. **Each kept answer lists what it read:** the type of a name, the body of a name, or which of two defs comes first. It counts in each book where those are the same.
5. **Temporary values** lie past a mark, and go all at once after each question.
6. **An edit** puts a def at a place, or removes one, and does not walk the book.

Agents own no book: a book is what the files say now. The folder of a file must not make two equal defs different. The frozen statements fix the server's command type `Cmd`, so new commands need a second type. Layout first, then names, then retrieval, and the index and the cache last.

### The server

- **It has a root folder**, and serves each file below it. The root changes no answer.
- **A call finds the nearest running server** whose root holds the file. If there is none, it starts one at the root of the repository, or at the folder that the caller names.
- **An answer names the contents that it is for**, since another agent can save a file meanwhile.
- **A call never takes longer than its sender allows,** and one slow call does not hold the others.
- **A server that starts again** restores its saved memory.
- **Different versions of `bend3`** do not share a server.
- One WASM instance has one thread and at most 4 GiB, so a large workspace needs several.

### The command

**Decided on 2026-12-23:** each call is incremental. The server never changes a file; a body that was found is printed. A program that is not proven is refused; `--allow-unproven` writes the module all the same, and the reply still lists what is not proven. All work has fuel, the synth too. A file name is a URL, and `./foo.bend` is short for `file:./foo.bend`.

**Proposed:** `foo.bend:name` for one def; `--fill` for the holes; `--out app.wasm`; `--try` for many candidate bodies in one call; `--why`; `--fuel N`; equal questions at the same time are answered once; replies are short and end with the next step.

### Two syntaxes over one tree

Planned with the owner on 2026-12-25. Each syntax has a parser and a printer of its own. All give one shared tree with no syntax in it, which keeps comments and layout; names, imports, types and the book come from that tree. The file extension picks the parser, and a file may import a file of the other syntax. A syntax changes only how something is written, never what can be said.

- [ ] Decide what the second syntax is: "The syntax to come", or the one with braces.

### Standard library, linter and formatter

- **`std://` and what the solver proposes:**
  - **Generic structural lowering & proof-carrying rewrite rules (zero hardcoded stdlib names):** hardware layouts are driven by *shape*, not stdlib names (0-field enums -> unboxed `i64` tags, 1-ctor structs -> unboxed registers, `List<Word(8n)>` -> packed `ByteSlice` + `v128` SIMD, fixed-width `Word`/`F64` -> native ALU ops), so user types compile as fast as `std://` types. For domain-specific identities (in `std://` *or* user libraries), modules attach **proof-carrying rewrite rules** (GHC `RULES`, backed by a checked Bend2 `{lhs == rhs}` proof + non-worsening check so `enough_memory` holds and a buggy rule can never miscompile).
  - Reasoning runs over the whole loaded `Book` across all loaded URIs (`file://...`, `ws://...`, `mem://...` in-memory buffers), so a single atomic **Patch proposal** (`List<DefDelta>` + checked evidence `New` | `Equivalent` | `Strengthens` | `Subsumed` | `Refuted`) naturally spans multiple modules/files while only targeting **writable** URIs (never read-only/pinned imports). Proposals are never silently applied: the calling agent decides whether to accept or reject code/proof proposals (and can dry-run them in O(1) via persistent-trie session forks without touching disk), while any proposal touching a `law` requires human acceptance.
  - **`std://` standard library namespace** (`std://base`, `std://eval`, `std://https/...`, `std://ws/...`, collections, etc. — all imported with mandatory aliases and uniform capability policies). In particular, **`std://eval` (Proof-Carrying Mobile Code)** exposes the self-hosted proven checker + supercompiler + sandbox as `Std.eval(ExpectedType, fuel, mem_cap, caps, wire_bytes) -> Result<EvalError, ExpectedType>`: untrusted code + proofs sent over the wire (e.g., player/LLM-generated game spells pinned to a server/P2P fairness `law` via `&fn -> FairLaw(fn)`) are (1) verified by the Bend2 kernel against the host's exact pinned law hashes (rejecting `@unsafe`, holes, and unfilled laws before any code compiles), (2) compiled once and cached by content hash, and (3) executed at native/Wasm speed inside strict `fuel`, `mem_cap`, and `Do` capability bounds—with zero external compiler binary needed on clients, servers, or P2P peers.
- **Step 8b (Surface — Custom-Syntax Frontend + Native In-Session Linter/Formatter):**
  - Incremental custom-syntax CST frontend (`parse_opt_fuel` for lowering/decision trees), plugging straight into the `DefDelta` boundary and printing Step 8a `Patch` proposals back into clean surface syntax.
  - Native first-class in-session linting & formatting built directly on that ONE CST + the Step 8a checker/solver (an equivalent, far faster engine built natively into the session—reusing `../bend-lint`'s directive syntax/grouping and `Finished | Pending` query pattern with zero external linter binary or TCP seam, unlocking provably safe `--fix`, plus an optional, toggleable monotone top-level section-order lint rule (project-configured, e.g. `imports` -> `types` -> `laws` -> `defs`, never bolted into the compiler, whose reorder fixes are provably `Equivalent` with zero cache invalidation)).
  - The checker is always the single source of truth, and each lint/format rule declares its cheapest **`Needs` tier**: (0) syntax/formatter only (CST, spans, written names — runs in microseconds even on broken files without waking the checker), (1) decls/call-graph (resolved canonical names & SCC index from `EngineState`), (2) type-aware (`Show`/`Same`/`Normal`/`TypeOf` queries on cached `TypeRef`s), or (3) proof/synth (verifying `Equivalent` fixes or synthesizing compliant patches). Lint rules query checked types/refuter and feed forbidden-construction constraints back into synthesis.
  - Directives follow `../bend-lint`'s exact syntax and grouping: `# bend-lint: expect-<scope> <rule>@<severity> -- <reason>` (pinned severity, unmet = error), `# bend-lint: disable-<scope> <rule> -- <reason> not-expected-because: <why>` (no severity, unused = warning), scopes `file` / `begin`…`end` (LIFO paired grouping) / `next` / `line`, stacked-directive ordering (`rule` -> `severity` -> `keyword`), and unsuppressible `bend-lint/...` meta-findings.

### The syntax to come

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

#### An alternative: a syntax without indentation, likely better for incrementality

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

## 6. Reference

### Words

- **Backend:** the part that takes a book and gives its WASM module.
- **Book:** the flat list of defs that a file and its imports give.
- **Session:** one run of one Bend program that works in turns with its host and keeps its memory (README 1.3). It is not an agent, and not a call.
- **Store:** what the server keeps: the defs and their answers, shared by all books.
- **First compile:** the compile of a book that the session has not seen. **Edit:** a change of defs in a session, with the compile that follows.
- **Fuel:** a limit on work, given by the caller.
- **Law:** a statement that the owner approved. All other statements are lemmas, also where the source writes `law`.
- **Untrusted compiler:** the TypeScript compiler of the `bend` submodule, with its JS and C targets.

### Choices of the backend that someone may question

- **No Wasm GC.** A heap in linear memory was 2.4 to 8.4 times faster.
- **The fuel is 1000 and is no lever.** From 300 on, the backend's own module is the same.
- **`save` and `load` are functions, not exported globals,** which cost 3.5 to 4.1% of the time in Bun.
- **`Name.is_eq` in `src/Shared/shared.bend` stays slow.** The Lean side pins its text, so the backend has a faster twin that is proven equal.
- **A page of function numbers flips at its border.** Else the numbers would depend on the history of edits.
- **The binary is built in two WASM engines, not in the Lean interpreter,** which is too slow for it.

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

What makes a checker slow, and what helps:

- **Bend compares two terms as they are written, and when they differ it unfolds both to the end.** There it counts a large `Nat` one by one, and walks the linker's tree of 2^21 pages. So write both sides alike, down to the name of a type: `List<&2, Word(8n)>` and a def that gives it count as different.
- **Keep large things variable:** a number, the layout of the memory, the runtime, a depth, a linked program. State the fact for any value, and put the real one in at the end, written exactly as the law has it.
- **Open one def at a time,** in a lemma of its own for variables, and rewrite with it.
- **The Lean kernel keeps values only for closed terms.** An evaluation with no variables needs a def with no parameters; inside a def with parameters its work can double at each step.
- **The Lean kernel sees each instance of a template as a def of its own.** Two defs with the same body, given to one template, give two functions that are never equal there, though Bend finds them equal.
- **`bend -o` must find an example of each `~` argument by itself.** "no model for f~x" means that it found none. State such a premise as one Bool, and begin a def that is given as a `~` argument with a match, not with a rewrite.
- **`chk.sh` can say ok too early:** it trusts a law whose fill is not imported, and it does not check the statements of laws. `bun run bendcheck FILE` checks the statements, and `remaining.sh` tells which open laws a law reaches.

### Changing the backend: what must change with it

- **A primitive:** `Prim`, `Prim.id`, `Prim.row` and a list of names in `Prims/impl.bend`; the lists in `Prims/proofs/ids.bend` and `depth.bend`; a law, a lemma and a line in `Prims/proofs/laws.bend`; and, when it is arithmetic, a row in `Drive/proofs/made_size.bend`. Each loop that its body reaches needs a shape of its own: in a template Bend unfolds the function and leaves only the loop.
- **`Drive.run`:** make the same change in `Drive.fast`. The proof `fast.same` shows a difference.
- **The hash of `World.has`:** do not make it finer. The optimizer makes a block only for a hash that it saw before, so the hash decides the blocks: with a hash of the whole code, the backend's own book got 20% larger.
- **`Code.join` in Select:** it must keep each home that the block itself names, or `Bp.module.prog` is false.
- **An instruction of the plain code that costs more bytes:** the budgets of `Flat/proofs/weight_place.bend` need a new solution of their linear program.
- **The size of the runtime, or `Linked.fits`:** `plain_rt.bend` and `status.bend` in `Build/proofs` evaluate the size, and `status_fits.bend` has a copy of the tests of `Linked.fits` (`Tests`).
- **The collector:** the proof lets `Reg.to`, `Exp.stale` and the choice in `Exp.settled` have any value, so they can be tuned. `Reg.full` cannot: it is the bound of the law on memory. `Rt.gather` must run once in each turn, with the room that the turn asks for; two calls need more memory than the law allows.

### The backend: known limits

- **Very long blocks at fuel 0:** each value that a block binds is a WASM local, and V8 takes at most 50,000 in a function. A chain of about 12,000 projections or lambdas in one term reaches this. The module is right, but V8 refuses it. The plain code is used only for a program that is too large with the optimizer, and no such program was seen.
- **A def with n live variables:** its plain code has about n^2 parts, and about 1,600 of them need more than 4 GB. A template of the optimizer has at most 512 names (`Abs.limit`).
- **A read of an old version of a flat array** takes one step for each later write, until the next sweep. When the memory of arrays is full, new arrays are trees.
- **Not seen in a test, but proven:** the runtime's frames 34 and 35 (the projections of a stored pair with the quantity 2).

### How the compiler may change under the frozen statements

A fingerprint hashes a Lean
statement and each Lean definition that it reaches, never a proof. The Lean laws hold for each
book that the kernel accepts and that has certain defs; those defs are Lean data in
`src/Joining/Generated/`, written by `src/Joining/generate.ts` from the book of
`src/main.bend`. Its `VERSIONS` list is all that is pinned: by full text `Compiler.compile`,
`Bytes.build`, `Bytes.build.of`, `Bytes.are_few`, `Bytes.few.go`, `Own`, the server's `Cmd`,
`Reply`, `Put`, `Live`, with the defs that read and write them (`Cmd.read`, `Reply.put`,
`Choices.put` and others, so `Choice` can have no new case), and each def of `Session/impl`, `Session/spec`,
`Targets/Wasm/Link/numbers`, `Targets/Wasm/Build/spec`, `Incremental/Engine/spec`, `Incremental/impl`,
`Session/Server/spec`; by type only the 16 laws and `Compiler.fuel`. All other compiler code
is free. The steps of a change: (1) change or add Bend code outside the pinned list, and add
no def to a pinned file; (2) prove each law again: `KERNEL=1 FRESH=1 bun tools/verdict.ts`; (3)
`src/Joining/scripts/Trusted.lean` checks that the book still has the generated defs; (4)
`bun tools/selfhost.ts`: the old binary compiles the new compiler, and the result compiles it
again; (5) `Statements.lean`: a line may be added, never changed. A new Lean law needs a new
`VERSIONS` entry and its own generated file, and nothing new of Base. The compiler module
`bin/seed.wasm` is the compiler's own compiled binary: a change of the compiler shows in a
build only after the compiler is compiled again.

### A new machine

```sh
git clone <the repository> && cd bend-bootstrap
git submodule update --init bend        # the pinned commit; never change it
bun install                              # if node_modules is missing
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
export PATH="$HOME/.elan/bin:$PATH"      # Lean 4.34.0 by the repo's toolchain file
lake build                               # about 4 minutes; never `lake clean`
```

### How to build, check and measure

```sh
bun run typecheck                                      # the TypeScript files

bun bend/bend2/main.ts prog.bend -o W/prog.bendtt
bun src/Solver/scripts/book.ts W/prog.bendtt W/prog.book
```

`book.ts` is for development only; its bytes were the Lean writer's on four books. The module
has the names of its defs, so a profile shows them; `rt(10)` and `rt(11)` are the collector,
`rt(25)` reads the input. Bend's checker benchmarks are `bend/bench/checker/<name>/main.bend`.
A book of one def (an edit or a hole) is a `.bendtt` file with that def alone, in the kernel
printer's form (`name : type =` and the body on the next line); a hole is a def with any
body. Keep scratch files out of the repository: a hook refuses an untracked file.

**To measure:** compare two modules in the same minute, the least of five runs. One other job on the machine moves a number by a tenth.

To build a changed compiler without the proofs: `src/Compiler/tests/compile.bend` is the compiler as a program. Make its
book with `tools/compile.ts`. With `src/Compiler/tests/host.ts`, `bin/seed.wasm` compiles that book, and the result
compiles it again. The full proof takes about 10 minutes and 8 GB: `FRESH=1 bun tools/selfhost.ts WORK`.

Proofs rest on the existing defs: a change of what one of them does breaks proofs. Add defs beside them, or change the def
and its proofs together.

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
