# TODO

Neon's plan for the fast, incremental, traceable, multi-agent Bend2 supercompiler.
`README.md` reigns over this file; where they disagree, `README.md` is right.

## The Four Axes

Every piece of work on the supercompiler is judged on four axes: speed, scale, incrementality and traceability. All of it must be proven.

The owner's words on the four axes:

> I WANT a self hosted bend2 supercompiler that supersedes the old one and has first-class support for incrementality, traceability, speed and scale.

> You must treat these religiously: speed, scale, traceability, incrementality.

> Scale, speed, traceability and incrementality are all absolutely necessary and nearly sacred.

> Remember to obsess over speed, scale, incrementality via session and traceability. Am I crystal clear? All of it proven with the decided laws. We want a MIRACULOUS supercompiler.

> Have I obsessively, religiously thought about speed, scale, incrementality and traceability and have I proven all that I could? [...] is a compile miraculously as fast as I could conceive? Have I missed ANY low obvious hanging fruits that I wouldn't otherwise add, but on second thought I actually can because of formal verification gates?

> of course, miraculous likely requires some alien algorithms gated by many human unreadable shit that empirically performs good. so code quality isn't necessary and human readability is only necessary to law statements. the goal is PROVEN statements that define what i want, actually proven.

The goal of this plan:

A **miraculously fast end-to-end Bend2 supercompiler written in Bend2 and proven by Bend2**; with
**incrementality, traceability, scale, and speed** in mind from day 1, with **maximum iterability
for multi-session agents**; with a **custom-syntax synthesizer–refuter combo** (integrating `parable`'s Solver Contract, native in-session linting/formatting, and a rich
capability-secured `std://` standard library—`std://base`, `std://eval` proof-carrying mobile code,
`std://https/...`, `std://ws/...`, collections, etc.). **Obsess over these factors every time for
every component—never let any of them slip.**

PR #12 built the backend. It put the new backend in the place of the proven compiler that was in `src/Compiler/`, and deleted that one. There is no fallback.

The owner's order for the backend's next work:

> The first time to compile thing is unacceptable. The next PR must smash this.

> get delusional while keeping the frozen statements true. Human readability is a non factor and ugly code if proven is more than welcome. First time to compile must be ORDERS of magnitude faster. Aim for at least 10x

> Also, to aim for 10x to 100x

The aim is a first compile that is 10 to 100 times faster. "The frozen statements" are the texts of the 15 laws and of the Lean theorems whose fingerprints are in `src/statements.txt`.

> This thing is supposed to be honed to perfection and delusion by itself (the whole system must)

Whoever reads this file, a person or an agent, is expected to hone the supercompiler without being told each step: to measure, to think of ideas of their own, to build, and to prove.

The lists of tasks in this file are not complete. A reader may think of ideas of their own for speed, scale, incrementality and traceability, and may follow them, also when an idea costs a large rewrite, as long as the frozen statements stay true and the result is proven.

Later, the owner put the speed of compiled programs before the first compile in the order of the work. The first compile keeps its aim and comes second. The reason is in "The speed of compiled programs".

After the dictionary come three regions: the backend, what has no decision yet, and the parser and the solver. The order of the work, by the owner's decision of 2026-12-23: the solver for the questions that need no search, which is the checker; then the tasks "Forks", "Run a def inside the server" and "Many tried changes in one request" of the session server; then the solver's search for candidates, which uses them; then the backend's other tasks. Two parts for reference follow: what exists, and the decisions from before PR #12. The notes, prototype patches and measuring scripts behind the tasks are on the branch `claude/determined-brown-ayy6zi-group4`, in the folder `handover/`; where a task has a note, it names it.

---

## Dictionary

Each term has one sense in this file. An entry says what the thing is, and no more.

- **Supercompiler:** the whole system. It takes source code and compiles it, in many sessions.
- **Parser:** the part that reads source code.
- **Supersolver, also called the solver:** one part under the Solver Contract. It checks, refutes, fills and suggests. A check is a call of it with a question that leaves nothing to search.
- **Backend:** the part that takes a book and gives its WASM module. This is what PR #12 built.
- **Book:** the flat list of checked defs that the backend reads.
- **Def:** one named definition of a book.
- **Module:** the WASM that the backend gives for a book.
- **Session:** a run of the backend that keeps its book and its module between requests.
- **First compile:** the compile of a book that the session has not seen.
- **Edit:** a change of defs in a session, with the compile that follows.
- **Fuel:** how many defs the optimizer may put in place of calls.
- **Law:** one of the 15 statements that the owner approved. All other statements are lemmas, also where the source writes `law`.
- **Frozen statements:** the texts of the 15 laws and of the Lean theorems whose fingerprints are in `src/statements.txt`.
- **Untrusted compiler:** the TypeScript compiler of the `bend` submodule, with its JS and C targets.

---

## The Backend

In this region, the speed of compiled programs comes first, and the first compile second. Each task below is an idea with what is known about it. Numbers were measured while PR #12 was made, unless a line says "estimate" or a section says when it measured. Measure a number again before a decision rests on it.

### The speed of compiled programs

The owner's words:

> The idea is this becomes a general purpose language for heavy games

> Obviously a game writer will write bend and benefit from the incremental compiler but a final compiled game is just runtime

> the goal is as close as possible to c both in parallel and sequential

A compiled game is its module alone, with the runtime that the module holds. What counts for it is the speed of the module's code, its pauses and its memory. How the game was compiled does not count for it.

The measure is C of both kinds, by the owner's word: the C that the untrusted compiler writes, and C that a person writes. The benchmarks of the untrusted compiler, which the supercompiler is to supersede, are in `bend/bench/runtime/`, in its style: `U32`, `Nat`, trees, strings and arrays. The numbers from here to the list of tasks were measured after PR #12, on 4 cores of a Xeon at 2.1 GHz: the module that `src/main.wasm` makes, in bun 1.4.5, on one thread; the untrusted JS in the same bun; and the untrusted C, which `bend -o` builds with clang 18 and `-O3`. Times are medians in ms, of 3 runs for the C and of 3 to 5 for the others. Nobody has measured them a second time. The file of each benchmark gives a small size and a big size, with the checksum of each. The table shows the call of each line, whose size is between the two. The module, the JS and the C gave the same checksum on each line, and at the small size the module gave the checksum that the file gives.

| Benchmark | Call | Module | Untrusted JS | Untrusted C, 1 thread | Untrusted C, 4 threads |
| --- | --- | --- | --- | --- | --- |
| `tree-radix` | `gen(18n, 0)` | 607 | 1,187 | 1,071 | 291 |
| `queens` | `run(17n, 17, 733)` | 256 | 565 | 157 | 56 |
| `symreg` | `run(15n, 42, 32n, 110n)` | 1,539 | 1,401 | 820 | 246 |
| `tree-bitonic` | `bsort(19n, False{}, 0)` | 1,982 | 8,230 | 987 | 559 |
| `lexer` | `batch(20n, 0)` | 4,056 | 16,142 | 811 | 213 |
| `merkle` | its `main` with `18n` for `22n` | 3,864 | 1,231 | 612 | 151 |
| `mandelbrot` | `rend(14n, 51n)` | 4,257 | 1,754 | 446 | 132 |
| `gameoflife` | `batch(14n, 0, 32n)` | 59,629 | 11,617 | 1,157 | 208 |
| `kmeans` | `rbatch(6n, 0, 15n)` | 41,355 | 3,432 | 493 | 180 |
| `editdist` | `batch(8n, 0)` | 28,689 | 2,602 | 53 | 18 |

Against the untrusted C on one thread, the module is 1.8 times faster on `tree-radix`. It is 1.6 to 2 times slower on `queens`, `symreg` and `tree-bitonic`, 5 to 10 times slower on `lexer`, `merkle` and `mandelbrot`, 52 and 84 times slower on `gameoflife` and `kmeans`, and 540 times slower on `editdist`. On 4 threads the untrusted C is 1.8 to 5.6 times faster than on one. The 5.6 is `gameoflife`, and 4 cores cannot give it: the times have that much noise. Against the untrusted JS, the module is faster on 4 benchmarks, about equal on `symreg`, and slower on 5. Each benchmark also has a C program that a person wrote (`main.c`); none was measured. Seven benchmarks were not tried, to keep the measurement short: `nbody` and `raytrace`, which use `F32`; `bfs`, `hashmap`, `histogram` and `terrain`, which use arrays, as `editdist` does; and `tree-matmul`.

On the programs of `src/Compiler/bench/progs/`, which work on bytes and were measured at the same time, the module is ahead of the untrusted C, on its 4 threads, on 6 of 8: 86 times on `word`, 11 on `sort`, 10 on `text`, 6.8 on `tree`, 1.7 on `deep` and 1.3 on `inc`. `rev` is equal, and on `count` the C is 2.7 times faster. The untrusted compiler does not keep a `Word(8n)` in a machine word, and the backend does.

How it was measured: each benchmark got a `main` of README 1.3 that does not read its input and gives the 4 bytes of the checksum, and the module and the JS were timed as `src/Compiler/bench/bench.ts` times them. For the C, an IO `main` took the time of the call with `IO.now`, in the binary of `bend -o`, run with `+RTS --threads 1 -RTS`, and without, which gives 4 threads. The module's time has the making of its instance in it; the C's time is the call alone, in whole ms. The scripts are not in the tree and not in `handover/`: write them again from this paragraph.

- [ ] **Profile `gameoflife`, `kmeans` and `mandelbrot`** in the module. Why they are so far behind is not known. Single `U32` operations are not the cause: 2,000,000 rounds of a loop with one add, mul, xor, shift, div or mod take 5 to 9 ms in the module. A guess, not measured: clang puts the small defs with constant arguments in place of their calls, such as `step_cell(b, 0)` to `step_cell(b, 15)` in `gameoflife`, and the backend keeps them as calls.
- [ ] **Measure the C that a person wrote:** the `main.c` of each benchmark, at the sizes of the table.
- [ ] **Calls on the machine's stack.** The owner said yes to the full version. Written by hand: 2.4 to 2.6 times on recursion in V8, 1.4 to 1.6 in JavaScriptCore; an estimate of 8 to 13% of a compile; modules 10 to 15% larger (estimate). Find out first why JavaScriptCore gains less. The law `layout` has only 128 words of room. (`handover/stack.md`)
- [ ] **Loops with known arguments,** then the decision on a tiered JIT. Prototype, against the tree of PR #12: an interpreter 9.6 times, an expression tree 6.9, an automaton 2.9, a table 2.8, names 1.8. A program that gains takes up to 3 times as long to compile. Ten proof files pass; the others are open. (`handover/known.md`)
- [ ] **Update in place what has one owner.** One test gave about 4 to 5 times for updates of a table. How the backend learns that a value has one owner is open. It changes the runtime's inner proofs.
- [ ] **Arrays.** In the book, an array is a binary tree (`ALeaf`, `ANode`), and each read or write walks it from the root. The untrusted compiler writes an array in place. This is the 540 times of `editdist`. It needs the update in place.
- [ ] **The longest pause** is one full collection. Each module has the collector that the backend has. The only number is from the backend in a session: one collection moves 5.5 million words, in the most expensive edit of a book of 11,690 defs. No time is known for a module. No design yet.
- [ ] **Floats and SIMD.** Not measured: no program with `F32` went through the backend.
- More ideas for the speed of a module are under "Tentative": a self-call as a loop, and loops that build a list in order.

### Native code, threads and the GPU (Step 9)

The owner moved this step up from the end of the plan. It belongs to the speed of compiled programs: a module has one thread and no GPU. No order is decided between this step and the tasks of the section above. The text of the step is from before PR #12 and keeps the words of its time.

- **Step 9 (100% Proven Composite Native + GPU Backend — Zero Unproven Targets):**
  - **Formalized GPU (`src/Spirv/` + `src/Ptx/`):** formalize pure data-parallel subsets of **SPIR-V** (universal GPU target across Vulkan / Metal / DX12 / WebGPU — NVIDIA, AMD, Intel, Apple Silicon) and **PTX** (NVIDIA's CUDA ISA, backed by NVIDIA Research's formal PTX memory model, for direct CUDA execution with zero Vulkan translation) in Bend2 (disjoint buffers indexed by invocation/thread ID, zero locks/races — much smaller than `src/Wasm/`) and prove the same 4 `README.md` 2.5 laws for `on simt(gpu):` kernels. Large buffers stay GPU-resident behind opaque `GpuBuf` handles across `Do` turns to avoid copy overhead.
  - **Formalized Native CPU (`src/X86/`):** adapt an **x86-64** formal subset from `anthropics/rattle`'s Apache-2.0 `x86-model/` (avoiding any unproven C compiler in the trust chain), delivering real OS threads (`fork_join(cpu)`), native SIMD, and direct zero-copy DMA submission into Vulkan/SPIR-V alongside the already-proven Wasm 3.0 host target.

### The first compile

The aim: 10 to 100 times faster. Today a first compile takes about 0.5 to 0.6 s for each MB of book, on one core: 1.6 to 1.9 s for the backend's own book of 3.2 MB, and 5.2 to 6.2 s in a session for a book of 11,690 defs. The profile is flat: the collector takes about a fifth, comparing and hashing names about 16%, and loading the book 13 to 26%. The ideas below that are measured give about 3 to 6 times together, on 4 to 8 cores. That is less than the aim. The rest must come from ideas that nobody has measured, in this list or not.

- [ ] **Profile a first compile** by phase and by def, on three books: the backend's own, a book of about 1,000 defs, and one of 10,000. Pick by the numbers.
- [ ] **Start from a saved session.** The idea: a host keeps a saved session for each project, restores it, and sends only the defs that differ. A restore took 0.09 s for the backend's own book, where its first compile took 2.1 to 2.4 s. `src/Session/host.ts` can save and restore a session; what is left is to keep one for each project. The laws allow any requests before a compile, so this needs no new law. That a restored session goes on as before is tested, not proven.
- [ ] **A store of what the optimizer made, by content,** that can ship with the standard library. A first compile of known defs is then a lookup.
- [ ] **One book on several cores.** Most of a first compile is work on one def at a time; two measurements put that share at 81% and at about half. Estimate: 2 to 3.4 times.
- [ ] **Names as numbers.** Give each name a number once and compare numbers. Large, because proofs use names as keys. Short names inside the backend gave an upper bound of 11 to 22%. The table of names as trees gave 1.4 to 3.2%, and 2.7 times for a def with 500 rows. (`handover/prims.md`, `handover/optimizer.md`)
- [ ] **Update in place** the backend's own tables (see "Update in place what has one owner").
- [ ] **The backend's own tables as flat memory,** and **a reader that makes no cell for each byte of input** (a twin that is proven equal to the pinned reader). SIMD has nothing to work on until text is flat.
- [ ] **Specialize the backend's own loops** for their known arguments (see "Loops with known arguments").
- [ ] **Cheap code first, optimized code later.** This needs a new law, which the owner must approve. Fuel 0 is not that cheap code: it costs more than twice what fuel 1 costs.
- [ ] **Two small defs that cost 111 KB of code:** `Ctor.sort.u32` and `Pack.u32` match on the literal `32n`. With a comparison: module -3.3%, the backend's own compile -2.5%. (`handover/literal.md`)

### The other tasks that have a decision or a design

- [ ] **Scale: the memory of a session after an edit that makes nearly all sides again.** A session of 11,690 defs holds 673 MiB after its first compile, and 1,009 MiB after two such edits. A WASM memory never gets smaller, and it ends at 4 GiB: by a straight line that is about 70,000 small defs after a first compile, and about 47,000 after such edits. The second collector patch (`b42a1d4`: the old space may grow by half before its next large collection) gives 152 MiB of the rise. It saves about 7% of the time of each of those edits, which is 0.6 s of the 15.3 s that the 200 edits take, and nothing that shows elsewhere (one run each). The other 184 MiB come without it; where they come from is not known. Take the rule out or put a limit on it, and find the rest. A saved session has 558 MiB with the rule and 481 without. The owner kept the patch in PR #12 and put this task next.
- [ ] **Lists of bytes as cells of 7 bytes and a link.** Prototype: a compile takes 23% less time, a load 44% less, the memory is half, and the hash of the input is 8 to 16 times faster. An address and a count over shared blocks is ruled out by a counterexample: either the memory law becomes false, or a collection writes more than it reserved. Two losses are open: programs that make short texts and drop them, and 4 KB more runtime in each module. (`handover/bytes.md`)
- [ ] **The binary's book in the order of the names.** The owner said yes. Then `src/main.wasm` depends on the backend's code alone, and a change of proofs never changes it. That holds as long as `src/main.bend` imports `Compiler/impl.bend` first, because Bend numbers the copies of a def as it meets them. The fingerprint of `prune_gives` changes. (`handover/prune.md`)
- [ ] **Scale: an edit of a def that nearly all others use** makes them all again: 7,688 sides and 5.4 to 8.7 s in a book of 11,690 defs, which is as long as its first compile. No law covers it, because the group is touched.
- [ ] **Edits.** A median edit takes 2 to 11 ms, and 95 of 100 edits take at most 0.11 s. The optimizer on the one edited def is about half of a median edit, and names 13 to 15%. To measure edits: `bun src/Compiler/bench/edits.ts COMPILER.wasm`, where `COMPILER.wasm` is a binary of the backend (`src/main.wasm` when it is left out); compile each server with the backend of its own tree; give the sum of the edits beside the median; use more than 20 different defs. (`handover/edits.md`, `handover/engine.md`)

### Many sessions at once

> the multiagent thing; agents will write whatever syntax I come up with, just to be clear. They wont directly interact with the compiler itself

> The supercompiler itself of course will be the thing that takes source code and compiles and whatever at multinsession. I hope thats clear?

One supercompiler serves a swarm of agents. An agent writes source code and never speaks the session's requests. The session server is a part of the backend, and the parser is what turns source code into its requests.

The end state has no TypeScript. A host only runs the binary, passes bytes to it and stores bytes for it.

- [ ] **Forks:** one server holds many lines of edits of one book.
- [ ] **A request never takes longer than its sender allows.**
- [ ] **Merge a fork** into another line.
- [ ] **Tell what an edit touches.**
- [ ] **Many tried changes in one request,** each in a fork.
- [ ] **Run a def inside the server,** for small tests, without a new module in the host.
- [ ] **Write the protocol down, and one host for it.** The rules that a host must follow are in `handover/engine.md`.
- [ ] **Measure what one tried change costs from end to end.**

---

## Tentative

Ideas without a decision. Each needs a measurement, or a second one, before any proof.

- The collector packs byte cells while it copies them: -10.8% of a compile in a prototype. It needs the cells of 7 bytes first. (`handover/runtime.md`)
- An address and a count for a text that no other list shares, as a later form of the lists of bytes. The counterexample above is only against shared blocks. (`handover/bytes/blocks.md`)
- A self-call as a loop: 1.7 to 2.1 times on small loops; on a compile two measurements disagree (none, and 4 to 8% less). Branch hints: two measurements disagree. `fix` in the code generator: modules 1.0% smaller. (`handover/stack.md`, `handover/emit.md`)
- In the optimizer: a pair of the two parts of one name as that name (-3.1%, the prototype is not exact); the hash of a template computed once (-0.4%); a smaller look for loops (it costs 80 KB of the module); `Body.limit` 20 or 24 (a faster compile, slower code); the hash of the code after a call, which is quadratic only for many equal calls in a row. (`handover/drive.md`, `handover/optimizer.md`)
- Loops that build a list in order, such as map: a loop that fills the tail later could give 3 to 4 times (estimate).
- A search for better choices of the optimizer outside the compile. The laws hold for every log.
- Arithmetic: `U32.log2`, `ctz` and `popcount` as one instruction each; words of 33 to 64 bits; shifts by constants as one shift. (`handover/prims.md`)
- One copy of functions that are equal: 75 KB in one module that was measured.
- Edits: an undo that keeps the tables from before the last edit; a small module with only the changed functions, which needs a new law. (`handover/engine.md`, `handover/small-module.md`)
- Tools for the trace: a tool over the replay of a log that says in which block a choice was made, where a constant was put in place, and which defs were taken as machine arithmetic. The trace has no times and no memory.
- What could be proven and is not: a bound on time; that each function in the table of machine arithmetic is recognized; that the counts in the reply to `W` are right; that an edit sends only pieces that changed; that a session after `save` and `load` goes on as before.
- The Lean kernel gives 400,000,000 steps to each single comparison. Four defs stand at 283 million; the next is at 70 million. (`handover/kernel.md`)

---

## The Parser and the Solver (parable's Solver Contract)

The solver is also the checker: one part, asked for a candidate or for a counterexample. A check is a call of the solver with the parameters that need no search. The text of the steps below is from before PR #12 and keeps the words of its time.

The owner's words on the solver:

> Swarms can be composed of dumb bots who cant reason well hence "more than one failure at a time" and "alien algorithms" and very important a synth/refute as part of the feedback loop which can suggest changes to anything: laws, defs, etc.

> I cant stress this enough: the feedback loop for swarms must be pristine.

> And the solver likely needs to be the fastest most scalable of all components.

> Left alone, the supercompiler should be able to itself fill defs and possibly even complete programs from the laws alone; agents step in when the solver fails at it.

> Whats interesting is linters could provide proven-equal safe changes.

> I would like my own checker to reason about floats; which is the first difference from normal bend i suppose.

The owner's decisions of 2026-12-23 on the solver:

- `unknown` is allowed, and no law speaks of progress. Measure the share of the questions that get an answer.
- The solver gives three kinds of output. A fact is a `found` or a `none`, and it is proven. A hint comes with `unknown`, and it is not proven. A suggestion is a change to source with its evidence: an agent takes it or not, and a change to a law needs the owner. Only facts go to the backend.
- A certain answer implies the theory of `bendtt.lean` (`Book.WellTyped` and `Book.Live`), not its function `Book.check`. That function refuses for fuel what a faster algorithm can accept.
- The Lean verdict accepts the book of the first solver once. From then on each solver checks the book of the next one, and the Lean verdict is an option. This needs a new step in `README.md`, which only the owner writes.
- The solver is one part under the Solver Contract (`src/solver_contract/`, the files of `parable`): one domain, the four operations, and one `Meets(domain, solver)`. A position of the domain is a def's name and a claim, Proven or True (`src/Solver/spec.bend`). A world gives the bodies of the open defs, which are the holes.
- Proven: some defs of the filled book, the def among them, are a book of their own in which each def is typed and live. The typing rules are Bend types, rule for rule from `bendtt.lean` (`src/Theory/impl.bend`), not a copy of the kernel's algorithm, so that any algorithm that can show a typing gives a certain answer. The live check is the kernel's function (`src/Theory/live.bend`).
- True: the def's type has no counterexample. A counterexample is typed arguments at which the type is an equation, and two different plain values that `Eval` gives for its sides.
- The three laws, whose statements are all that the owner reviews of this work: `Meets(domain, solver)` in Bend2; in Lean `proven_is_well_typed` (a proof of Proven gives a part of the book, with the def in it, that is `WellTyped` and `Live`) and `counter_has_no_proof` (a counterexample says that no well-typed, live book that holds its defs has a proof of the type). A too wide rule of the theory makes the first Lean law unprovable; a too narrow one only gives more `unknown`.
- Each `none` on a True claim comes with a counterexample, which the page lists. The contract's `none` is a function, and Lean reads no fact out of a function.
- Nothing is written in an easy form first, and the work of a proof is no reason for a weaker design. Where the meaning is a function, as the live check, that function is also the solver's code. Another algorithm for the same job comes only with a measured gain and a proof that it is equal.

The work, in the order that its parts need each other. Packages 2 and 3 and the search of 5 can run at the same time.

- [x] **1. The theory, True and the domain** (`src/Theory/`, `src/Solver/`). `Meets` holds for the domain with the solver that says nothing.
- [ ] **2. The two Lean laws.** Their statements are approved. They come before the large Bend2 proofs, so that an error in the theory shows early.
  - **The Bend copy of the theory is the kernel's theory, in both directions.** For evaluation this is proven: `version_steps` (`src/Eval/EvalSteps.lean`) says that the Bend version of Eval reaches a term in n steps exactly when the kernel's Eval does, on the data forms of the reader and writer (`Form.term`, `Form.defs`, `term_inj`, `book_inj`, `read_write`). The same is to be proven in Lean for each relation that the supersolver's domain is written with (`src/Theory/impl.bend`, `src/Theory/live.bend`): a closed Bend term of the type `Par<ds, a, b>` is in the book exactly when the kernel's `Par bk a b` holds, with `ds`, `a`, `b` the data forms of `bk` and the two terms; and so for `Pars`, `Conv`, `Fits`, `Typed` and `Def.Typed`; and the Bend live check gives what the kernel's `Book.Live` says, as an equality of two computations. One direction reads a Bend proof as a Lean derivation; the other builds the Bend term from a Lean derivation, rule by rule. The rules were copied one for one, so a rule that was copied wrong shows as the case that does not prove.
  - Then the two laws are corollaries: a proven def is well typed and live by the left to right half for `Typed` and the live check.
  - **The statement to freeze, which does not exist yet:** for the supersolver's compiled module in a session, a reply "found" for the def `k` of the book `ds` means that the kernel's theory has a well typed and live book that holds `k`. It joins the backend's law of sessions, `Law.Meets`, and the first of the two laws.
- [ ] **3. The lemma library in Bend2:** substitution, reduction, conversion, and the substitution lemma for typing. `src/Theory/proofs/par.bend` has the first facts. Next: reduction under each term form, and that each step of `Eval` is a reduction, which lets the solver convert by running compiled code.
- [ ] **4. The checker,** written for speed from the start: an environment machine, hashed terms, compiled evaluation of closed terms. It is proven once, and checks no certificate at run time.
- [ ] **5. The refuter:** an untrusted search, and a proven replay of the one counterexample that it finds.
- [ ] **6. The session:** exact read sets for each def, a store by content, and the laws "incremental equals fresh" and "an untouched read set is not checked again".
- [ ] **7. `Meets(domain, solver)`** over all of it.

The JS checker to beat, on this project's cloud machine, one run each, with the parse: Bend's five checker benchmarks (`bend/bench/checker/`) take 0.8 to 2.2 s, for sources of 0.06 to 5.67 MB (`defs_12800`: 2.47 MB in 0.8 s). The backend takes 0.5 to 0.6 s for each MB of book today, so a cold check on one core is the hard case. Edits, all cores, a store by content and refutation are where the JS checker has nothing.

The state of the supersolver on 2026-12-23. Its code is in `src/Solver/` (`impl.bend`: the contract's four operations, a page whose rows have a verdict, hints and reads, and the edit as an added operation; `Terms/`: its own terms with a def as its index and a label with its hash, the live check, an evaluator in one loop, conversion and fitting, quote, and the typing rules) and `src/supersolver.bend` (the session program). It answers `found` for a question that asks defs to be proven when they check, and `unknown` with a hint for all else. No proof of this code is written, so no answer is certain yet. Not written yet: the search for a counterexample, open defs, suggestions, the call of compiled defs, and the proofs.

The measurements, on this project's cloud machine, on one core. The supersolver accepts each of the 113,064 defs of Bend's five checker benchmarks (`bend/bench/checker/`).

| Cold run | `defs_12800` | `generics_3200` | `proofs_3200` | `compute_1600` | `trees_400` |
| --- | --- | --- | --- | --- | --- |
| Defs of the Core book | 21,350 | 32,017 | 25,614 | 3,249 | 834 |
| The supersolver: read the book, make its terms, check each def (three runs, before the log of reads) | 0.49 to 0.52 s | 0.76 to 0.90 s | 1.82 to 2.32 s | 1.90 to 1.98 s | 2.73 to 3.03 s |
| The JS checker, load and check (four runs in one process) | 0.63 to 0.94 s | 0.78 to 0.90 s | 1.62 to 2.23 s | 1.06 to 1.21 s | 1.63 to 1.71 s |
| The JS check alone | 0.34 to 0.47 s | 0.46 to 0.53 s | 1.03 to 1.35 s | 1.01 to 1.14 s | 1.62 to 1.70 s |

In the session (`src/supersolver.bend`), with the log of reads and with labels as numbers, one run: keep the book 246 ms and ask all 489 ms on `defs_12800`, 901 ms and 2,563 ms on `proofs_3200`. The log of reads cost 14 to 23% of "ask all" when it came in; labels as numbers then took 26 to 29% off on `defs_12800`, and nothing on `proofs_3200`, where conversion does the work.

An edit, in the session: a def is sent again under its name, and the supersolver asks again the def and each def whose last check read what changed. 40 edits on each book: on `defs_12800` one def is asked again, and the median is 0.08 ms; on `proofs_3200` about 6 defs are asked again, and the median is 0.64 ms. The slowest edits take 17 to 66 ms; the cause is not measured, and a collection is the guess. The JS checker does its whole check again after an edit, so the factor at the median is about 4,400 and about 1,600. An edit that changes the type of a def with users asks the def and those users again, and the edit that puts the type back makes them all found again. The command R gives the trace of a def: each def whose type or body its last check read.

A saved session (the host's `getSnapshot`, after "ask all"): 120 MiB for `defs_12800`, whose book has 3.7 MB, and 329 MiB for `proofs_3200`. A restore takes 74 to 84 ms and 226 to 239 ms, and the first edit after it 17 to 22 ms and 36 to 42 ms. So a known project opens in about 0.1 s and 0.27 s, where the JS checker's load and check take 0.63 to 0.94 s and 1.62 to 2.23 s. Most of a saved session is memory that the session no longer uses: dropping the book from the compiled instance and the names from the labels took off only 20 and 61 MiB. A module has no way to collect and then give memory back before a save; this is the backend's task on the memory of a session.

Proofs by computation (`compute_1600`, `trees_400`): the supersolver's own evaluator is 2 to 3 times behind the JS check. A prototype outside the tree compiled a benchmark's defs once with the backend and passed the comparisons in as data: compile 0.12 to 0.19 s, run 0.04 to 0.07 s, every answer right, against 1.0 to 1.7 s. So the supersolver is to hand a call of a def on plain data to the compiled def. A module cannot run code that it made, so the host loads it; the owner agreed that the solver's law may rest on README 1.6 there, in the form "for a response that is what the module gives". This is the one change that the backend's side needs for the supersolver.

On a cold run on one core, the reader alone takes 0.13 s on `defs_12800`, where the JS check alone takes 0.34 s, so a cold run that reads the book cannot be more than about 3 times ahead of it. Edits, compiled defs, all cores and a store of results have no such limit.

The meaning's live check on the book as a list (`src/Theory/live.bend`) took 183 to 214 s on `defs_12800`, because one lookup of a name in the list takes 4.4 ms: this is why the supersolver has its own terms. Each function on these terms must be proven to give what the meaning gives.

What "proven" means, since the laws were written (`src/Solver/laws.bend`; `SOLVER.md` is the hand-over): the domain asks for a set of defs in which each def is good, so a def is proven only with each def that it rests on. The supersolver gave `found` on the def's own check alone before; that was wrong, and the statements showed it. Now a proof walks the defs that the checks read, with a memo of what is proven and of what is not, and an edit gives each def that rests on the edited one to ask again. On `defs_12800` one def has 21,168 of the 21,350 defs resting on it: an edit that breaks its body makes each of them unknown, and the edit that mends it makes each of them found again, in 0.2 to 0.3 s for each of the two (a module of the development loop, on a machine with other work). The same two edits hung before the memo of what is not proven.

Proven so far, in Bend2: the laws of the table by index (`src/Solver/Terms/proofs/table.bend`), and that the solver's shift, substitution and instantiation give the meaning of what the kernel's side gives (`src/Solver/Terms/proofs/subst.bend`, with the meaning in `src/Solver/Terms/meaning.bend`). The proof of the table's laws found that a set past the index 2^64 changed nothing; the set has no such limit now.

A first refuter runs before each search for a body: small closed values of the types of a law's variables, at which the two sides do not convert. `not(b) == b` comes back with `x0 = (.False, ())` in 1.1 ms (the development loop's module). It is a hint until the check of a counterexample is written.

A profile of a cold check on `proofs_3200` (`SOLVER.md` says how to take one): no function has more than about a tenth of the time. The checker keeps types as terms, so each use substitutes, shifts and quotes; the JS checker keeps them as values. The typing rules on values are in work.

By the owner's word of 2026-12-23, speed and scale come before the proofs: the cold check must be ahead of the JS checker. The steps: the typing rules on values (in work); compiled defs in the check (in work); all cores; no hash of a name for each question, and one pass over the labels when a book is kept; less memory for a session.

The typing rules on values are in (`src/Solver/Terms/check.bend`): the scope holds each variable's type as a value, and no rule substitutes, shifts or quotes on its way. Against the checker before it, the replies are the same on 380 edits with right and wrong defs over the five books, on each def of the five books, and on the fills of the laws file. One hand-made def with a let differs (the new checker accepts it; the kernel's function refuses it by a reading of its code): to be settled against the theory. One session, a module of the development loop, one run, on a machine with one other job, in ms, keep the book and ask all: `defs_12800` 202 and 446 (the JS checker's load, then its check alone: 290 to 470, then 340 to 470); `generics_3200` 325 and 597 (JS: 320 to 370, then 460 to 530); `proofs_3200` 571 and 1,066 (JS: 590 to 880, then 1,030 to 1,350); `compute_1600` 76 and 1,359 (JS: 50 to 70, then 1,010 to 1,140); `trees_400` 11 and 2,411 (JS: 6 to 8, then 1,620 to 1,700). So one session is level with the JS checker on the first three and behind it on the two books of proofs by computation, which wait for compiled defs. An edit that breaks or mends the def that 21,168 defs rest on: 115 to 137 ms.

With four sessions and the typing rules on values, the whole time of the processes with their start, two runs: `proofs_3200` 1.41 and 1.48 s (JS, load and check: 1.62 to 2.23 s); `compute_1600` 0.69 and 0.69 s (JS: 1.06 to 1.21 s); `trees_400` 0.94 and 1.14 s (JS: 1.63 to 1.71 s); `generics_3200` 0.89 and 0.98 s (JS: 0.78 to 0.90 s); `defs_12800` 0.75 and 0.77 s (JS: 0.63 to 0.94 s).

Where the time of keeping a book goes (`proofs_3200`, one profile): the lookups of names 29% (the hash of each name of a def and of a label, and the walk of the trie), the collector 17%, the read of the input 12%, the reader of the book 14%.

Compiled defs for proofs by computation, measured end to end outside the session (`src/Solver/scripts/computebook.ts` and `compute.ts`: a stand-in in TypeScript for the session's side, and the host). Once for a kept book, a compute book is compiled: each def that is not opaque, and a `main` that is a stack machine with a comparer for each type; a request is bytes that build the two closed terms and name the type, and the answer is one byte. A term with a variable, a λ, a dead argument or a type with no comparer goes to the interpreter, and so does a request with no response. Two runs, books of the development loop: `trees_400`, compile once 87 to 93 ms and all 800 comparisons 33 to 34 ms (the interpreter: 2.44 to 2.47 s; the JS check alone: 1.6 to 1.7 s); `compute_1600`, compile once 864 to 998 ms and all 1,600 comparisons 43 to 46 ms (the interpreter: 1.92 to 2.07 s; the JS check alone: 1.0 to 1.1 s). Each of the 2,400 answers is the interpreter's; no false comparison was tried. The compile takes about 0.5 ms for each def, which is the whole cold time on `compute_1600`. Not written yet: the session's side in Bend (the writer of the compute book, the requests from the conversion, the read of each def that a request can reach, so that `found` waits for them to be proven), and a time limit in the host.

Compiled defs are in the session, in a first phase. A def of the form `k : {a == b : T} = {==}`, with closed sides made of defs, labels, pairs and calls with no dead argument, is not run by the interpreter: it owes its comparison. The session sends the comparisons that a command owes to the host in one request, gets one byte for each, and settles which defs are proven (`Solver.owing`, `Solver.owed`, `Solver.settle`). A def is proven only with each def that its two sides and its type can reach. No answer, and each other comparison, goes to the interpreter as before. The session writes the compute book and each request itself, in Bend (`src/Solver/Terms/compute.bend`); the host only compiles the bytes that it gets and runs them on the input that it gets, with a time limit for a run. No law covers this path yet. Tested against the module before it, with the path on and off: the same replies on each def of the five books, on the 380 edits, on the laws file, and on 140 new one-def edits of the two books of computation, of which 60 are false and were refused.

One session, cold, keep the book and ask all, two runs, a module of the development loop: `trees_400` 16 and 202 to 214 ms, where the JS checker's load and check take 1.63 to 1.71 s; `compute_1600` 87 and 410 to 414 ms, where they take 1.06 to 1.21 s. The other three in the same runs: `proofs_3200` 609 to 634 and 1,224 to 1,253 ms (JS: 1.62 to 2.23 s); `defs_12800` 240 to 250 and 473 to 553 ms (JS: 0.63 to 0.94 s); `generics_3200` 366 to 388 and 656 to 661 ms (JS: 0.78 to 0.90 s). An edit of the arms of a type had become slow (868 ms with the path off, where it took 7 ms), since each law at that type was a direct user of the type's bodies; a comparer's answer does not hang on the type, so those reads are reads of types now, and the edit takes 7 to 9 ms. With the compute book written by the session, one run: `trees_400` 39 and 190 ms; `compute_1600` 113 and 359 ms.

More speed for the ask of all defs, measured by the least of five runs in one minute on a loaded machine, keep and ask in ms, before and after: `generics_3200` 347 and 664 to 339 and 556; `defs_12800` 235 and 471 to 236 and 398; `proofs_3200` 587 and 1,199 to 592 and 1,067. What gave it: the name of a question needs no hash when the def at the question's position has that name and no name is doubled; less bookkeeping for each read (the users of a read are kept as a list and put in the table at the next edit). Keeping a book did not get faster: a closure-free walk of the trie of names gave nothing, and the labels are still hashed twice. The closed check of each def, new on the same day, costs about 6% of a cold check; it is to be computed where the terms are made.

All cores, the first measurement (`src/Solver/scripts/shards.ts`: several sessions keep one book, and each asks one part of the defs, with the command A; each session proves what its part rests on itself, so an answer means what it means in one session). The whole time of the processes, with the start, on a machine with four cores where two other jobs ran, one run: `trees_400` 3.73 s with one session and 0.96 s with four (the JS checker's load and check: 1.63 to 1.71 s); `compute_1600` 1.90 s and 0.96 s (JS: 1.06 to 1.21 s); `generics_3200` 1.39 s and 1.08 s (JS: 0.78 to 0.90 s); `proofs_3200` 2.77 s and 2.33 s (JS: 1.62 to 2.23 s); `defs_12800` 0.78 s and 0.92 s (JS: 0.63 to 0.94 s). Each session keeps the whole book, so the time to keep a book is the floor; and on `defs_12800` each def rests on most of the defs before it, so the last part does nearly all the work.

The synthesizer is a facet of the supersolver, as the checker is. Its first code (`src/Solver/Terms/synth.bend`, with `Solver.fill` as an added operation and the commands F and S of the session program) looks for a body from the type alone: a λ, a split of a datatype argument, `{==}` when the sides convert, a rewrite, a pair, a label, a variable that fits; fewer splits first, at most 3, and at most 2 rewrites on a path. The equation of a rewrite comes from a rule: a variable of the context, a law of the book above the def, or the def itself at an argument that came out of a split of that same argument, which is the hypothesis of an induction. A side of the rule is matched with a part of the goal, so no arguments are guessed; the compiled instance keeps, for each def, the laws that speak of it. Each try at an equation takes one unit of work, and the search stops when its work ends. A body with no hole counts only when the supersolver's own check accepts it, the live check with it. The other replies are hints: a body with holes, with each hole's goal as the statement of a lemma; and a body with no hole that the check refuses. No suggestion changes the kept book: the code changes only when the caller sends an edit.

Measured on a small file of laws, one run. Whole, by cases: laws on Bool and on an enum of three, 0.1 to 0.6 ms each. Whole, by induction: `add(n, 0) == n` in 0.9 ms, `add(n, succ(m)) == succ(add(n, m))` in 1.2 ms, the associativity of `add` in 1.0 ms. The three bodies went back as edits, through the Lean writer of books, and the supersolver's check found each proven. With the first two in the book, the commutativity of `add` came back whole in 4.5 ms: the hypothesis of the induction and the two laws as lemmas, with two rewrites one inside the other. It came back refused while its arguments could be used once only: the proof uses each twice, so the statement needs `+` on them. A false law comes back in part, with one hole.

On every def of a benchmark, from the type alone, at most 200 units of work for each def: `proofs_3200`, a whole body for 12,805 of 25,614 defs, a refused one for 3,205, a partial one for 9,604 (1,066 of them stopped for work), in 23 to 28 s. Before the match of rules with the goal: 10,672 whole in 57.5 s. With no rewrite at all: 5,334 whole in 6.3 s. `defs_12800`: 21,337 of 21,350 whole in 0.18 s. `generics_3200`: 25,606 of 32,017 whole in 0.63 s. For a def that is a program and not a law, the type alone says little: the body that comes back is any term of the type.

Not written yet: the hole as an open def of the instance with the body as the witness of `found`; the work limit as an argument of the caller, and rounds; a memo of goals; a refutation on small inputs before the search, which also gives a counterexample for a false law; tests that cut a candidate; the suggestion to put `+` on an argument when the refused body needs it; rewrites under a binder and at parts that show only in a full normal form; a goal made more general when the induction is stuck.

The owner's points of 2026-12-23 on the synthesizer: a partial suggestion is a big lever; what the session learns is to make the next search cheaper, with general code found by anti-unification and erasure (a general sorter inside a network module); and one principle for each facet: work in rounds until nothing changes or the fuel ends, and say which of the two it was. One structure for many defs at once, in each facet and in the backend's optimizer: a tree whose nodes each hold a summary of their chunk (a hash, the union of the reads, what the tests decide), so that a question that the summary answers skips the chunk; the grouping of the source (file, module) is the first guess of a chunk, and the parser is to keep it as data beside the flat book. A law to add to the three: the answers after an edit are the answers that a fresh start on the edited book gives. The synthesizer needs no law of its own, since the check accepts each body that counts.

What a survey of program synthesis found (the numbers are the authors' claims; nothing was run). SupGen's public parts (its author's small evaluator and notes; no paper and no source were found) show that the idea does not need interaction nets: a lazy tree of candidates with holes, where a choice is made only when a test needs it, and a test that fails before it reaches a hole cuts each way to complete the candidate. Canonical gives the discipline for the search by types: normal terms only, a hole refined to a head applied to new holes, the most constrained hole first, and deepening on a budget. To carry over from `tools/bend-synth`: goals keyed by a bounded normal form, the index of lemmas by the head of their conclusion, the refutation on small inputs before a search, and "out of fuel is no refutation". For general code inside domain code: a hash of the shape of a def, with each name that it reads as a slot, finds near copies in one lookup, and first-order anti-unification of the defs of one shape gives the general def. Rattle (an Anthropic research preview, by the survey's reading) adds one idea that fits: the agent gives the list of lemmas for a search, and a search that worked prints a cheap call that replays it.

What a survey of Bend's own repository found for the checker (the numbers are the authors' claims): compare the arguments of two calls of one def before the unfold, with a limit; remember the pairs already compared in one conversion, with a fast lookup; a cache for each def by what its check read, which Bend merged, and which is the supersolver's log of reads; do not reduce a bound value that is used once. Not to copy: the JS checker accepts eta and the kernel does not (the supersolver gives eta as a hint with a suggested fix, by the owner's decision); a conversion that keeps state changed a later verdict; two spines of different length compared as equal in a draft.

`bend -o` runs the JS check itself. So from source text to an answer, the solver is ahead of the JS checker only with a parser of our own; without it, it can be ahead on the same book, on edits, on all cores and on refutation.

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

What PR #12 found for these two parts:

- [ ] **When Std replaces Base, move what the backend knows of Base.** The backend finds 87 functions of Base by name, compares their bodies exactly, and gives machine instructions for them. It keeps numbers in a machine word when their constructors have the names of Base's number types. A def that does not match is compiled as ordinary code: right, but slow (one U32 division takes 267,492 instructions in place of 17), with no failure that shows it. So point the table at Std's functions, and prove again the lemmas of those whose body is different in Std. The text of Step 8a above asks for no names of the library in the backend; what was built uses the name only to find a def, and the exact body to accept it. (`handover/prims.md`)
- [ ] **Facts on types for the backend.** By the owner's later word of 2026-12-23, this is in the supersolver's PR, with the backend's change for the memory of a session (collect, and give memory back before a save), which the owner allowed the same day. The backend reads a def's term and drops its type, and its proven law `no_wrong_result` holds for each book that it compiles, also one that is not well typed: so the backend must not assume what only a typed and live book has. With the supersolver's facts it could.
  - **What a fact lets the backend and the optimizer do.** A value of quantity 1 is used at most once, so it has one owner: update it in place, and free it with no collector. An argument of quantity 0 is erased: do not pass it or store it. A term of a type is always one of the type's constructors: drop the test for the other cases, and what only a stuck term needs. A value stays in a range: a narrower number (this needs a reasoner on intervals, which does not exist). For the optimizer, a proven fact is a rewrite that it may apply; a fact that is not proven stays a suggestion.
  - **How, with no change to a proven statement.** Do not change today's compile so that it trusts the types of the book: that makes `no_wrong_result` false, and so needs a new hypothesis in a frozen statement. Add a second entry: compile a book with facts, which does what today's compile does when it gets no fact. Then add a law: when the facts are true of the book, no wrong result. The supersolver's Lean law (a proven def is well typed and live in the kernel's theory, `SOLVER.md`) gives that hypothesis from a `found`. The laws on incremental compiles (`incremental_equals_fresh`, `an_untouched_group_is_not_optimized_again`) need a matching added law for the new entry, since a type that changes in one def changes the facts of the defs that use it; this was not checked against all 26 frozen statements.
  - **In the supersolver's PR:** the type of a fact and the statement of the law that each fact is true (`Law.Fact`, `src/Solver/laws2.bend`), the second entry of the compiler, its added law, and the first use of a fact.
  - **Measured so far:** only the tests that never decide anything, with an upper limit of 19.7% of the cycles of a compile. Ownership is not measured; the collector took about 12% of a cold check of `proofs_3200` in one profile.
- [ ] **Literal patterns.** A match on a literal such as `32n` becomes one test for each unit, and the cost grows with the square of the literal. A parser should write a comparison.
- The parser and the solver must meet two things of the backend: the book's byte format (README 1.4) and the session's requests. The frozen statements pin both. So work on the parser and the solver need not wait for the backend's tasks.

### Desired Custom Syntax (Step 8b)

Baseline rule: **assume current Bend2 syntax unless stated differently below.** All custom syntax features desugar cleanly to the proven Core (`DefDelta` + `Step = Halt | Do`) with zero changes to `bendtt.lean`.

1. **URI/URL Paths as Fallible Bidirectional Streams (Universal Security + Mandatory Aliases):**
   - Every import path is a typed URL/URI stream (`file://...`, `mem://...`, `https://...`, `ws://...`, `std://...` such as `std://base`, `std://eval`, `std://https/client.bend`, etc.), never a bare string.
   - **Mandatory aliases for everyone:** every import MUST bind an explicit alias (`import std://base as Base`, `import file://./math.bend as M`, `import ws://hub/shared as Hub`) — no implicit global imports, including the standard library.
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

---

### Proposed Radically Different Syntax (Non-Indent-Based Is Likely Better for Incrementality)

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

## What Exists

PR #12 built the backend and deleted the compiler that was in `src/Compiler/` before, with the older of two models of WASM. The model in `src/Wasm/` stays, and the laws speak of it.

- **The backend** (`src/Compiler/`): a reader of the book; an optimizer that runs the code of one def at a time on symbols, puts defs in place of calls under a fuel, and jumps back to a state that it has seen; a code generator; a runtime with a copying collector; a linker.
- **The session server** (`src/server.bend`, `src/Session/Server/`, `src/Incremental/Engine/`): it keeps a book, compiles it, sends the module in parts, and after an edit sends what changed. It tells the log of a def (`G`) and what the last compile made (`W`). `src/Session/host.ts` is one host for it, of several possible; it also saves and restores a session.
- **The binary** `src/main.wasm` is the backend compiled by itself. It was made in two steps: the `src/main.wasm` before it compiled the backend, and the result compiled the backend again. Node and Bun each ran both steps, and their results have the same bytes (`src/selfhost.ts`).
- **The Lean side** (`src/Joining/`): theorems that say what the laws mean for `src/main.wasm` and for the server (`trusted_binary`, `next_binary`, `trusted_server`).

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

Where PR #12 differs from the decisions below:

- One optimizer for one def at a time, with one fuel and fixed limits. Not two tiers for each group of defs, and no generalization of states.
- Loops are tail calls, not structured loops. Each call that is not a tail call makes a frame in the heap.
- A copying collector, not reference counts. Cells never change.
- Names are lists of bytes in binary tries, by a 32-bit hash. No interned numbers, no SIMD, no wide tries.
- Fuel 0 is no quick tier, and no tiers are swapped while a program runs.
- A module has five exports: `memory`, `alloc`, `run`, `save`, `load`.
- The log is the list of the optimizer's choices for a def. It is not a table of events with origins.

Choices that someone may question:

- **No Wasm GC.** In the measurement of Step 5, a heap in linear memory was 2.4 to 8.4 times faster than Wasm GC structs and arrays.
- **The fuel is 1000 and is no lever.** From 300 on, the backend's own module is the same.
- **`save` and `load` are functions, not exported globals.** Exported globals cost 3.5 to 4.1% of the time in Bun.
- **`Name.is_eq` in `src/Shared/shared.bend` stays slow.** The Lean side pins its text, so the backend has a twin that stops at the first difference and is proven equal.
- **A page of function numbers flips at its border.** A border that waits would make the numbers depend on the history of edits, and then a module after edits would differ from a fresh one.
- **The session server never ends with a result.** Its answer to a halt is one last reply.
- **The binary is built in two WASM engines, not in the Lean interpreter.** The interpreter is too slow for the new backend; two engines that give the same bytes stand in its place.

---

## Locked Architectural Decisions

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
