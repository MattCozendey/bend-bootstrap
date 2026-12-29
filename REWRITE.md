# REWRITE

> **This is a very tentative, wild idea, and it may never happen.** It comes from a brainstorm. It is no commitment, and no work may start from it or rely on it until the owner says so. `README.md`, `AGENTS.md` and `TODO.md` reign.

The idea: replace the parser, checker, solver, optimizer, code generator, incremental engine and server with one machine.

## 1. The idea

**The server runs terms that have blanks.** A blank, `▢`, is anything not known yet. Each job that is a separate program today is the same run with a different blank:

| What is blank | What the run gives | Name today |
| --- | --- | --- |
| nothing | the result | execution |
| the input of `main` | the code that is left when nothing more can be computed | supercompiler |
| the variables under a binder | whether two types or terms are equal | checker |
| the body of a def | a body that fits | synth |
| the inputs of a law | a counterexample, or a proof | refuter, prover |
| the answer of the host | a session that waits | session |
| the text of a def that does not parse | all that does not need this def | none: today it is an error |

So a trick that makes this run faster makes every row faster.

When a run has to look inside a blank, it has three moves. It can do them at the same time:

1. **Wait** for the blank. Only this branch stops.
2. **Split** into one branch for each constructor. The branches share all work done before the split.
3. **Fold** when the state is one that it saw before. In code this makes a loop. In a law it proposes an induction, which the checker accepts or refuses.

## 2. What an agent sees

An agent sends `foo.bend`. Its `main` asks for a name, calls `greet`, and then calls `score`, which has no body.

1. The call finds the server, or starts one. The text is cut into defs. A def that any agent sent before is already known.
2. `main` starts at once. `greet` is parsed when `main` calls it.
3. Checks, refutation and synth start on the same defs, in parallel.
4. The run comes to `score`. It prints `Hi Ana, your score is ▢` and lists what it knows of the blank: its type, the call `score("Ana")`, and the laws that name it.
5. Synth finds a body, or an agent writes one. The run goes on from the blank.
6. A second agent forks the run with another `score`. Both share all that came before.

Each line of the reply is one fact, the reason for it, and the next step. Many failures come in one reply. A line that depends on something unchecked is marked `provisional`.

A run inside the server does not wait for the check. The server hands over a module only when all that `main` reaches is well typed and live, as README 5.1 says today.

## 3. Data

The layout comes first. There are five tables of fixed-width rows, with one column per array. The memory of the CPU (WASM or x86) and the buffers of the GPU hold the same bytes, so a run can move from one to the other.

| Table | A row is | Rule |
| --- | --- | --- |
| **Terms** | a head and three parts | an equal term is stored once, so "are these equal?" compares two numbers |
| **Defs** | type and body | names stay names inside the body, so an edit of a def does not change its callers |
| **Views** | a tree from names to defs | one for each agent or fork. A fork copies the root, and an edit copies one path |
| **Cells** | one question about one term: its clues, its answer, who waits for it, how much fuel it got, where to go on | the same question has one cell for the whole swarm |
| **Reasons** | a fact, the rule that gave it, and the answers that it read | only grows |

Three things follow:

- **A fact is never wrong later.** It says what it read, and it holds in each view that gives the same answers to those reads. An edit makes a new def and a new view, and leaves the old facts alone.
- **An edit costs what it changes,** where records are exact. The server asks again only the cells that read the edited def. When a new answer equals the old one, everything above it stays. If the new `greet` still gives `Hi Ana`, the work ends there.
- **Any fact can be thrown away** to free memory. Its cell goes back to `▢`.

### How exact a record is

An exact record of all that a run reads can cost more than the run. So how exact it is, is a bet for each run, as `unknown` is always allowed in the Solver Contract. **A record may name too much, and never too little.** The cheapest one is "anything that this def can reach". It is always true, and it can only cause extra work after an edit.

- **Record late.** Each run starts with a vague record. When an edit touches it, the server runs the old version once more with an exact record. Runs are pure and old views are kept, so this is possible at any time, and code that nobody edits never pays for it. If the old view was thrown away, the server runs the new one from the start.
- **Learn from edits.** A def that changes often, or that expensive runs read, gets exact records. A stable one, such as a def of Base, stays vague.
- **Go one level at a time:** from all that a def can reach, to the defs that were read, to the answers that were read. Go further only where a vague record caused wasted work.

Small calls belong to the cell of their caller.

### Clues

A blank holds more than "not known". It collects its type, its uses, examples from runs, laws, and the shapes that cannot work. Each clue leaves fewer possible bodies.

- Two clues that cannot both hold prove `false` before a body exists.
- A shape that is proven impossible is a clue for every agent. Work that ran out of fuel proves nothing, so it keeps only the place to go on from.
- A guess decides what to try first. Only a fact may remove a candidate.

This fits `src/solver_contract/README.md` with no change to it. A world is one way to fill the blanks, a clue is a constraint, a reason gives a core, and a cell that ran out of fuel is `unknown` with its session.

## 4. The loop

Each worker repeats four steps:

1. Take a cell that can go on.
2. Spend some fuel on it.
3. Write a clue, an answer, or new cells.
4. Wake the cells that waited.

There are no phases. Order comes from two things only: a value that a run must look at, and the order of the requests to the host. The server can parse, check, run and compile one def at the same time.

**Fuel** is one budget for each call, and all kinds of work draw from it. The scheduler puts it where it expects to unblock the most, and the tables of who waits for what tell it where. When fuel ends, the cell keeps its place. The scheduler is a heuristic and needs no proof.

**Checks run at the same time** because a caller is checked against the type that `greet` states. When a type needs the body of another def, it waits for that body only. The caller stays `provisional` until `greet` itself is checked.

**Speculation stays inside.** A request goes to the host only when the run has certainly reached it. A wrong guess costs fuel.

## 5. Code that arrives while the machine runs

Code is data from the first day. The SPIR-V target already works this way: one fixed shader runs the program's code from a buffer (`src/Compiler/Spirv/Machine/impl.bend`). The new machine does so on every target. A new def is a few new rows, and the next worker that needs it reads them.

Hot code then becomes a module of its own, and the host loads it beside the machine. On x86 the machine can write that code itself. The run changes to it at a call. A result from the typed facts, such as "this array has one owner", is used from the moment the fact exists.

**A run is a view, an input, and the responses so far.** That makes forks and hot reload cheap:

- **From the start:** run the new view with the recorded responses. The run leaves the record at the first request that differs.
- **From now on:** keep the state, and use the new def from its next call.

## 6. The final binary

`bend3 ./foo.bend --out app.wasm` gives a normal, complete binary, and the same call can ask for SPIR-V. The binary is the code that is left when the input of `main` is blank. It needs no server to run.

- **It has only what `main` reaches.** Most of its code is there already when the agent asks, because the server made it for runs and checks.
- **A blank that `main` reaches stops it.** The reply lists each such blank. `--allow-unproven` writes the module all the same, as `TODO.md` says.
- **More fuel gives a faster binary.** The first one can come early, and the server can improve it while nobody waits.
- **The same source, target and fuel give the same bytes.** The workers run in any order, so this needs care: each cell of a final binary gets a fixed amount of fuel, and what it gives may not depend on which worker came first. Self-hosting and CI compare binaries byte for byte, so they need this.

## 7. Workers and targets

The owner may replace WASM with direct x86. Both are here until that is decided.

- **WASM.** WASM 3.0 has no threads, so there is one instance for each core. Rows never change once written and are named by content, so instances send each other rows and need no locks. Two workers may do the same work twice, but they cannot disagree. Several machines can work the same way.
- **x86.** Threads share one memory, so workers do not copy rows to each other, and the machine loads new code without a host. The price: the proofs must say how threads see each other's writes, and there is no sandbox, no browser and no ARM. WASM could stay for those.
- **SPIR-V, alone.** The whole machine runs on the GPU. A program or a server can live there.
- **CPU and GPU together.** This is one target with one law, for WASM or x86 as the CPU side. The law covers the whole way: the CPU makes the work, the GPU does it, and the CPU goes on with the result.

### Parallel calls

```
foo bar = f!() b!()
```

`f` and `b` are pure, so neither can change what the other gives. `!` means "run this wide if it pays". The server picks the GPU, the threads of the CPU, or one after the other. The result has the same bits each time, floats too, and the same guarantees.

The GPU pays only for wide work. Today our compiler takes about 100 times longer there than on WASM, and one turn takes 70 to 90 ns on NVIDIA (`HANDOFF.md`, section 6). Two calls alone are too narrow. The gain comes when `f` and `b` split again and again, into thousands of pieces.

## 8. Correctness

The machine has a small set of **rules** and a large **policy**. A rule changes the tables: compute a call, split a blank, fold, use a proven equation. The policy chooses which rule comes next, and where. Each rule is proven once. The policy is free, so it can be as strange as speed needs.

Laws to propose, each for the owner to approve before anyone writes it:

1. **Every fact is true** of the views that it holds in, for every order of the workers and every amount of fuel. That workers cannot disagree follows from it.
2. **A binary that the server hands over** obeys README 2.5 on its target, with the same "enough memory" as now. For CPU and GPU together, this is one law about the pair.
3. **A run in the server** shows the host only requests that README 1.3 gives for its view, input and responses.

**What stays:** `README.md`, the Solver Contract, `Eval`, the kernel's typing rules (`src/Theory`), the models of WASM and SPIR-V, and the Lean files that tie them to the kernel. They say what "right" means.

**What goes:** `src/Front`, `src/Demand`, `src/Incremental`, `src/Session/Server`, `src/Solver`, `src/Compiler`, `tools/server.ts` and `tools/bend-synth`. Each goes when the new machine does its work and the laws in its place are proven. README 5.1 and 5.4 name some of these files, so the owner changes those lines then. Until then the old compiler builds the new one and checks its answers.

## 9. Order of the work

Speed comes first and proofs second, as decided in `TODO.md`. Each step can end the plan, and step 1 is the cheapest place to find out that it is wrong.

| # | Build | Question that it answers | Stop or change the design when |
| --- | --- | --- | --- |
| 1 | The tables and the loop, on WASM and SPIR-V, with no blanks | How fast is a run on this layout, what do exact records cost, and how much work do vague ones waste? | no mix of vague and exact records costs less than it saves |
| 2 | Views, edits, forks, and code that arrives during a run | Does an edit cost what it changes? | an edit that changes no answer still walks the program |
| 3 | Blanks: first the input, which gives the first final binary, then binders, then bodies | Is one run enough to compile, check and synthesize? | one of the three needs a machine of its own to be fast |
| 4 | Text cut into defs, the stream of facts, many agents, `bend3` | Does the second agent get the work of the first for free? | replies wait for each other |
| 5 | Many workers, then CPU and GPU together | How wide is the work in real programs, and does x86 gain enough over WASM to pay for its proofs? | the GPU loses on synth, its best case |
| 6 | Proofs of the rules, self-hosting, and the end of the old code | | |

Numbers to beat, from `TODO.md`:

| What | Today | Goal |
| --- | --- | --- |
| First compile | 0.5 to 0.6 s for each MB of book | 10 to 100 times faster |
| Median edit in the backend | 2 to 11 ms | below 1 ms, from text to answer |
| Edit of a def that nearly all others use | 5.4 to 8.7 s | the cost of the answers that change |
| First check of our own book (55,457 defs, one thread) | 24.4 s to read, 78.9 s to check | first facts at once, and all of them 100 times faster |

The goals are proposals. None of them is measured.

## 10. Risks

- **Records can cost more than they save.** Vague records waste work after an edit, and exact ones slow down the run. Section 3 mixes them, and step 1 measures both before anything else is built.
- **Splitting can explode.** Fuel limits it, and folding has to find the loop early. This is the known hard part of every supercompiler.
- **One machine for all jobs can be slower than each special one.** Step 3 measures each job against the program that does it today.
- **The proof that a rule is right for every order of the workers** has no example in this repository, except for the lanes of the SPIR-V machine (`src/Compiler/Spirv/Machine/proofs/dispatch.bend`). On x86 it also needs a model of how threads share memory.

## 11. Answers and questions

The numbers continue from the conversation that led to this file.

Answered by the owner, for this rewrite only:

- **Q2. Frozen laws.** Laws that speak of parts that go, such as `every_function_has_the_right_origin` and `an_untouched_group_is_not_optimized_again`, could be retired. For all other work, the rule of `TODO.md` stays: frozen statements never change.
- **Q3. Hot reload from now on.** It needs no meaning in README. It is a tool for agents, and the laws cover the replay from the start.

- **Q4. Results from the GPU.** They are full results, with the same guarantees as any other. The copy between CPU and GPU, and the driver, are trusted in the way that README 1.6 already trusts what runs our binary. README has no line yet about CPU and GPU as one target, and only the owner can write it.

Not decided: whether x86 replaces WASM, or stands beside it.
