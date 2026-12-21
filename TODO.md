# TODO

The plan for the fast compiler, and every decision taken on the way. README.md reigns over this file; where they
disagree, README.md is right and this file is out of date.

## The goal

A fast, incremental and traceable Bend toolchain, written in Bend end to end, that satisfies README 2.5 for every
program. Speed comes first: the compiled code, and the compiler itself (it compiles itself). The current compiler
stays whole, with its proofs, as the fallback of the new one.

## Steps

1. **Done** (PR #8). The Wasm model accepts custom sections and skips them.
2. **Done** (PR #9). The compiler writes a name section, so profilers show Bend names for Wasm functions.
3. **Done** (PR #9). The self-hosted compiler, profiled compiling itself in Bun (9.7 s), spends its time in:
   copying and walking terms, about 45%; the machine's loop, 32%; making and freeing cells, about 17%; native code
   of compiled defs, under 5%. Steps 5 and 6 aim at these numbers.
4. **In progress** (branch `claude/new-compiler`, its own PR). The Wasm model becomes nearly all of WebAssembly 3.0:
   - i32, i64, f32, f64, v128 with relaxed SIMD, references (funcref, externref, exnref, typed function
     references), tables, globals, multiple memories, memory64, bulk memory, tail calls (`return_call`,
     `return_call_indirect`, `return_call_ref`), exception handling.
   - Not now: Wasm GC, and imports (both declined for now).
   - Files: `src/Wasm/syntax.bend`, `decode.bend`, `valid.bend`, `memory.bend`, `exec.bend`, `num/int.bend`,
     `num/float.bend`, `num/simd.bend`, with `src/Wasm/impl.bend` as the entry (README 3.1 still names it).
   - The old i32-only model is frozen as `src/Wasm/i32.bend`. The old compiler and its proofs use it.
   - A simulation theorem: on every module the old model runs (it does not say `unsupported`), the new `Wasm.run`
     gives the same outcome at the same fuel. The new model takes the old model's steps on old modules ("lockstep":
     one step per instruction, one per block end, the same call machinery), which makes the proof step by step.
   - The laws are proved again through it.
   - Tests: every official test of the pinned spec commit that has a module inside the model (244 scripts, about
     52,000 `assert_return`), with the engine's choice bits all False, then all True.
   - Checks before the PR: fresh verdict, all milestones, `Trusted.lean` and statement fingerprints regenerated.

   **Where step 4 is (2026-12-21).** Branch `claude/new-compiler`, pushed at `13e7443`.
   - **Done:**
     - The new model (12,495 lines), reviewed and approved by the owner (README 4.1). README 3.1: "+ NaN + relaxed
       SIMD choice of the engine" (approved). Law statements: `m: Word(64n)` and `for +x` bits in `no_other_failure`
       and `enough_memory` (approved). `Program.memory(m: Word(64n))`; the old proofs use `Program.memory32(m: U32)`.
     - **The simulation claim is proven** (`src/Wasm/spec.bend`, proof in `src/Wasm/proofs/`): decoding, validation
       and running, with the data segment write for segments of at most 2^32 - 1 bytes (as every decoded one is).
       `src/Compiler/proof.bend` imports it: the four laws hold of the new model. `remaining.sh`: 0 holes, 0 unfilled
       laws. No disagreement between the models.
     - Two interpreter changes after the owner's review, both with `Wasm.run`'s outcomes unchanged: the call loop
       counts steps in an accumulator (approved; it held one frame per step, 10 GB at 6M steps); a refused call
       gives the store at it (`Call.out_of_stack{s, cs}`, `Invoked.out_of_stack{inst}`; made without asking, flagged
       in the PR) so the harness goes on after `assert_exhaustion`.
     - Interpreter speed (merged): proven fast calls of `Word` operations at any width, and the model's fuel as a
       local known to be Data. f64 217 s to 12 s, i32 95 s to 1 s.
     - Tests: all 244 official scripts plus `own/relaxed_trunc.wast`, bits all False: 57,143 passed, all True:
       57,152 passed; 0 failed, 0 not done; unsupported only imports (3,303) and Wasm GC (59). Harness: model fuel
       16M (`return_call_ref`'s million tail calls), `JOBS` threads ordered by an earlier report (`PRIOR`);
       milestone 3 runs on 3 threads (about 30 minutes instead of 84).
   - **In progress:**
     - The verdict: lowering the whole book now needs about 10-12 GB, so it runs alone. Its first run found 31 defs
       out of the kernel's scope: rewrites in the decoding proofs (`decode_parts`, `decode_instrs`, `decode_code`,
       `decode_module`) whose evidence has no type the kernel can infer, and one template argument
       (`tok.block~hk~`); the rest only depend on them. `bendcheck` accepts them; only `bend -o` refuses. An agent
       gives that evidence a type; no statement changes. Lesson: check new proofs by lowering them too.
     - Milestone 5 (`differential.ts`) is running.
     - A read-only review for the sweep (model, harness, interpreter; not proofs, AGENTS 2.3.2); its findings are
       applied after the decoding fix.
     - The PR description is drafted.
   - **Then:** the verdict, alone; `Trusted.lean` and the fingerprints; milestones 1 to 5; the sweep; one step 4
     commit rebased on main; the PR; this file updated with its link.
   - **This session stops after step 4** (the owner's instruction): it ends with step 4's PR; steps 5 to 7 start in
     a new session. Wasm tests are auto-approved; a law statement or a change of the interpreter's behaviour needs
     the owner.

5. **Planned.** Choose the runtime by measurement, on Bun (JavaScriptCore) and V8, on the compiler's own hot paths:
   a heap in linear memory (64-bit tagged words, nodes sized by their fields, reference counting with reuse in
   place) against a Wasm GC heap; term representation and calling convention (values as arguments, no copying of
   terms at calls); closures through `call_ref` against `br_table` dispatch; SIMD for byte lists, hashing and
   equality. The winner is proved; the others are only measured.
6. **Planned.** The new backend, the canonical compiler, with the current one as fallback:
   - A router sends each program to the new backend when it handles it, and to the current compiler otherwise.
   - Native code for every def over step 5's runtime; proofs that it simulates Eval per compiler rule and per
     runtime routine; the "enough" bounds of README 4.2.
   - The fuel-driven optimizer (see below).
   - `Program.memory`'s cap rises from 2^16 pages to 2^48 only if the new backend handles every program (see below).
7. **Planned.** Incrementality and throughput inside the compiler: interned names, persistent maps, interface and
   body hashes (a caller depends on its callees' interfaces only, so editing a body recompiles that def alone),
   then sessions (the state stays in the instance between calls). Sessions change README 1.3, 1.6 and 3.1, and
   2.5's laws gain a session form. Possibly in the same step, effects: a program that does more than turn its
   input bytes into output bytes. How is to be decided; they change README 1.3 and 2.5 as sessions do, so the two
   are designed together, with the owner first.
8. **Later.** A checker that is also a synthesizer, under parable's Solver Contract (its files copied here, not a
   submodule). See below.
9. **Later, not now.** Our own frontend (parser and elaboration), which replaces README 1.4. It defines what `.bend`
   text means; properties such as printing and reading back are proved.
10. **Later.** Parallelism needs a target beyond Wasm 3.0 (the pinned spec has no threads): native, or Wasm threads
    once standardized, with its own README 3.x.

Steps 5, 6 and 7 go in one PR, on a branch from step 4's.

## Decisions

- **Engine.** `Wasm.Engine{pages: Word(64n), grows, accepts, calls, bits}`.
  - `pages` is a `Word(64n)`: engines up to 2^64 pages are modeled.
  - `grows` answers every `memory.grow` and `table.grow`, in order.
  - `bits` are the engine's choices where the spec leaves a value open, read in order, False past the list:
    - the relaxed SIMD parameters, read once at instantiation and fixed for the run (11 bits);
    - each NaN result's sign and, for an arithmetic NaN, its payload;
    - relaxed min/max NaN signs and relaxed_trunc's free lanes.
- **Laws.** `no_wrong_result` and `in_subset` do not change. `no_other_failure` and `enough_memory` gain
  `for +x: List<&2, Bool>`, take `Wasm.Engine{m, gs, a, cs, x}`, and their `m` becomes a `Word(64n)` (approved).
- **README 3.1.** Its list of engine choices ("memory + call stack + module") gains the engine's other choices
  (`bits`). Written in the owner's style; the owner reviews it.
- **`Program.memory`'s cap** stays at 2^16 pages while the old compiler (32-bit memory) can still compile a
  program. README 4.2 forbids "enough" to depend on which compiler the router picked, so the cap rises to 2^48
  pages only when the new backend handles every program.
- **Readings of the spec** (the PR lists them for review):
  - relaxed_trunc's second result is undefined in the text (`\mathbf{R}`): any value (a superset);
  - `NaN(n)` in relaxed min/max: the payload n, the sign free;
  - `fma(-0 * 5, -0) = -0`, as IEEE 754's fusedMultiplyAdd;
  - promote and demote of a non-canonical NaN may give any arithmetic NaN;
  - lane indices are one byte, as the spec says (the reference interpreter reads an LEB128 u8): a lane byte of 0x80
    or more is refused.
- **Proofs.** Verdict per PR with the kernel's cache; `FRESH=1` before anything merges to main. A run out of fuel in
  the kernel is no hole in bend2: the proof is rewritten so the kernel finishes.
- **Reviews.** One cross-area sweep at the end of a PR, not per area. Wasm tests are allowed without asking.
- **PR descriptions** state the step, the whole goal, how the PR builds toward it, and any change of plan.

## The fuel-driven optimizer (step 6)

- An `optimization_fuel` beside the run's fuel. It is an upper bound: the optimizer spends what it likes, none
  included; with 0 the compiler compiles as today. The laws hold for every value of it.
- Each def is kept or reduced, by rewrites that preserve Eval's result: inlining, beta reduction, constant folding,
  case of a known constructor, specialization to constant arguments. A cost measure (steps per call, and size within
  the "enough" budget) keeps only rewrites that do not make a def costlier. A def is done when it is stable or the
  fuel is out; mutually recursive defs go together, by strongly connected component. The result is deterministic.
- Proofs: each rewrite preserves the result of Eval (confluence is proved in the Lean file; a standardization
  argument covers rewrites where Eval would not reduce, stuck terms included); a size budget keeps the program within
  `Program.need`.
- Traceability: each optimized def keeps its origin; the name section names the original def; profiles charge
  inlined code to its caller; an optional rewrite log says which rule fired where, and from which def.
- Incrementality: a def's cached result is keyed by its body, the bodies it read while reducing (its read set) and
  the fuel; a change redoes only the results whose read set holds it; an identical result stops recompilation there.
- The same budgeted reduction serves the checker's conversion check and the synthesizer later (step 8). The checker
  checks the program as written; the optimizer runs after it.
- Target, to decide in steps 5 to 7: a supercompiler. The rewrites above make a budgeted partial evaluator; a
  supercompiler adds driving (it evaluates through unknown values too: at a match on an unknown, one branch per
  constructor, each knowing what it matched), folding (a configuration seen before, up to renaming, becomes a new
  recursive def: fusion and deforestation, which remove intermediate data) and generalization. The optimization
  fuel is its whistle: the termination guarantee. Folding is where the proof costs: it can turn a program that
  ends into one that loops, so each fold needs a justification (for example by Sands' improvement theorem), since
  the laws ask for Eval's result on every program. Step 3's profile spent about 45% of the time copying and
  walking terms, which fusion targets.
- Possibly alongside the supercompiler: the owner's own syntax, a customized surface syntax for Bend. It needs our
  own frontend (step 9), so choosing it would bring that step forward; what it looks like is the owner's to decide.

## Fuels

- Two fuels, and no option that sets both: the checker's fuel decides which programs are accepted; the
  optimization fuel decides only how fast the output runs. One must never change the other's result.
- Parsing and translation to Wasm take no fuel: each ends by structure.
- The optimization fuel is a budget per strongly connected component, not one budget for the whole program, so a
  change to one def cannot change how much fuel another def gets.
- The parser does two things, and only the second takes fuel:
  - It chooses the core term of the source: any core term that means what the source means (the frontend's own
    proof, step 9). Choosing the best one is free. Pattern-match compilation is the main case: nested patterns can
    become a decision tree with duplicated arms or a compact one, and only the parser sees the source patterns.
  - A rewrite of that core term (constant folding, a dead branch) belongs to the optimizer and spends the
    optimization fuel. The optimizer alone, on the parsed program, defines the result; the parser may do a rewrite
    early only when the result stays the same. Doing it early makes the compiler faster, never the output.
- A rewrite must keep Eval's result on every program, unchecked ones included (README 2.5). Some need more than
  the term's shape: a match whose arms are all equal can drop the match only when its scrutinee is known to reduce
  to a constructor (for example on the typed path, after the checker of step 8); on a stuck scrutinee Eval gives
  no result, and the compiled program must not give one either.
- The checker's normal forms are cached by term and budget, and the optimizer starts from them: two fuels, one
  reduction of each def.

## The checker (step 8)

- A Bend2 checker that is a solver under parable's Solver Contract (`src/solver_contract/`, copied):
  - a world is a filling of the book's holes (a book with no holes has one);
  - a constraint position is a def's name; its constraint holds when the def is well-typed in the declarative
    `Typed` relation, ported from the Lean file and joined to it, as README 2.2 did for Eval;
  - a question tags each def `obey` or `ignore`, so checking only what changed is one question;
  - `found` with a witness is a filling (synthesis), and with no holes means accepted;
  - `none` with a core is a set of defs whose obligations cannot all hold, a type error proved real;
  - `unknown` is always allowed (out of fuel, or undecided); sessions, pages and fuel give incremental checking.
- README 2.5 stays as it is: the compiler runs the checker. Programs it accepts take a typed path (no tag checks,
  more native code); the others take the tagged path. The checker's fuel is the option that controls its cost, which
  is compile time only; there is no option to assume a program was checked elsewhere.
- The README gains an item that states the checker against the contract.
