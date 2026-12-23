# TODO

Neon's plan for the fast, incremental, traceable, multi-agent Bend2 supercompiler.
`README.md` reigns over this file; where they disagree, `README.md` is right.

## Dictionary

Each term has one sense in this file. An entry says what the thing is, and no more.

- **Supercompiler:** the whole system. It takes source code and compiles it, in many sessions.
- **Parser:** the part that reads source code.
- **Solver, also called the checker:** one part. It takes a formula and a query. The query asks for a candidate or for a counterexample.
- **Backend:** the part that takes a book and gives its WASM module. This is what PR #12 built.

## The Goal

A **miraculously fast end-to-end Bend2 supercompiler written in Bend2 and proven by Bend2**; with
**incrementality, traceability, scale, and speed** in mind from day 1, with **maximum iterability
for multi-session agents**; with a **custom-syntax synthesizer–refuter combo** (integrating `parable`'s Solver Contract, native in-session linting/formatting, and a rich
capability-secured `std://` standard library—`std://base`, `std://eval` proof-carrying mobile code,
`std://https/...`, `std://ws/...`, collections, etc.). **Obsess over these factors every time for
every component—never let any of them slip.**

The new supercompiler replaces the existing proven compiler (`src/Compiler/`). The gap-closing PR (PR #12
in Slice C1) deletes the old one, so there is no fallback.

---

## Where This Plan Differs From `TODO.md` (Claude's Plan) and Why

| Area | `TODO.md` (Claude) | `TODO_NEON.md` (Neon) | Why |
| --- | --- | --- | --- |
| **Order of Steps 5–7** | Step 5 batch benchmark -> Step 6 backend+opt -> Step 7 incrementality+sessions+effects (one PR). | **Phase A** (lock 4 thin contracts) -> **Phase B** (Step 5 dual-workload benchmark) -> **Phase C** (3 vertical proven slices). | Batch-only benchmarks skew toward throwaway allocation and miss persistent-trie / chunk-patching costs that decide linear-memory RC-with-reuse vs Wasm GC. Locking thin seams first prevents ABI churn and throwaway batch-only code. |
| **Supercompiler** | Optional ("to decide in steps 5 to 7"). | **Committed 2-tier per-SCC supercompiler** over **ANF + Join Points** + structured loops, proven via a tiny atomic rewrite calculus + Sands' strong-improvement guarded folds. | Proving heuristics is brittle; proving only atomic rules + guarded-fold tick witnesses proves both `no_wrong_result` and `enough_memory` for *every* program (typed or untyped) while keeping compile time low and stack usage `O(1)` on all targets. |
| **Resumable Fuel** | Re-runs per SCC with budget. | Deterministic step machine `advance(state, delta_fuel) -> (state', Fixpoint \| OutOfFuel)` cached per SCC. | Raising fuel resumes from the saved residual state with zero wasted work and bit-for-bit identical output to running from scratch. |
| **Parser vs Compiler Fuel** | Parsing takes 0 fuel; only core rewrites take `optimization_fuel`. | **`parse_opt_fuel`** (surface-to-core lowering, e.g., optimal pattern-match decision trees) + **`compiler_opt_fuel`** (core supercompiler), both separate from **`checker_fuel`**. | Optimal decision-tree compilation is NP-hard; separate opt fuels keep frontend/backend proofs decoupled and preserve early cutoff (callers may still pass the same value to both). |
| **Sessions + Effects** | Open ("How is to be decided"). | Unified pure interaction protocol **`Step = Halt(out) \| Do(req, k)`**, reusing the existing 3-export ABI (`memory`, `alloc`, `run`) with one new status code (`3 = effect`). | Zero changes to `bendtt.lean` (`README 1.2`), zero serialization between turns (heap/indexes stay resident), 100% backwards-compatible with batch programs, target-independent, and maps directly onto multi-agent `CompiledInstance` + per-agent `Solver.Session` multiplexing. |
| **Incrementality Without Parser** | Mentions hashes/maps/read sets; parser deferred to Step 9. | Clean **`DefDelta`** (`UpsertDef` / `RemoveDef`) boundary now (with a linear-time per-def hash-diff adapter for `bend -o` books) + **per-def `CompiledUnit`** for `memcpy`-based incremental linking. | Delivers sub-ms edit incrementality immediately in Step 7 (and lets agents/synthesizer/refuter patch Core defs directly) without waiting for custom surface syntax (Step 9). |
| **Multi-Target & GPU** | Deferred to Step 10. | Target-agnostic IR (ANF + Join Points + structured-loop CIR), per-def **`CompiledUnit`**, and pure **`Offload`** seam from day one (implementing Wasm 3.0 first). | Allows future composite targets (e.g., `Native C + WGSL/SPIR-V/PTX` + tagged fallback) to offload pure parallel subgraphs and Solver Contract batches without refactoring the supercompiler or laws. |
| **Traceability** | Origin metadata + optional rewrite log. | **`OriginId` (`u32`) side-table excluded from term hashes/equality** + **lazy deterministic rewrite logs** + **flamegraphs & parallel-breakdown profiles** (per-agent, host vs worker vs GPU). | Zero cache misses on span/comment edits, zero hot-path overhead, and instant `bun --cpu-prof`-style multi-agent flamegraphs. |
| **Check + Compile + Synth + Lint** | Checker (Step 8) runs before optimizer; separate passes. | **Per-SCC interleaved check + compile** (native NbE closures shared with supercompiler driving), **5-domain bolted-in refuter–synthesizer**, **tiered JIT supercompilation**, and **Bend2-compiled custom type-aware tiered linting** (`Info`/`Warning`/`Error` + auto-fix `DefDelta`). | Fixes `bend-synth`'s slow unshared `{==}` bottleneck (100x faster checking/synthesis), keeps hot edits instant via Tier 0 -> Tier 1 hot-swap, and runs custom type-aware lints in microseconds. |

---

## Locked Architectural Decisions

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

---

## Execution Plan

### Phase A — Lock Thin Contracts (Approved)

Define the minimal, target-independent Bend2 contracts and lock the approved law statements (`README 4.1`):
- [x] `src/Session/impl.bend` + `src/Session/spec.bend`: `Step` protocol (`Halt` / `Do`), interaction trace semantics, `Wasm.run_session` (status `3`), and session forms of `README 1.3`, `1.6`, `2.5`, `3.1`.
- [x] `src/Incremental/impl.bend` + `src/Incremental/proof.bend`: `DefDelta`, `FuelResult` (`Fixpoint` / `OutOfFuel`), resumable step-machine contract, and `Origin` side-table.
- [x] `src/Backend/impl.bend`: target-agnostic `CompiledUnit`, `Offload.Kind`, and `Router.Route`.
- [x] Owner review & approval of Phase A laws and `status = 3` ABI extension.
- **PR policy:** Steps 5–7 land together in **one PR** from branch `feature/supercompiler`.

### Phase B — Step 5: Dual-Workload Runtime Bake-Off (Done — Statistically Verified)

Measured via `src/Backend/bench.ts` on **Bun 1.5.0 (JSC)** and **Node v24.20.0 (V8)** (**7 runs after 3 warmups**, identical checksums across variants, **0% min/max overlap** between every winner and loser):

| Workload | Variant | Bun 1.5 (JSC) med [min..max] | Node 24 (V8) med [min..max] | Decision |
| --- | --- | ---: | ---: | --- |
| **Batch Tree Rewrite** (10.5M rewrites, incl. build) | `linear_rc_reuse` | **40.46 ms** [38.66..42.38] | **48.43 ms** [46.54..49.88] | **Winner** (2.4x vs Wasm GC, 0% overlap) |
| | `linear_alloc_free` | 49.90 ms [47.44..75.65] | 51.14 ms [46.70..61.48] | |
| | `wasm_gc_struct` | 97.47 ms [91.25..107.61] | 115.68 ms [104.41..123.26] | Rejected |
| **Live Session 16-Way Trie** (100k updates) | `linear_rc_reuse` | **1.58 ms** [1.57..1.61] | **1.26 ms** [1.25..1.28] | **Winner** (6.2x–8.4x vs Wasm GC; 3% spread vs 45% GC jitter) |
| | `wasm_gc_array` | 9.77 ms [9.58..10.55] | 10.57 ms [9.34..14.12] | Rejected |
| **Calling Convention** (4.2M calls) | `value_args_i64` | **5.14 ms** [4.67..5.56] | **5.04 ms** [4.92..5.60] | **Winner** (2.7x–3.5x vs heap frames) |
| | `heap_frame_copy` | 13.74 ms [13.09..15.32] | 17.89 ms [17.43..19.45] | Rejected |
| **Dispatch** (10M calls, 16 targets) | `br_table_loop` | **5.98 ms** [5.26..6.11] | **6.38 ms** [5.83..6.55] | **Winner for loops/tail-SCCs** (2.5x–3.0x vs `return_call_ref`) |
| | `call_ref` | **8.64 ms** [8.26..8.98] | **8.11 ms** [7.97..8.38] | **Winner for open closures** (1.8x vs `call_indirect` on V8) |
| | `call_indirect` | 7.83 ms [6.93..8.41] | 14.41 ms [12.76..14.98] | |
| | `return_call_ref` | 14.69 ms [12.44..16.28] | 19.36 ms [17.65..20.06] | Avoid in hot loops |
| **Byte Equality** (640 MB) | `v128_simd` | **32.19 ms** [29.94..34.94] | **30.38 ms** [27.22..31.51] | **Winner** (20–21 GB/s; 8.7x–9.7x vs byte loop) |
| | `i64_scalar` | 40.42 ms [40.20..41.29] | 38.02 ms [34.51..41.15] | |
| | `byte_loop` | 281.18 ms [268.56..289.60] | 295.38 ms [281.70..303.05] | |
| **Structural Hashing** (640 MB) | `i64_scalar` | **83.64 ms** [74.91..86.35] | **78.64 ms** [75.89..84.24] | **Winner** (7.7–8.1 GB/s; 1.3x–1.4x faster than `i64x2.mul` SIMD) |
| | `v128_simd` (`i64x2.mul`) | 119.13 ms [105.79..129.49] | 102.75 ms [99.13..109.47] | Slower on x86-64 (no native 64-bit vector mul) |
| | `byte_loop` | 612.61 ms [596.49..628.47] | 630.97 ms [595.61..700.77] | |
| **Session Incremental Link** (1k x 1 MB + 50 units) | `memory.copy` patch | **36.62 ms** [35.77..40.81] | **36.12 ms** [33.93..39.28] | **~36 µs/link** |
| **Session ABI Turn** (200k turns, `status = 3`) | `alloc` + `run` | **6.06 ms** [5.89..6.48] | **16.06 ms** [15.52..16.99] | **30 ns/turn (Bun), 80 ns/turn (Node)** |

**Step 5 Runtime Winners (items 1 and 2 are replaced, see PR #12 in Slice C1):**
1. **Heap:** Linear memory (64-bit tagged words, sized nodes, RC with in-place reuse when `rc == 1`). No Wasm GC needed—keeps `src/Wasm/impl.bend` Wasm 3.0 model untouched and carries cleanly to Native C / GPU.
2. **Calls & Loops:** Direct `i64` value-passing params/returns; structured loops (`loop`/`br_table`) for self/mutual tail recursion; typed `call_ref` for open higher-order closures.
3. **Bulk & Hash:** `v128` SIMD (`i8x16.eq` + `all_true`) for byte/name equality; `i64` scalar mix for structural hashing; bulk `memory.copy` for incremental Wasm patching.

### Phase C — Steps 6 & 7: Build & Prove in 3 Vertical Slices

#### Slice C1 — Fast Native Backend (`compiler_opt_fuel = 0`)
- [x] `src/Incremental/proof.bend`: **ALL PROOFS CHECK** for `fuel_advance_bounds_left` and `fuel_advance_resumable`.
- [x] `src/Backend/Value/impl.bend`: 64-bit tagged-word value representation + RC-with-reuse node header layout.
- [x] `src/Backend/Ir/impl.bend`: target-independent 64-bit structured-loop / `call_ref` / `v128` / `memory.copy` IR (`Bir`) + single-mask `rc==1 & arity==k` in-place reuse primitive.
- [x] `src/Backend/WasmEmit/impl.bend`: Wasm 3.0 binary emitter producing per-def `CompiledUnit` + module linker (`memory`, `alloc`, `run` status `0..3`, `name` section).
- [x] `src/Backend/Runtime/impl.bend`: 64-bit RC-with-reuse allocator, size-class free lists, `v128` SIMD byte eq, `i64` scalar hash, and `alloc`/`run` host ABI — verified end-to-end in both Bun 1.5 (JSC) and `src/Wasm/impl.bend`.
- [x] `src/Backend/Lower/impl.bend`: native Bend2-to-`Bir` lowering (direct multi-arg `i64` calls with `Q0` erasure, self-tail-recursion -> `Bir.Stmt.while`, `Mat` chains -> `if`, `Prj` -> field loads + `reuse_reg` RC-in-place-reuse forwarding, `Lower.book`).
- [x] **Native Flat + Unboxed + Option D + Perceus RC Backend & Lean 4 Component Proofs (`31,140/31,140` `VERDICT: ALL PROOFS CHECK`):**
  - `src/Backend/Runtime/rt_dec_proof.bend` (iterative 1-Wasm-frame cascading `rt_dec`), `src/Backend/WasmEmit/{valid_bir_proof,call_sim_proof}.bend`, `src/Backend/Lower/{analysis,rc,rc_proof,flat,flat_proof,lift,bump_stack,slice2_proof,flat_bump,flat_bump_proof,book_sim_proof,session_rc}.bend`, `src/Backend/Router/{multi_def_proof,session_rc_proof}.bend`.
  - Live `108/108` `MATCH=OK` across 9 benchmarks (`rev`, `alias_test`, `invert_tail`, `inc`, `count`, `deep`, `partial`, `sort`, `s2_clos10`): **`1.2x–78.1x` faster than `src/main.wasm`**, beating Bend2 JS on **`8/9` programs on Bun (up to `23.9x`)** and **`7/9` on Node V8 (up to `11.6x`)**.
- [x] `src/Backend/Router/impl.bend`: `Router.compile_opt` (the 4 README 2.5 laws hold for it without assumptions) and `Router.compile_native` (`Opt.book_tier1` -> `FBump.compile_slice2`). `src/main.bend` calls neither. `SRc.link_unified` (Option 1C unified batch+session, in `src/Backend/Lower/session_rc.bend`) is written, but nothing calls it.
- [ ] **PR #12 (gap-closing, before Step 8): a new backend replaces `FBump`, and the old compiler goes.** The owner decided this after a check against `src/main.wasm` showed that the four README 2.5 laws are false for `FBump.compile_slice2`, so no proof can close that bridge:
  - A `let` of quantity 2 that holds a function gives a result where `Eval` gives none.
  - A program that takes a constructor apart, or builds one, as plain pairs gives no result where `Eval` gives one.
  - A stuck call in an unused argument gives a module that is not valid Wasm.
  - `main = f` (a partial application) gives no module.
  - **The new design:** one state machine does the supercompilation and the code generation, so one simulation proof against `Eval` covers both, for every `compiler_opt_fuel`. Each state of the residual program is one loop-free Wasm function, and control moves by tail calls. Values are 64-bit tagged words in linear memory. A copying collector (nursery and old space) replaces the reference counts.
  - **Then:** prove the 4 batch laws and the 4 session laws, switch `src/main.bend` (`src/main.wasm`) to the new backend, and delete `src/Compiler/{Cir,Machine,Codegen}/`, `FBump` and the other lowerings.

#### Slice C2 — 2-Tier Per-SCC Supercompiler + Traceability
- [x] `src/Supercompiler/Rules/{impl,spec,proof}.bend`: **ALL PROOFS CHECK** for `rule_step_is_eval_step` and `rule_reduce_is_eval_steps` (every book, typed or untyped).
- [x] `src/Supercompiler/Scc/impl.bend`: pure functional per-SCC call-graph partitioning and topological ordering (callees before callers, recursion flags).
- [x] `src/Supercompiler/{impl,spec,proof,tier1_opt_proof,driving_fold_proof,space_proof}.bend`: **ALL PROOFS CHECK** in Lean 4 for Tier-0 + Tier-1 soundness, completeness, Sands-guarded driving/folding, and `1.00x` `Program.largest` space preservation; plus `OriginId` side-tables and lazy deterministic `RewriteEvent` logs.

#### Slice C3 — Live Multi-Agent Session Engine + Incrementality + Effects
- [x] `src/Incremental/Trie/{impl,proof}.bend`: **ALL PROOFS CHECK** for persistent binary radix trie (`trie_get_after_set`, `trie_set_frame`, `trie_get_after_del`).
- [x] `src/Incremental/Engine/{impl,proof}.bend`: **ALL PROOFS CHECK** for `EPr.apply_delta_early_cutoff` and `EPr.clean_unit_reused`; interned def arena, 64-bit interface/body hashes, `DefDelta` + whole-book hash-diff adapter (`Engine.diff_books`), exact `ReadSet` invalidation, resumable `Fuel.resume` refinement, and incremental `CompiledUnit` caching (`Engine.sync_units`).
- [x] `src/Session/{impl,spec,proof}.bend` + `src/Session/Server/impl.bend`: **ALL PROOFS CHECK** for `SPr.run_to_session` and `SPr.batch_result_is_halt` (proving `Wasm.run_session` `status = 3` is a 100% backwards-compatible conservative extension of `Wasm.run`); pure multi-agent `Server.step` with flamegraph `ProfileSpan` recording; 886-byte emitted Wasm 3.0 multi-turn session binary verified end-to-end in both `src/Wasm/impl.bend` (`Wasm.run_session`) and Bun 1.5 (**13.1 ns/turn** across 100k live turns).
- [ ] `Session.NoWrongTrace`, `Session.NoOtherFailure` and `Session.EnoughMemory` for the new backend, for every session book. (`Session.InSubset` is proven for the current output.)
- [ ] **Formal Gating TODOs (in PR #12, before Step 8; the owner approved the 3 laws):**
  - [ ] **Traceability, 2 laws.** *The log is the truth:* for any def, replaying the rewrite log of the real compile on the source def gives exactly the optimized def. *Every function has the right origin:* each function of the final program that comes from the source names the source def it came from, and the compiler's own helper functions are marked as such. (A valid `OriginId` alone is not enough: a log that gives every event the same wrong def would pass.) Needed first:
    - The log must come from the optimizer that compiles. Today `Opt.trace_def` logs `Opt.def_one`, but the Router runs `Opt.book_tier1`.
    - An event must say which rule fired and where. Today `RewriteEvent` holds a def's size before and after, its `rule_tag` is always `1`, and `Origin.parent` is always `None`.
    - Source spans are not part of these laws: they come with the frontend (Step 8b). Today neither `Origin` nor `Def` holds one.
  - [ ] **Incremental equals fresh, 1 law:** for any book and any list of deltas, the emitted Wasm bytes equal those of a fresh compile of the final book, with the same optimization fuel per def. How much work an edit costs is measured by a benchmark, not stated as a law. (`EPr.apply_deltas_sync_eq_from_scratch` is weaker: it re-lowers the same engine state and compares units, not linked bytes.) Needed first:
    - Def order and ids must not depend on the edit history. Today a def that is removed and added again gets a new id and moves to the front.
    - [x] `Engine.diff_books` compares whole defs. (It compared only the hashes of a def's name, type and body, so it missed an edit that changes only the def's `o` flag.)
    - Diff a loaded book against the source defs. Today `Server.load_book.of` diffs it against `Engine.book_defs`, which holds the optimized bodies, so it sees an edit in each unchanged def that the optimizer changed.
  - [ ] **Scoped gating discipline:** the 3 laws above are `law`s in their own modules, enforced by `verdict.ts`, apart from `README.md`'s 8 core compiler laws (`Statements.lean`). Their statements are written first and shown to the owner, and the proofs then fill them unchanged.
- [ ] **Other known gaps (found in the review of PR #11 at `8d221a4`):**
  - [ ] No theorem says that the output of `FBump.compile_slice2` computes what `Eval` computes. `hsound_opt`, `hcomplete_nof` and `hcomplete_em` are assumptions of theorems about `Rc.compile_slice1`, and `FBP.compile_slice2_valid` and `FBP.compile_slice2_in_subset` do not mention `FBump.compile_slice2`. Prove the laws for the function that `src/main.bend` calls.
  - [ ] No compile path calls `Opt.drive` or `Opt.book_scc`. `Opt.book_tier1`, which the Router calls, does not go inside `Lam`, `Prj` or `Mat`. The state machine of the new backend has to do the driving and the folding.
  - [ ] `Engine.sync_units` caches units from `Lower.def_to_unit`, and nothing links them. `ServerCmd.compile` returns Wasm only when `main` is the identity. Make the engine cache and link the units of the new backend.
  - [ ] The script behind the 9-program benchmark (`108/108 MATCH=OK`) is not in the repo. Commit it.

### After PR #12: loops with known arguments, then the JIT question

- [ ] **Specialize recursive defs for known arguments.** The optimizer of PR #12 replaces a call by the code of the called def only when that def is small and does not call itself. So a loop never gets a version of its own for an argument that is known when the program is compiled, such as a constant list or a function.
  - **Experiment (2026-12-22, with the compiler of PR #12 at commit `8bdf990`):** the program is a small interpreter (`src/Compiler/bench/interp/`). It runs a script of 14 instructions once for each byte of a 1 MB input. One version reads the script from its input; the other has the same script as a constant in its source. Both took 162 ms (median of 7 runs in Node.js, optimization fuel 1000). So there is no measurable gain from the constant script.
  - **Idea:** when an argument of such a call is known, let the optimizer go into the called def too. Arguments that are the same in each round of the loop become part of the new code, and the others stay ordinary arguments. After one round the optimizer meets a state that it has seen before; it already jumps back to such a state, so the new loop closes by itself. This changes only which calls the optimizer goes into, and the proofs of PR #12 are written to hold for every such choice.
- [ ] **Then repeat the experiment, and decide how much of "Tiered JIT Supercompilation" (decision 4) to build.** The time that the constant script saves is the most that a JIT can save on this program, because a JIT learns the script only when the program runs.
  - The Wasm engine already recompiles hot functions to better machine code. A JIT of our own can add only code for values that are known at run time. `std://eval` (Step 8a) can give this on request.
  - A JIT that swaps functions while the program runs needs counters in the runtime and new laws about the swap. The laws of PR #12 don't change.
  - Tier 0 (compile an edited def with fuel 0 first, and with more fuel later) saves little at present: optimizing a def takes 2 to 3 ms on average. The code for fuel 0 is also larger, 25 times as large in one test.

### After PR #12: one copy of equal functions (idea)

- [ ] **Decide whether the compiler should keep only one copy of functions that are equal.** The compiler makes one or more functions of each def. Two functions are equal when their code is the same, or when it differs only in calls to functions that are equal themselves. Two functions that call themselves, and are the same in all else, are equal too.
  - **Gain:** a smaller compiled program. It runs the same steps, so it is not faster for this reason alone. So the idea is worth its cost only if the size matters, for example when a program is sent over a network.
  - **Measured (2026-12-22, once, by hand):** PR #12's compiler makes a Wasm module of 2.22 MB from our own compiler (`src/main.bend`). With one copy of each function, its code would be 75 KB smaller, which is 3.9% of that code. A generated program that repeats 6 patterns 1,000 times would be 82% smaller, so the gain depends on how much a program repeats itself.
  - **Cost:** when someone edits one of two defs that share a function, the compiler has to split the function again and update everything that calls it. A shared function also comes from more than one def, so the law *Every function has the right origin* would have to name all of them.
  - **Copies that the optimizer makes:** when it puts the code of a small def in place of a call, parts of that code can become functions of the caller. Two callers then have a copy each. The number above includes these copies.

### After PR #12: the compile service for many agents

The tasks below make one loaded book serve many agents at once. They make concrete what decision 4 says about agents ("Multi-Agent Sharing") and the forks that Step 8a names ("session forks"). Their order is by what a swarm of agents gains, by the numbers below; measure again before each task. Where a task changes what the server answers, it names the law to state first: a law of `src/Session/Server/spec.bend`, whose text the owner sees before its proof starts.

**Words.** An agent is a program that edits a book and wants its module. A candidate is one change that an agent tries. The server is the Wasm instance of `src/server.bend`: it keeps a book, takes requests and answers each. A request is a letter and what it needs (`C` asks for a compile). The host is the program that holds the instance and calls it for the agents. A compile makes an object for each side of a def: the side's functions, with names in place of numbers. The server's linker gives the numbers and cuts the module into pieces, and each reply to a compile is a part of the module with some of the pieces. The host joins the pieces to the bytes of the module, and its Wasm engine (Node or Bun here) makes the module from the bytes and runs it.

The server is a pure function of its requests. So a list of requests replays a session exactly, nothing that one server does reaches another, and a host can save a server and start a new one from the save (each module exports `save` and `load` for that).

| Measured on 2026-12-22 (commit `1718073`, Node 22.24, Bun 1.4.5, a busy machine: each time is an upper bound) | |
| --- | --- |
| Memory of a server after its first compile | 67 MiB for the 983 defs of the compiler that PR #12 replaced (a book file of 2.1 MB); about 450 MiB for 10,000 generated defs |
| Start of a server | 7 to 13 s from nothing for the 983 defs, over five runs; about 0.4 s from a saved server |
| An edit with its compile, in a series of 40 edits of the 983 defs | 17 M Wasm instructions at the 25 % quantile, 170 M at the median, 586 M at the mean. About 4 G instructions run in a second on this machine, so these are about 4 ms, 40 ms and 150 ms. An edit costs more when other defs took the code of the edited def in, because the server makes those again. |
| The host makes the module of our own compiler (3.4 MB) and runs it once on a small input | 23 ms in Node, 290 ms in Bun. So the host's share of a candidate can be larger than the server's. |

- [ ] **Measure what one candidate costs from end to end,** in each share: the edit with its compile, the joining of the pieces, the making of the module, and one run of a test. Do it in both Wasm engines, on three books of different sizes.
- [ ] **Forks: one server holds many lines of edits of one book.** A server holds one book today. Several agents can use one server through its host, but they all edit that one book: a change that one agent tries shows to all the others. A server for each agent keeps them apart, but then each agent has its own copy of the whole book.
  - **Idea:** a fork is a new line of edits that starts as a copy of another line. Bend never changes a value that exists, so a fork shares with the line that it came from all that stays the same, and costs only what its agent changes. Each request says which fork it is for. Two more requests make a fork and drop one.
  - **Law to state first:** each fork answers as a server of its own that got the requests of its line, those before the fork included.
  - **Limit:** a Wasm instance runs on one thread, so the agents of one server take turns. One server for each processor, each with many forks, is the likely form.
- [ ] **A request never takes longer than its sender allows.** Today the request `C` does the whole compile, and the parts only split the reply. On a server that many agents share, one first compile makes all of them wait for seconds. A request gets a budget, a number of steps of the optimizer. When the budget is used up, the server answers that the compile is not done, and goes on when that client asks for the next part.
  - **Law to state first:** the module that a client has at the last part does not depend on the budgets. (`a_client_has_the_fresh_module` allows any requests between the parts.)
- [ ] **A store of what the optimizer made, by content.** The key of a side is a hash of all that its compile reads: the def's term, the fuel, and the keys of the sides whose code it took in. The store has the object of each key. The forks of one server share one store at once. Through the host, the servers of other processors, a server after a restart and other machines share it too: a turn of the server can end with a question to its host in place of a reply, so a server can ask the host for a key before it calls the optimizer, and give the host each object that it makes.
  - **Gain:** two agents that write the same def pay for it once. A first compile can also use all processors: each server makes a share of the sides, and any server links the module from the store.
  - **Law to state first:** when each answer of the host is the object that a compile gives for the key, the client has the module of a fresh compile.
  - **Not proven by it:** that the host gives back what a server gave it. That is an assumption about the host, like the one that it joins the pieces as the law's client does.
- [ ] **Merge a fork into another line.** The difference between a fork and the line that it came from is a list of edits (`DefDelta` in `src/Incremental/impl.bend`). A merge applies that list to the target line and reports each def that both lines changed since the fork. For such a def the target keeps its own version; a merge never picks one of two versions by itself.
  - **Law to state first:** when the two lines changed no def in common, the merged book is the book of both lists of edits, in either order.
- [ ] **Tell an agent what an edit touches.** The engine in the server (`src/Incremental/Engine`) records, for each side, the names that its compile read, and for each name the defs that use it. From these records the server can answer two questions without a compile: which sides read a given def, and what changed in a line since a given point. An agent then knows what an edit costs before it makes it, and learns when a change in a line that it follows reaches the defs that it works on.
- [ ] **Many candidates in one request.** A request gives N versions of one def. For each one the server makes a fork, compiles, writes into its report what the request asks for (the size of the module, or the result of a test), and drops the fork. The agent then sends the best one as an edit. This saves N round trips, and the candidates share all work but that of their own def.
- [ ] **Run a def inside the server, for small tests.** Today a test of a candidate needs a new module in the host, which takes 23 ms in Node and 290 ms in Bun for our own compiler. An evaluator in the server runs a def on an input without a module. Each of its steps is slower than compiled code, so it pays only for small tests: measure both. `std://eval` (Step 8a) needs the same evaluator.
- [ ] **Write the protocol down, and one host for it.** The only description of the requests and replies is the code of `src/Session/Server/impl.bend`. A client in any language needs it as a text. The host program gives each agent a fork, spreads the forks over one server for each processor, saves the servers at intervals, and starts again from the last save after a crash.
  - **Who sent a request:** a request has no agent number. The host knows who sent it and how long the answer took, and the server's report of a compile says what that compile made. With forks, the number of the fork is in each request, so a report can be for one agent.

### Later (Steps 8–9)

- **Step 8a (Core — Checker, Refuter–Synthesizer & `std://` Stdlib):**
  - Proven Bend2 type-checker (`bendtt.lean` rules) + 5-domain refuter–synthesizer under `parable`'s Solver Contract (`src/solver_contract/`), wired directly into the live multi-agent session server and feeding typed facts to Slice C2's fast path — operating purely on Core `Book` / `DefDelta` with zero surface-syntax coupling.
  - **Generic structural lowering & proof-carrying rewrite rules (zero hardcoded stdlib names):** hardware layouts are driven by *shape*, not stdlib names (0-field enums -> unboxed `i64` tags, 1-ctor structs -> unboxed registers, `List<Word(8n)>` -> packed `ByteSlice` + `v128` SIMD, fixed-width `Word`/`F64` -> native ALU ops), so user types compile as fast as `std://` types. For domain-specific identities (in `std://` *or* user libraries), modules attach **proof-carrying rewrite rules** (GHC `RULES`, backed by a checked Bend2 `{lhs == rhs}` proof + non-worsening check so `enough_memory` holds and a buggy rule can never miscompile).
  - Reasoning runs over the whole loaded `Book` across all loaded URIs (`file://...`, `ws://...`, `mem://...` in-memory buffers), so a single atomic **Patch proposal** (`List<DefDelta>` + checked evidence `New` | `Equivalent` | `Strengthens` | `Subsumed` | `Refuted`) naturally spans multiple modules/files while only targeting **writable** URIs (never read-only/pinned imports). Proposals are never silently applied: the calling agent decides whether to accept or reject code/proof proposals (and can dry-run them in O(1) via persistent-trie session forks without touching disk), while any proposal touching a `law` requires human acceptance.
  - **`std://` standard library namespace** (`std://base`, `std://eval`, `std://https/...`, `std://ws/...`, collections, etc. — all imported with mandatory aliases and uniform capability policies). In particular, **`std://eval` (Proof-Carrying Mobile Code)** exposes the self-hosted proven checker + supercompiler + sandbox as `Std.eval(ExpectedType, fuel, mem_cap, caps, wire_bytes) -> Result<EvalError, ExpectedType>`: untrusted code + proofs sent over the wire (e.g., player/LLM-generated game spells pinned to a server/P2P fairness `law` via `&fn -> FairLaw(fn)`) are (1) verified by the Bend2 kernel against the host's exact pinned law hashes (rejecting `@unsafe`, holes, and unfilled laws before any code compiles), (2) compiled once and cached by content hash as a `CompiledUnit`, and (3) executed at native/Wasm speed inside strict `fuel`, `mem_cap`, and `Do` capability bounds—with zero external compiler binary needed on clients, servers, or P2P peers.
- **Step 8b (Surface — Custom-Syntax Frontend + Native In-Session Linter/Formatter):**
  - Incremental custom-syntax CST frontend (`parse_opt_fuel` for lowering/decision trees), plugging straight into the `DefDelta` boundary and printing Step 8a `Patch` proposals back into clean surface syntax.
  - Native first-class in-session linting & formatting built directly on that ONE CST + the Step 8a checker/solver (an equivalent, far faster engine built natively into the session—reusing `../bend-lint`'s directive syntax/grouping and `Finished | Pending` query pattern with zero external linter binary or TCP seam, unlocking provably safe `--fix`, plus an optional, toggleable monotone top-level section-order lint rule (project-configured, e.g. `imports` -> `types` -> `laws` -> `defs`, never bolted into the compiler, whose reorder fixes are provably `Equivalent` with zero cache invalidation)).
  - The checker is always the single source of truth, and each lint/format rule declares its cheapest **`Needs` tier**: (0) syntax/formatter only (CST, spans, written names — runs in microseconds even on broken files without waking the checker), (1) decls/call-graph (resolved canonical names & SCC index from `EngineState`), (2) type-aware (`Show`/`Same`/`Normal`/`TypeOf` queries on cached `TypeRef`s), or (3) proof/synth (verifying `Equivalent` fixes or synthesizing compliant patches). Lint rules query checked types/refuter and feed forbidden-construction constraints back into synthesis.
  - Directives follow `../bend-lint`'s exact syntax and grouping: `# bend-lint: expect-<scope> <rule>@<severity> -- <reason>` (pinned severity, unmet = error), `# bend-lint: disable-<scope> <rule> -- <reason> not-expected-because: <why>` (no severity, unused = warning), scopes `file` / `begin`…`end` (LIFO paired grouping) / `next` / `line`, stacked-directive ordering (`rule` -> `severity` -> `keyword`), and unsuppressible `bend-lint/...` meta-findings.
- **Step 9 (100% Proven Composite Native + GPU Backend — Zero Unproven Targets):**
  - **Formalized GPU (`src/Spirv/` + `src/Ptx/`):** formalize pure data-parallel subsets of **SPIR-V** (universal GPU target across Vulkan / Metal / DX12 / WebGPU — NVIDIA, AMD, Intel, Apple Silicon) and **PTX** (NVIDIA's CUDA ISA, backed by NVIDIA Research's formal PTX memory model, for direct CUDA execution with zero Vulkan translation) in Bend2 (disjoint buffers indexed by invocation/thread ID, zero locks/races — much smaller than `src/Wasm/`) and prove the same 4 `README.md` 2.5 laws for `on simt(gpu):` kernels. Large buffers stay GPU-resident behind opaque `GpuBuf` handles across `Do` turns to avoid copy overhead.
  - **Formalized Native CPU (`src/X86/`):** adapt an **x86-64** formal subset from `anthropics/rattle`'s Apache-2.0 `x86-model/` (avoiding any unproven C compiler in the trust chain), delivering real OS threads (`fork_join(cpu)`), native SIMD, and direct zero-copy DMA submission into Vulkan/SPIR-V alongside the already-proven Wasm 3.0 host target.

---

## Desired Custom Syntax (Step 8b)

Baseline rule: **assume current Bend2 syntax unless stated differently below.** All custom syntax features desugar cleanly to the proven Core (`DefDelta` + `Step = Halt | Do` + `OriginId` side-table) with zero changes to `bendtt.lean`.

1. **URI/URL Paths as Fallible Bidirectional Streams (Universal Security + Mandatory Aliases):**
   - Every import path is a typed URL/URI stream (`file://...`, `mem://...`, `https://...`, `ws://...`, `std://...` such as `std://base`, `std://eval`, `std://https/client.bend`, etc.), never a bare string.
   - **Mandatory aliases for everyone:** every import MUST bind an explicit alias (`import std://base as Base`, `import file://./math.bend as M`, `import ws://hub/shared as Hub`) — no implicit global imports, including the standard library.
   - **Bidirectional live modules:** an imported module stream (local file, web resource, or WebSocket peer) can push live `DefDelta` updates into the importer session and vice-versa. Inside the pure core, each stream tick lands as an immutable content-hashed revision so proofs, caching, and replay stay 100% deterministic.
   - **Fallible by default:** paths point to external resources that may be unreachable, unauthorized, or version-mismatched; resolution is explicitly fallible (returns structured error/capability state rather than crashing the compiler).
   - **Universal capability security:** because all external URI streams cross the `Do` host boundary, uniform capability policies (allowlists, read/write permissions, hash/lockfile pinning) apply equally to local files, remote URLs, WebSockets, and stdlib.

2. **Order-Independent Definitions & Mutual Module Imports:**
   - Top-level `def`, `type`, and `law` declarations may appear in **any order** in a file or module, and **mutual module imports** (`foo` imports `bar` and `bar` imports `foo`) are allowed whenever the **definition-level** graph is acyclic (or forms a valid terminating SCC). Projects that prefer strict file-level import DAGs can enable an optional `no_import_cycles` lint rule.
   - **Cheap lowering with zero incrementality/traceability penalty:** a linear skeleton pass extracts def names + free refs across all loaded URI streams -> runs per-definition SCC topological sort (`src/Supercompiler/Scc/`) before checking/lowering.
     - Non-cyclic defs (even across mutually importing modules) reorder automatically to satisfy Bend2's termination order.
     - Mutually recursive SCCs desugar into a single tagged-mode def (or emit a clear cycle diagnostic if non-terminating).
     - Because `EngineState` tracks dependencies and hashes per `DefId` (not per file or line position) and keeps spans in the excluded `OriginId` side-table, reordering defs or splitting across mutually importing modules triggers **zero extra cache invalidations** and preserves exact origin traces.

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
   - **Zero proof cost:** all compute policies preserve exact `Eval` semantics (`README.md` 1.2 untouched) and map directly onto `Offload.Kind` (`src/Backend/impl.bend`) and `ProfileSpan.kind`.

---

## Proposed Radically Different Syntax (Non-Indent-Based Is Likely Better for Incrementality)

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
