# TODO_NEON

Neon's plan for the fast, incremental, traceable, multi-agent Bend2 supercompiler.
`README.md` reigns over this file; where they disagree, `README.md` is right.

## The Goal

A miraculously fast, scalable, traceable, incremental Bend2 supercompiler—written and proven in Bend2,
self-hosted, and designed for **many simultaneous agents** communicating with one live Bend program
(combining fast indexing/retrieval with `parable`'s refuter–synthesizer Solver Contract).

The existing proven compiler (`src/Compiler/`) stays intact as the always-sound fallback.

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
| **Traceability** | Origin metadata + optional rewrite log. | **`OriginId` (`u32`) side-table excluded from term hashes/equality** + **lazy deterministic rewrite logs** (re-run only the inspected SCC with tracing on). | Zero cache misses on span/comment edits and zero runtime overhead on the hot path. |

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

4. **Incrementality, Multi-Agent Sharing & Traceability:**
   - **Core Delta Boundary:** `DefDelta` (`UpsertDef` / `RemoveDef`), fed either directly by agents/synthesizer/refuter or via linear-time per-def hash diff on `bend -o` books.
   - **Hash-Consed Arena:** Interned `u32`/`u64` IDs + SIMD structural hashes in persistent 16/32-way radix tries (in-place reuse when RC = 1).
   - **Salsa Query Engine:** `parse -> elab -> check -> supercompile(scc, fuel) -> codegen(target, def) -> link(session)` with early cutoff and exact read sets.
   - **Multi-Agent Solver Integration:** One shared `CompiledInstance` + shared learned lemmas/cores/normal-form cache + per-agent `Solver.Session` cursors, cooperatively fuel-sliced.
   - **Traceability:** `OriginId` side-table excluded from equality/hashing; name section from origin chains; lazy deterministic rewrite logs per SCC.

5. **Multi-Target & Composite Execution Seam:**
   - Per-def `CompiledUnit` (relocatable target code + symbol refs + origin map) decouples incremental caching from target linking.
   - Pure `Offload` seam lets future composite targets (e.g., `Native C + WGSL/SPIR-V/PTX` + tagged fallback) run pure parallel kernels / Solver Contract candidate batches on GPU with compositional `Eval` simulation proofs.

---

## Execution Plan

### Phase A — Lock Thin Contracts (Current)

Define the minimal, target-independent Bend2 contracts and draft law statements (for owner review per `README 4.1`):
- [ ] `src/Session/` (`impl.bend`, `spec.bend`): `Step` protocol (`Halt` / `Do`), interaction trace semantics, `Wasm.run_session` (status `3`), and proposed session forms of `README 1.3`, `1.6`, `2.5`, `3.1`.
- [ ] `src/Incremental/` (`impl.bend`, `spec.bend`): `DefDelta`, `FuelResult` (`Fixpoint` / `OutOfFuel`), resumable step-machine contract, `OriginId` side-table, and read-set early-cutoff contract.
- [ ] `src/Backend/` (`impl.bend`, `spec.bend`): target-agnostic `CompiledUnit`, `Offload` contract, and `Router` seam.
- [ ] Review and approve the law statements before Phase B/C implementation.

### Phase B — Step 5: Dual-Workload Runtime Bake-Off

Measure on Bun (JSC) and V8 across **both** workloads:
1. **Batch self-compile hot paths** (Step 3 profile: term walk/copy, cell alloc/free, dispatch loop).
2. **Live session hot paths** (persistent radix-trie updates, hash-consing/interning, incremental Wasm chunk `memcpy` patching, `run` resume latency).

Compare:
- Linear memory (64-bit tagged words, sized nodes, RC with in-place reuse) vs Wasm GC.
- Value-passing calling convention (no term copying at calls).
- `call_ref` vs `br_table` dispatch.
- Wasm SIMD for byte lists, hashing, and equality.

Winner is locked and proved in Phase C; losers are only measured.

### Phase C — Steps 6 & 7: Build & Prove in 3 Vertical Slices

#### Slice C1 — Fast Native Backend (`compiler_opt_fuel = 0`)
- Winning Step 5 runtime + native codegen for all defs over structured-loop CIR.
- `CompiledUnit` per-def emission + router with existing compiler as fallback.
- Full `Eval` simulation proofs per compiler rule and runtime routine + `Program.need` / `Program.frames` bounds.
- Raise `Program.memory` cap from `2^16` to `2^48` pages once the new backend covers every program.

#### Slice C2 — 2-Tier Per-SCC Supercompiler + Traceability
- ANF + Join Points lowering and residualization (proven round-trip with `Eval`).
- Tiny proven atomic rewrite calculus + Sands' strong-improvement guarded folding.
- Tier-0 linear pass + Tier-1 targeted driving/MSG/folding, resumable `(state, compiler_opt_fuel)` state machine, cost/size budget guard.
- `OriginId` side-table, origin-based Wasm name section, lazy deterministic per-SCC rewrite log.

#### Slice C3 — Live Multi-Agent Session Engine + Incrementality + Effects
- Hash-consed interned arena + persistent radix tries (RC in-place reuse).
- `DefDelta` ingestion + linear-time whole-book hash-diff adapter.
- Salsa memoized query engine (interface/body hashes, read sets, early cutoff, resumable fuel cache).
- Incremental Wasm module patching/linking from cached `CompiledUnit`s.
- `Halt` / `Do` session & effect runtime (`status = 3`), internal effect handler fusion, and full session-law proofs.

### Later (Steps 8–10, Unchanged Sequence)

- **Step 8:** Checker + refuter–synthesizer under `parable`'s Solver Contract (`src/solver_contract/`), wired directly into the live multi-agent session server and feeding typed facts to Slice C2's fast path.
- **Step 9:** Custom-syntax incremental frontend (`parse_opt_fuel` for lowering/decision trees), plugging straight into the `DefDelta` boundary.
- **Step 10:** Composite native + GPU target (e.g., `Native C + WGSL/SPIR-V/PTX`) via the `CompiledUnit` + `Offload` seam.
