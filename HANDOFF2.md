# HANDOFF 2: the compression & architecture refactor (branch `feature/refactor-2`, Draft PR #51)

You are continuing the compression & architecture refactor on `/home/antigravity/MattCozendey/bend-bootstrap` (base `main` = `44b0df731cb4d6242caf4f5bf333e63831bb9e35`, Draft PR: https://github.com/MattCozendey/bend-bootstrap/pull/51). Read this file in full, then `AGENTS.md` (it reigns), then `README.md`.

## 0. CRITICAL FIRST STEP — NEW ORCHESTRATOR RULES & HARD LIMITS

1. **MANDATORY FIRST COMMAND FOR THE NEW ORCHESTRATOR:**
   You **MUST** branch `feature/refactor-3` from `feature/refactor-2` BEFORE committing anything! **NEVER** commit directly to `feature/refactor` or `feature/refactor-2`:
   ```bash
   git switch feature/refactor-2 && git switch -c feature/refactor-3
   ```
2. **Temporary files to delete in a dedicated final cleanup commit** (only before marking PR Ready for Review): `tools/refactor/` and this file `HANDOFF2.md`. Until then, **update `HANDOFF2.md` on every push** (broken/WIP proofs and all!).
3. **Hard limits (NEVER violate):**
   - `src/solver_contract/` is **fully off-limits** (do not rename or modify — verified 0 changes).
   - `bend/` submodule must **not** change, update, or rebuild (pinned at `6dda2093ab084e21529e1906b3d0e55b8b5ebe50`). Never link/junction `bend/` into git worktrees.
   - **Never weaken any law.** Record every changed `spec.bend` / law statement explicitly for the final PR report.
   - **NO WHITESPACE / NEWLINE MINIFICATION (HARD INTEGRITY RULE):** Never run line-joining or blank-line-stripping compactors (`def f(): body`, deleting blank lines between `def`s). Measure and report **BOTH** lines AND **real non-whitespace characters (`non_ws_chars`)** on every wave so every `%` claimed is 100% real AST/token/branch/param deletion.
4. **User-approved standing permissions on this refactor lineage:**
   - **Aggressive fixpoint sweeps (`Q1 = YES`):** Keep finding deeper abstractions until fixpoint (stop to check in with user after sweep 3 per `AGENTS.md` 2.1.3).
   - **Permanent from-scratch cycle after EVERY batch (user-confirmed):**
     1. **Fresh Within-`Shared` Compression (`Shared Pass N`):** Inspect ALL files in `src/Shared/` and `src/Targets/shared/` (runtime + proofs!) from scratch for duplicate concepts, newly exposed primitives, semantic/import domain leaks, forced eagerness, forced sequentiality, and hidden big-O.
     2. **Fresh Zero-Context Adversarial Second-Eyes Audit (`Audit #N`):** Spawn a **brand-new** read-only `research` auditor (zero prior context) auditing the ENTIRE repo (including updated `Shared` & `Targets/shared`) + live deterministic benchmarks (`cntfront.ts` vs `main`).
     3. **Derive Next Batch Fresh:** Do NOT blindly carry a stale pre-batch checklist; derive the next 6-engineer parallel batch directly from Audit `#N` + newly exposed `Shared` primitives.
   - **`AGENTS.md` / `README.md`:** Standing permission to update where needed (`shared-first-domains` already added to `AGENTS.md` rule `2.1.3.1` per `Q2 = YES`).
   - **`Model/` refactoring approved:** Unifying `Targets/*/Model/` general containers (`Lanes` -> `Shared/vec`, `Tree`/`Wasm.Bytes`/`Wasm.Refs` -> `Shared/bittree`) is explicitly approved.
   - **Parallel subagents expected:** User expects heavy parallel subagent usage (up to 6 disjoint engineers on 4 vCPUs / 15 GiB RAM; `chk.sh` paces RAM).
   - **Communication style (`AGENTS.md` 1.1–1.2 + `i-have-adhd`):** Short ASD-STE100 Simplified Technical English, active voice, concise bullets, clickable `file://` links, 1–2 decimal places on percentages (avoid 3-decimal `.` ambiguity for Brazilian user). Global question counter: `Q1` and `Q2` answered; next non-trivial question is **`Q3`**.

---

## 1. Optimization Axes & The 30%–50%+ Structural Vision

The user is aiming for **30%–50%+ REAL reduction** (measured in both lines AND `non_ws_chars`) through true structural & behavioral unification until fixpoint, with **ZERO regression** in runtime speed, compile time, check time, or law strength:

1. **One concept -> one representation** (second copy only if proven equal AND measured faster).
2. **Strict domain boundaries (`.agents/skills/shared-first-domains/SKILL.md`):** `src/Shared/` imports ONLY `Base` + `src/Shared/`; `src/Targets/shared/` never names concrete targets (`Wasm`, `Spirv`, `x86`, `PTX`); domain folders speak exclusively of their domain. Check BOTH import boundaries AND semantic domain logic on every pass.
3. **Zero loss on runtime, compile time, and check time** (bit-exact `SAME BYTES` output where semantics do not change).
4. **No forced sequentiality:** Swap linear folds / order-dependent layouts for parallel-allowing structures (`Leaf`, `Tree`, `BitTree`, `MonTree`, canonical Patricia `Trie`), even if current implementation stays sequential.
5. **No hidden `O(n^2)`+ / `O(2^n)`** across types, defs, laws, and proofs.
6. **No forced eagerness:** Eliminate strict call-by-value traps (`Bool.pick`, `Bool.and`/`Bool.or`, `&&`/`||`, `Maybe.default` evaluating expensive dead branches) and eager full-list materialization/parsing before cheap guards.
7. **Future scope preserved:** Multi-target (`WASM`, `SPIR-V`, future `x86`/`PTX`), proved **Incremental SPIR-V**, proved **per-lane SPIR-V stacks**, nested languages.

### Proven Bend2 Compiler Performance Laws (Measured on `front.wasm`!)
- **NEVER put a 3-scrutinee `match` inside a `~`-monomorphized hot runtime `def`** (e.g. `Shared/tree.bend:Tree.at.in`/`Tree.put.go`, `Shared/sort.bend:Sort.merge.go` in `733a889`): Bend's pattern compiler expands multi-scrutinee matches inside `~` into massive decision trees, causing **`+1.28 MB` WASM bloat and `+5.09%` instructions**! Bend's `Drive` ALREADY inlines simple single-scrutinee helpers (`Tree.if`) cleanly with zero closure overhead.
- **NEVER use `Ct.If`/`Or.then`/`And.then` lambda thunks (`u => ...`) in hot recursive runtime loops** (e.g. `Solver/Core/search_*` in `1f23a6e` caused **`+3.86%` instructions**): use **direct single-scrutinee `match`** (or tail-recursive `*.go(xs, hit, ...)` guard helpers) instead!

---

## 2. Exact Git & Verification State (Quota Handoff Snapshot)

### Two Key Commits on `feature/refactor-2`
1. **Last 100%-Verified Green Commit (`fail=0` across every changed file):** **`29ff209`** (code at `f5518cc`, `HANDOFF2.md` at `29ff209`).
   - `main` (`44b0df73`): `2,014` files | `829,100` L | **`45,853,339` non-ws chars**
   - `a0c374f` (pre-`PROOFS` Wave 1, 100% real): `2,054` files | `734,541` L (`-11.41%`) | **`41,978,526` non-ws chars (`-8.45%`)**
   - `29ff209` (`f5518cc`): `2,055` files | `709,556` L (`-14.42%`) | `41,980,211` non-ws chars (`-8.45%`) *(Note: `f5518cc` had Wave 1 formatting minification in `Solver/Theory`, which `PROOFS` already undid inside `c9c8744`!)*
2. **Latest Commit (Quota-Handoff WIP Checkpoint — UNVERIFIED WIP!):** **`c9c8744`**
   - `2,058` files | **`694,938` L (`-16.18%` vs `main`)** | **`39,633,355` non-ws chars (`-13.56%` REAL token reduction vs `main`!!)**
   - **Cut `-2,346,856` REAL non-whitespace chars across 601 files in ~1 hour** right before subagents hit `Individual quota reached` (`resource_exhausted`).
   - **IMPORTANT:** All 6 Batch 3B engineers were actively editing/checking when quota hit; `c9c8744` is **UNVERIFIED WIP** and almost certainly contains a few in-progress/broken proofs that must be checked and finished FIRST on `feature/refactor-3`!

### Exact Per-Slice State Inside WIP Commit `c9c8744` (6 Disjoint Slices)

| Slice / Owner | Files in `c9c8744` | Delta vs `29ff209` (Lines / Real `non_ws_chars`) | Exact Continuation & Broken/WIP Notes |
|---|---:|---|---|
| **1. `SHARED` (`src/Targets/Wasm/**`)** | `67` modified | `-4,531` L (`-4.5%`) / **`-359,144` non-ws (`-6.1%`)** | Hit quota mid-wave across `Wasm/Link/proofs/*`, `Wasm/Build/proofs/*`, `Wasm/Flat/proofs/*`, `Wasm/Emit/impl.bend`, `Wasm/Model/shared/*`. **First step:** `chk.sh` all 67 modified files in `src/Targets/Wasm/`, fix any unfinished edit, then finish the remaining `Wasm/Link/proofs/num_*` -> `Shared/bittree` + `Targets/shared/{place,word}` + `view_wasm` + `Native/view` rollout (target `-28k` to `-38k` L total). |
| **2. `LINK` (`src/Targets/Spirv/{Link,Code,proofs}/**`)** | `7` mod + **`1` NEW** | `-6,286` L (`-8.9%`) / **`-505,365` non-ws (`-11.2%`)** | Hit quota mid-wave! Already wrote **NEW `src/Targets/Spirv/Link/proofs/edit.bend` (`811` L — Incremental SPIR-V linker proofs!!)** and compressed `edit.bend`, `exp.bend` (incl. `Name.is_eq` blocker!), `ins.bend`, `ins_step.bend`, `ops_op.bend`, `ops_tag.bend`, `tests.bend`. **First step:** `chk.sh` all 8 files (especially `edit.bend` and `proofs/edit.bend`), finish any unfinished proof in `proofs/edit.bend`, then continue `ExecCtx`/`StateInv` demolition across the rest of `Spirv/Link/proofs/` (`61k` L left). |
| **3. `WALK` (`src/Targets/Spirv/{Machine,Shader,Model,Build}/**`)** | `28` mod + **`2` NEW** | `-8,666` L (`-14.6%`) / **`-397,163` non-ws (`-11.6%`)** | Hit quota mid-wave! Already wrote **NEW `src/Targets/Spirv/Machine/proofs/lanes.bend` (`144` L — per-lane SPIR-V stack proofs!)** and **NEW `src/Targets/Spirv/Machine/proofs/floats/common.bend` (`564` L)**, modified `Spirv/Machine/impl.bend`, `floats/*`, `module.bend`, `Spirv/Model/shared/{lane,shared/proofs/tree}.bend`, and `Spirv/Build/proofs/{code_names,plain_code,plain_labs,rt_len,rt_top_ok,status}.bend`. **WARNING:** `Spirv/Build/proofs/status.bend` blew up RAM (13.8 GB RSS) earlier when run full-file twice — ALWAYS check `status.bend` in small regex halves and inspect if any recent edit in `plain_code`/`rt_*`/`status.bend` caused unfolding blowup! **First step:** `chk.sh` all 30 files (small regex on `status.bend`), complete per-lane stack proofs & `Spirv/Model` `tree.bend` deletion. |
| **4. `PROOFS` (`src/Solver/**` excl. `solver_contract` + `src/Theory/**`)** | `390` modified | `+19,049` L (restored formatting!) / **`-206,290` non-ws (`-2.5%`)** | Already **undid ALL Wave 1+2 whitespace minification** (restoring idiomatic Bend2 formatting!), kept 100% of real wins (all 12 zero-thunk `Solver/Core/*.bend` runtime files from `f5518cc`, `hint_ask.bend` `Name.is_eq` decoupling, `ctx.bend`, `kind_view.bend`, 1,896 deleted unused imports), AND was mid-profiling `eval_fast.bend` when stopped! **First step:** `chk.sh` modified `Solver`/`Theory` files (`eval_fast.bend` + any edited structural files), commit clean, then continue real `non_ws_chars`-cutting `ctx.bend`/`view_term`/`kind_view` demolition across `Solver/Core/proofs/`. |
| **5. `DRIVE` (`src/Compiler/{Drive,Select,Flat,Runtime}/proofs/**`)** | `47` modified | `-6,928` L (`-3.5%`) / **`-231,503` non-ws (`-2.0%`)** | Hit quota mid-wave across `Drive/proofs/` (8 files incl. `val_kit.bend` `Name.is_eq` blocker!), `Flat/proofs/` (18 files incl. `refs.bend`, `asks.bend`, `bytes_walk.bend`), `Runtime/proofs/` (10 files incl. `arr_set.bend`, `arr_hold.bend`, `arr_kept.bend`), `Select/proofs/` (11 files). **First step:** `chk.sh` all 47 files, fix any unfinished edit, then finish `ArrEnv`/`Step` in `Runtime/proofs` + `Code`/`Flow`/`Native` view rollout across `Flat`/`Drive`/`Select`. |
| **6. `FRONT` (`src/Compiler/{Naive,Code,Build,Facts,Recode,Prims}` + `Incremental/Engine` + `Session/Server`)** | `59` modified | `-7,256` L (`-7.8%`) / **`-647,391` non-ws (`-12.0%`)** | Was literally in the middle of **`replace_file_content: Fix flds2.bend termination`** (in `Compiler/Naive/proofs/` or `Prims/proofs/`) when stopped — so expect **at least 1 broken termination proof (`flds2.bend`)**! Modified `Build/proofs` (11), `Code/proofs` (2), `Facts` (9 incl. `Facts/impl.bend`), `Naive/proofs` (16), `Prims` (8 incl. `Prims/impl.bend` + `Prims/proofs/kit.bend` `Name.is_eq` blocker!), `Recode/proofs` (10), `Incremental/Engine/proofs` (2), `Session/Server/proofs` (1). **First step:** fix `flds2.bend` termination + `chk.sh` all 59 files, then finish `Incremental/Engine/proofs` (`21.5k` L) & remaining `Naive`/`Build`/`Prims`. |

---

## 3. Benchmarks, Caught Regressions & Exact Fixes Ready to Land

### Deterministic Runtime Benchmarks (`cntfront.ts`, `front.wasm` vs `main` `44b0df73`)
- **`head3` (`375eace`) vs `main`:** **`-0.59%` to `-1.18%` WASM instructions**, **`-0.35%` to `-0.59%` allocated words**, `100% SAME BYTES`, comptime `-5.2%` (`52.8s -> 50.1s`).
- **Caught regression at `head4` (`7a0e5d0`) — 100% isolated by deterministic bisect (`U=src/Shared/shared.bend`):**
  1. `30208a5` (`Shared/ctrl.bend` + `wire.bend` + `num/{int,float}`): **bit-exact `0` instruction delta** (`427,372,349` vs `427,372,349`).
  2. **Step 1 (`+3.86%` instr, `+220 KB` WASM, from `1f23a6e`):** **ALREADY FIXED in `f5518cc`!** All 12 `Solver/Core/*.bend` runtime files now have `0` `Ct.If`/`Or.then`/`And.then` closure thunks.
  3. **Step 2 (`+5.09%` instr, `+11,319` words, `+1.28 MB` WASM, from `733a889`):** **STILL PENDING FIX!** Caused by `Shared/{tree,tree_nat,sort}.bend` switching single-scrutinee `Tree.if`/`Sort` to 3-scrutinee `match` inside `~`-monomorphized hot defs.
     - **Immediate fix (zero-risk, 2 minutes):** Restore single-scrutinee `Tree.if` / `Tree.nat` / `Sort` in `src/Shared/{tree,tree_nat,sort}.bend` (and matching proofs in `Shared/proofs/{tree,tree_nat,tree_all}.bend`, keeping `Way -> Path`, `bittree`, `set`, `vec` short-circuit fixes!).
  4. **Bonus runtime win NOW UNBLOCKED (`Name.is_eq`, 719 importers!):** All 4 files that previously blocked short-circuiting `src/Shared/shared.bend:228` (`Name.is_eq`) were touched in `c9c8744` (`Solver/Core/proofs/hint_ask.bend`, `Targets/Spirv/Link/proofs/exp.bend`, `Compiler/Drive/proofs/val_kit.bend`, `Compiler/Prims/proofs/kit.bend`). Once verified green, flip `Name.is_eq` from eager `Byte.is_eq(x, y) && Name.is_eq(xs, ys)` to zero-closure `match Byte.is_eq(x, y):`!
  5. **Then immediately re-benchmark `front.wasm` vs `main` (`base` is cached in `/tmp/bench_work/base/front.wasm` if same VM, else compile from `44b0df73`)** to verify we are **faster than `main` on instructions, allocated words, comptime, AND binary size** (plus capturing `FRONT`'s `73a1163` `O(2^d)->O(d)` `Segs.is_ok`, `O(n^2)->O(n)` `Bytes.ends`, and zero-closure `Front`/`Demand` wins!).

### Recorded `spec.bend` / Law Changes So Far (Report ALL in Final PR)
1. `src/Targets/Wasm/Link/proofs/num_puts.bend`: pre-existing `fun.fine` strengthened `fits(32n, 1n+u)` -> `fits(32n, u)`.
2. `src/Targets/Wasm/Build/spec.bend`: `Bui.Out.{log,obj}` -> `Wk.Out.{log,obj}` (module move only; identical meaning).
3. `src/Session/Server/spec.bend`: `Bui.Walk`/`Bui.Homes.has`/`Bui.Program.walk`/`Bui.Out.*` -> `Wk.*`, and `Cmd.*`/`Reply.*`/`Live`/`Do`/`End` -> `Sc.*` (`Session/Server/core.bend`; module move only; `Incremental/Engine/spec.bend` is 100% unchanged).
4. `src/Targets/Spirv/spec.bend` and `src/Targets/Spirv/Link/spec.bend`: 0 changes.

---

## 4. Exact Action Plan for the Next Orchestrator (on `feature/refactor-3`)

1. **Branch immediately:** `git switch feature/refactor-2 && git switch -c feature/refactor-3`
2. **Stabilize & Finish Batch 3B (`c9c8744`) with 6 disjoint engineers** (one per slice in Section 2's table!):
   - Verify EVERY modified/new file in `c9c8744` via `PATH="$HOME/.local/bin:$PATH" tools/bend-synth/chk.sh <file>` (watch RAM on `Spirv/Build/proofs/status.bend` — run in small regex halves!), fix any half-finished edits (including `FRONT`'s `flds2.bend` termination fix!), and finish each slice's high-ROI Batch 3B demolition targeting **`-150k` to `-220k` more REAL lines & proportional `non_ws_chars`** (`-32%` to `-40%+` vs `main`!).
   - Make sure **BOTH mandatory SPIR-V deliverables** finish 100% `fail=0`:
     - Proved **Incremental SPIR-V** (`Targets/Spirv/Link/proofs/edit.bend` + `edit.bend` runtime fixes)
     - Proved **Per-Lane SPIR-V Stacks** (`Targets/Spirv/Machine/impl.bend` + `Machine/proofs/lanes.bend` + `Link/proofs/` adaptation)
   - Commit each verified slice cleanly (NEVER `git add -A` while siblings edit; report both lines AND `non_ws_chars`; update `HANDOFF2.md` on every push!).
3. **Land the 2 Quick Shared Runtime Fixes + Re-Benchmark vs `main`:**
   - Fix `733a889` (`Shared/{tree,tree_nat,sort}.bend` multi-scrutinee regression -> clean single-scrutinee `Tree.if`/`Sort`).
   - Flip `Shared/shared.bend:Name.is_eq` (719 importers!) to short-circuiting `match` once all 4 blockers are verified green.
   - Run deterministic `cntfront.ts` runtime + comptime benchmark vs `main` (`44b0df73`) — confirm `< main` on instructions, words, comptime, and `100% SAME BYTES`.
4. **Fresh Shared Pass 3 (from scratch on `src/Shared/` & `src/Targets/shared/`):**
   - Inspect ALL files in `src/Shared/` and `src/Targets/shared/` (runtime + proofs!) from scratch:
     - Check domain leaks (import AND semantic), including `Targets/shared/target.bend` -> `Session/impl.bend` reverse leak.
     - Promote target-free data structures (`Targets/shared/label.bend:Sorted.*` with zero closures, `Targets/shared/place.bend:Sums` -> `MonTree`).
     - Fix paired eagerness (`Targets/shared/backend.bend:Homes.are_in.by` + `Engine/proofs/*`, `Targets/shared/build.bend:Bytes.build` + `{Wasm,Spirv}/proofs/build.bend`, `Shared/num/float.bend` L1–599 paired with `Compiler/Prims/impl.bend` if safe!).
     - Compress/unify newly exposed shared primitives.
5. **Fresh Zero-Context Adversarial Second-Eyes Audit #3 -> Derive Batch 4 Fresh:**
   - Spawn a **brand-new** zero-context `research` auditor auditing the ENTIRE repo (including `Shared` & `Targets/shared`) against `.agents/skills/{shared-first-domains,erasure,thermo-nuclear-code-quality-review,cyclomatic-complexity}/SKILL.md`.
   - Derive Batch 4 fresh to push deeper into **`-35%` to `-50%+`** (remaining big levers: target-abstract `Nt` machine simulation `Targets/shared/proofs/sim.bend`, `Wasm/Emit` vs `Spirv/Code` lowering unification, `Compiler/Levels` + `Drive:Env` -> `Shared/ralist` deleting `Compiler/Levels/`, `Compiler/Names:Trie` -> canonical parallel `Shared/trie` benchmarked via `cntfront.ts`, `Compiler/Drive/impl.bend` `6,448` L monolith decomposition, `Compiler/Flow/impl.bend:Code.fits` + `Select/Flat/Drive/Build` paired update).
   - Repeat `Shared Pass N -> Fresh Audit #N -> Batch N+1` until fixpoint (stop and ask user after sweep 3 per `AGENTS.md` 2.1.3).
6. **Final Verification & Cleanup Batch:**
   - Regenerate `src/Program/Generated/{Program,Need}.lean`, compile whole `src/main.bend`, run `bun src/Joining/generate.ts`, `lake build`, `scripts/Trusted.lean`, `bun run typecheck`.
   - Idle-CPU runtime (`cntfront.ts`), comptime, and checktime (`cmpchk.sh`) benchmarks vs `main` (`44b0df73`).
   - Update `frozen/` (`BendLaws.lean` with `WRITE=1`, `Statements.lean`), run `FRESH=1 bun tools/verdict.ts WORK`, `tools/selfhost.ts`, `tools/milestones.ts`, `cost.ts`, rebuild `bin/*.wasm` if needed.
   - Update `README.md` / `AGENTS.md` only where inaccurate.
   - **Dedicated final cleanup commit:** delete `tools/refactor/` and `HANDOFF2.md`, then report final size reduction (lines AND `non_ws_chars`, proven area apart from runtime code) and complete old-vs-new spec/law diff table.

---

## 5. Environment & Traps
- **Toolchain:** Always prepend `PATH="$HOME/.local/bin:$PATH"` (`bun 1.5.0` for multi-memory WASM, `Lean 4.34.0`, `Lake 5.0.0`).
- **Checking proofs:** Always check every changed file by its own name via `tools/bend-synth/chk.sh FILE [REGEX]` (never `chkdefs` directly; `chk.sh` trusts imports!). On `Spirv/Build/proofs/status.bend` or `Spirv/proofs/laws.bend`, check in regex halves to stay under `7 GB` RSS.
- **RAM monitoring:** Check `free -h` / `ps` if `chk.sh` stalls (orphaned `chkdefs` processes can hold 8–14 GB RAM).
- **Bend2 traps:** `type Foo<A: Data> is Data:` (no `~` on type params; `~` on `def` params); `Set` is reserved in `Base`; dot-segment identifiers cannot start with digits (`and4.a`, not `and4.1`); never `match` a pattern var after local `+x = ...`; left-to-right structural termination; `~` values must be closed; `Bool.pick`/`Bool.and`/`Bool.or`/`&&`/`||`/`Maybe.default` are strict; avoid 3-scrutinee `match` inside `~`-monomorphized hot runtime defs and avoid lambda-thunk helpers (`Ct.If`/`Or.then`) in hot recursive runtime loops (use direct single-scrutinee `match`).
