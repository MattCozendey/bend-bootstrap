# HANDOFF 2: the compression refactor (branch `feature/refactor-2`, Draft PR #51)

You are continuing the compression & architecture refactor on branch `feature/refactor-2` (branched from `feature/refactor` `efff13d`, base `main` = `44b0df73`). Draft PR: https://github.com/MattCozendey/bend-bootstrap/pull/51. Read this file in full, then `AGENTS.md` (it reigns), then `README.md`.

## 0. Before Anything Else (Next-Orchestrator Rules & Hard Limits)

1. **IF YOU ARE A NEW ORCHESTRATOR picking up from a handoff: start a NEW branch `feature/refactor-3` from `feature/refactor-2`! NEVER commit directly to `feature/refactor` or `feature/refactor-2`:**
   `git switch feature/refactor-2 && git switch -c feature/refactor-3`
2. **Temporary files to delete before marking PR Ready for Review** (in a dedicated commit): the entire `tools/refactor/` folder and this file `HANDOFF2.md`. Until then, **keep `HANDOFF2.md` up to date on every push** (broken/partial proofs and all!).
3. **Hard limits**:
   - `src/solver_contract` is **fully off-limits** (do not rename or modify).
   - The `bend/` submodule must **not** change (pinned at `6dda2093ab084e21529e1906b3d0e55b8b5ebe50`). Never link/junction `bend/` into git worktrees.
   - Do **not** weaken any law. Record every changed `spec.bend` / law statement explicitly for the final PR report.
4. **User-approved standing permissions on this refactor lineage**:
   - **Aggressive fixpoint sweeps (Q1 = YES):** Keep finding deeper abstractions until fixpoint (stopping after sweep 3 to check in per `AGENTS.md` 2.1.3). **Every pass of the fixpoint loop MUST spawn a fresh adversarial Second-Eyes Auditor** (new session, zero anchor bias) doing manual semantic + anti-unification (LGG) review alongside deterministic scans.
   - **Within-`Shared` compression after EVERY batch:** Compress inside `src/Shared/` (and `src/Targets/shared/`) right after each batch lands so duplicate shared helpers never propagate downstream.
   - **`AGENTS.md` / `README.md`:** Standing permission to update where needed (already added `shared-first-domains` to `AGENTS.md` rule `2.1.3.1` per Q2 = YES).
   - **`Model/` changes approved:** User explicitly approved unifying `Targets/*/Model/` general containers (`Lanes` -> `Shared/vec.bend`, `Tree`/`Wasm.Bytes` -> `Shared/bittree.bend`).
   - **Draft PR #51:** Push checkpoints to Draft PR #51 so work is never lost, updating `HANDOFF2.md` on every push.

## 1. Optimization Axes & The 30%–50%+ Structural Vision

The user is NOT aiming for a 10% polish — `-10%` is a baby number. Aim for **30%–50%+** reduction through true structural abstractions, with **ZERO regression** in runtime, compile time, check time, or law strength:

1. **One concept -> one representation** (second copy only if proven equal AND measured faster).
2. **Strict domain boundaries (`.agents/skills/shared-first-domains/SKILL.md`):** `src/Shared/` imports ONLY `Base` + `src/Shared/`; `src/Targets/shared/` never names concrete targets (`Wasm`, `Spirv`, `x86`, `PTX`); domain folders speak exclusively of their domain.
3. **Zero loss on runtime, compile time, and check time** (bit-exact output where semantics don't change).
4. **Parallel-allowing structures:** Replace sequential `List` folds over associative ops and order-dependent structures (`Nm.Trie`, sequential `Labels`) with parallel-allowing ones (`Leaf`, `Tree`, `BitTree`, canonical Patricia `Trie`), even if current implementation stays sequential.
5. **No hidden `O(n^2)`+** across types, defs, laws, and proofs.
6. **No forced eagerness:** Eliminate strict call-by-value traps (`Bool.pick`, `Bool.and`/`Bool.or`, `Maybe.default` evaluating dead branches) and eager full-list materialization where a lazy/short-circuiting interface allows skipping work.
7. **Future scope preserved:** Multi-target (`WASM`, `SPIR-V`, future `x86`/`PTX`), incremental SPIR-V, multi-lane SPIR-V, nested languages.

### The 4 Structural Levers That Unlock `-30%` to `-50%+` (from 750k-line repo autopsy)
Autopsy of remaining `src/`: `70,311` defs (avg `10.6` L/def — tens of thousands of 5-line `.if`/`.go` trampoline `def`s), **`138,986` `case` lines** (~40% of repo!), **`34,581` `Equal.trans`/`cong`/`sym` lines**, **`21,192` `%` rewrite lines**, and **`235k` lines (`31.3%`) across `Targets/Spirv` + `Targets/Wasm`**:
1. **Universal target-abstract `Nt` machine simulation (`Targets/shared/proofs/sim.bend`, `235k` L surface):** Parameterize `Nt.Ins`/`Exp`/`Test`/`Op`/`Cell`/`Prim`/boot/turn/session simulation over a compile-time `~Machine` contract so WASM, SPIR-V, and future x86/PTX only prove their thin instruction-level bridge instead of `60k` L each.
2. **Roll out IR child-shape views + generic eliminators across ALL 1,800+ proof files (`139k` `case` lines):** Wherever applied so far, files shrank **`70%–98%`** (`rt_labs` `-98%`, `plain_frames` `-94%`, `found` `-86%`, `world_eq` `-77%`, `bits_kept` `-73%`) AND checked faster. Apply systematically across `Solver/Core/proofs` (`95k`), `Drive/proofs`, `Select/proofs`, `Flat/proofs`, `Runtime/proofs`, `Theory/proofs`, `Naive/proofs`, `Engine/proofs`, `Wasm/Link/proofs`, `Spirv/Link/proofs` — plus generic `Bool`/`Maybe`/`List` eliminators to kill 5-line `.if`/`.go` trampoline `def`s.
3. **Unified reflection + rewrite kit (`55k` L of manual `Equal.trans`/`cong` + `%`):** Unify `Shared/proofs/{lin,linear,u32_group}` + generic state-framing combinators so multi-step arithmetic & memory-framing chains collapse into 1-line calls.
4. **Collapse shared compiler/target `impl`s:** One shared `~Backend` linker, `Wasm/Emit` vs `Spirv/Code` `Nt` lowering, `Model/` bit-trees (`Spirv/Model` `Tree`, `Wasm/Model` `Wasm.Bytes`), `Compiler/Levels` + `Drive:Env` -> `Shared/ralist`, `Compiler/Names:Trie` -> canonical parallel `Shared/trie`, `Val`/`Prim`/`Def` equalities.

## 2. Current State (`feature/refactor-2` @ `f5518cc`)

### Committed Size vs `main` (`44b0df73`)
- **All `src/**/*.bend`:** `829,100` -> `~709,600` (**`~-119,500` net L / `-14.4%` committed**, plus `~-16.4k` L live across the other 5 active Batch 3B engineers -> **`693,184` L live = `-16.4%` vs `main`!**).
- **Broken proofs in committed `HEAD` (`f5518cc`):** **NONE (`0` failures)** — every committed wave verified `fail=0` file-by-file via `tools/bend-synth/chk.sh`.
- **Boundary leaks:** **0** non-`Shared` imports inside `src/Shared/`; **0** concrete-target (`Wasm`/`Spirv`) imports inside `src/Targets/shared/`. *(Remaining architectural note: `Targets/shared/target.bend` imports `Session/impl.bend` for frozen `T.Right` — needs coordinated spec/Lean move in final polish.)*

### Verified Benchmarks vs `main` (`44b0df73`) — REGRESSION STEP 1 FIXED, STEP 2 QUEUED
- **`head3` (`375eace`) vs `main`:** **`-0.59%` to `-1.18%` WASM instructions**, **`-0.35%` to `-0.59%` allocated words**, `100% SAME BYTES`, comptime `-5.2%`.
- **Caught regression at `head4` (`7a0e5d0`) — 100% isolated by deterministic counters (`shared.bend`):**
  - `30208a5` (`Shared/ctrl.bend` + `wire.bend` + `num/{int,float}`): **bit-exact `0` instruction delta**.
  - **Step 1 (`+3.86%` instr, `+220 KB` WASM, `1f23a6e`):** **FIXED in `f5518cc`!** All 12 `Solver/Core/*.bend` runtime files now have `0` `Ct.If`/`Or.then`/`And.then` closure thunks (replaced with zero-closure direct `match`/`*.go`).
  - **Step 2 (`+5.09%` instr, `+1.28 MB` WASM, `733a889`):** `Shared/{tree,tree_nat,sort}.bend` 3-scrutinee `match` inside `~`-monomorphized defs. **Action:** restore clean single-scrutinee `Tree`/`Sort` (keeping `Way -> Path`, `bittree`, `set`, `vec`) right after Batch 3B lands, then re-benchmark to confirm `< main` on instructions, words, and binary size!
- **Checktime:** Equal or dramatically faster across every compressed giant (`Spirv/Link/proofs/tests.bend` 9.5x; `Shared/proofs/bits.bend` 4.7x; `weight_lam.bend` 3.6x; `asks.bend` 2.4x; `Spirv/Machine/proofs/module.bend` >2x; `plain_frames` 48% faster; `plain_code` 35% faster; all 3A views check in `0.3s–0.4s`).

### Landed Milestones on `feature/refactor-2` (all `chk.sh` `fail=0`)
- **Batch 3B Wave 1 (`f5518cc` — `PROOFS`, **`-24,985` net L**, `413/413` `fail=0`, `0` spec changes):**
  - Eliminated 100% of `1f23a6e` closure-thunk regression across all 12 `Solver/Core/*.bend` runtime files (`live`, `turns`, `propose`, `search_*`, `small`, `solver`, `rest`).
  - Decoupled `Solver/Core/proofs/hint_ask.bend` from unfolding `Sd.Name.is_eq` (1 of 4 blockers cleared).
  - Created `Solver/Core/proofs/ctx.bend`, extended `kind_view.bend`, compressed `Solver/Core/proofs` (`-21,371` L), `Solver/Program/proofs` (`-1,113` L), `Theory/proofs` (`-2,501` L). (`PROOFS` now running Wave 2 deeper structural demolition!)
- **Batch 3A Foundation & Critical Runtime Fixes (`1cffac0`, `b00ddf4`, `240343a`, `73a1163`):**
  - `SHARED` (`1cffac0`): single-pass `BitTree.add32` proved, `Shared/proofs/lin.bend` collapsed from 2 parallel engines into 1, 30+ missing proof combinators added to `Shared/proofs/{kit,bools,list,nat,u32}.bend`, fixed `Int.mod_width.step` eagerness; mapped exact 4 files blocking `Name.is_eq` short-circuiting (`Solver/Core/proofs/hint_ask:129`, `Spirv/Link/proofs/exp:3895`, `Drive/proofs/val_kit:161`, `Prims/proofs/kit:161`).
  - `LINK` (`b00ddf4`): NEW `Compiler/Native/proofs/view.bend` (`1,544` L, all 143 `Nt.{Cell,Wd,Exp,Ins,Test,Op,Prim}` ctors in `0.3s`), extended `Targets/shared/proofs/word.bend` (`0.4s`) for BOTH Wasm & Spirv, zero-closure `Targets/shared/place.bend`.
  - `DRIVE` (`240343a`): completed `Book/proofs/view_term.bend` (`0.4s`), `Compiler/Code/proofs/view.bend` (`0.3s`), `Compiler/Flow/proofs/view.bend` (`0.3s`) with full `Cd`/`Fl`/`Bk.Term` inductive views & catamorphisms.
  - `FRONT` (`73a1163`): fixed **`O(2^d) -> O(d)`** `Front/Load:Segs.is_ok`, **`O(n^2) -> O(n)`** `Front/Parse:Bytes.ends`, `O(1)` `Seg.is_{up,here}`, zero-closure `Front/Parse/tokens`, `Front/Short:Num.put`, `Front/Emit/{impl,state,types}`, `Front/Load/reach`, `Demand/{graph,impl}` (`Solver.sync_book`, `Check.resolved`).
- **Shared Pass 2 (`30208a5`..`7a0e5d0`, `-3,974` net L):** `Shared/ctrl.bend`, zero-`Nat` `Shared/wire.bend`, unified all 3 linear solvers into `Shared/proofs/lin.bend`, crushed `bits.bend` (`-55%`, 4.7x faster), `amount.bend`, `bittree.bend`, `Targets/shared/proofs/*` (`-462` L).
- **Batch 1 + Batch 2 (`-95,260` net L):** unified `Wasm`/`Spirv` `Build`/`Link`/`word`, `Theory/proofs` (`-13.3k` L), `Select`/`Drive` (`-11.4k` L), `Spirv/Build`+`Flat` (`-9.2k` L), `Spirv/Machine`+`Wasm/Link` (`-6.2k` L), 3 leaf-trees -> `Shared/leaf`, `Solver/Program/reader` -> `Shared/bittree`, `Wasm/Model/simd:Lanes` -> `Shared/vec`, Incremental SPIR-V (`42c5e8f`: `Engine/core`, `Server/core`, `Spirv/Link/edit` — proof in progress in Batch 3B!).

### Recorded `spec.bend` / Law Changes So Far (report all in final PR)
1. `src/Targets/Wasm/Link/proofs/num_puts.bend`: pre-existing `fun.fine` condition strengthened from `fits(32n, 1n+u)` to `fits(32n, u)`.
2. `src/Targets/Wasm/Build/spec.bend`: `Bui.Out.{log,obj}` -> `Wk.Out.{log,obj}` (module move only; identical meaning).
3. `src/Session/Server/spec.bend`: `Bui.Walk`/`Bui.Homes.has`/`Bui.Program.walk`/`Bui.Out.*` -> `Wk.*`, and `Cmd.*`/`Reply.*`/`Live`/`Do`/`End` -> `Sc.*` (`Session/Server/core.bend`; module move only, identical meaning; `Incremental/Engine/spec.bend` is 100% unchanged).
4. `src/Targets/Spirv/spec.bend` and `src/Targets/Spirv/Link/spec.bend`: 0 changes.

## 3. Permanent From-Scratch Cycle (Active: Batch 3B Full Demolition — All 6 Engineers Running!)

**Rule (user-confirmed):** Do NOT execute stale checklists! After EVERY batch lands:
1. **Fresh Within-`Shared` Compression (`Shared Pass N`):** Inspect ALL files in `src/Shared/` and `src/Targets/shared/` from scratch (runtime + proofs).
2. **Fresh Adversarial Second-Eyes Audit (`Audit #N`):** Brand-new zero-context `research` auditor auditing the ENTIRE repo + live deterministic benchmarks.
3. **Derive Next Batch Fresh:** Build the next 6-engineer parallel batch directly from Audit #N's findings targeting **-30% to -50%+**.

### Active Batch 3B (Derived Fresh from Audit #2 — Targeting `-168k` to `-226k` Net Lines -> `-32%` to `-40%+` vs `main`!)
All 6 disjoint engineers running simultaneously right now:
1. **`SHARED`** (`src/Targets/Wasm/**`, `100.7k` L -> target `-28k` to `-38k` L): `Wasm/Model` `Bytes`/`Refs` -> `Shared/bittree`, roll out `view_wasm`, `Native/view`, `Targets/shared/{place,word}` across `Wasm/{shared,Flat,Build,Link}/proofs`.
2. **`LINK`** (`src/Targets/Spirv/{Link,Code,proofs}/**`, `70.7k` L -> target `-28k` to `-36k` L): fix `edit.bend` eagerness & `O(N)` `Tree.top` + **PROVE Incremental SPIR-V (`Spirv/Link/proofs/edit.bend`)**, crush `Spirv/Link/proofs` via `ExecCtx`/`StateInv` + `Native/view` + `Targets/shared/proofs/word`, unblock `exp.bend:3895` (`Name.is_eq`).
3. **`WALK`** (`src/Targets/Spirv/{Machine,Shader,Model,Build}/**`, `59.1k` L -> target `-20k` to `-27k` L): implement & prove **per-lane SPIR-V stacks** (`LaneBase = Mul(Exp.lane{}, Stride)`), delete `Spirv/Model` `tree.bend` -> `Shared/bittree`, crush `Machine/proofs/{floats,module}` & `Build/proofs/{plain_code,rt_*}`.
4. **`PROOFS`** (`src/Solver/**` excl. `solver_contract` + `src/Theory/**`, `148k` L -> target `-35k` to `-48k` L): fix `1f23a6e` thunk regression + `O(n^2)` `List.append` + eager `Hits.has`, build `Solver/Core/proofs/ctx.bend`, crush `Solver/Core/proofs` & `Theory/proofs`, unblock `hint_ask.bend:129` (`Name.is_eq`).
5. **`DRIVE`** (`src/Compiler/{Drive,Select,Flat,Runtime}/proofs/**`, `199k` L -> target `-45k` to `-65k` L): build `Runtime/proofs` `ArrEnv` + `Step`, roll out `Code`/`Flow`/`Native`/`Bk.Term` views across `Flat`/`Drive`/`Select`/`Runtime`, unblock `val_kit.bend:161` (`Name.is_eq`).
6. **`FRONT`** (`src/Compiler/{Naive,Code,Build,Facts,Recode,Prims}/**` + `Incremental/Engine/**` + `Session/Server/**`, `~85k` L -> target `-22k` to `-32k` L): roll out `view_term`/`Code`/`Flow`/`Native` views + `Shared/proofs/` combinators, fix `Prims`/`Facts`/`Recode` eagerness, unblock `Prims/proofs/kit.bend:161` (`Name.is_eq`).

### Immediate Post-3B Cleanup (Before Shared Pass 3 + Audit #3)
- Restore clean single-scrutinee `Shared/{tree,tree_nat,sort}.bend` (eliminating `733a889`'s `+1.28 MB` / `+5.09%` multi-scrutinee regression) + flip `Shared/shared.bend:Name.is_eq` once all 4 blockers are decoupled in 3B, then re-run deterministic `cntfront.ts` vs `main`!

### Final Batch (Whole-Repo Verification & Cleanup)
- Regenerate `src/Program/Generated/{Program,Need}.lean`, compile whole `src/main.bend`, run `bun src/Joining/generate.ts`, `lake build`, `scripts/Trusted.lean`, `bun run typecheck`.
- Idle-CPU runtime (`cntfront.ts`), comptime, and checktime (`cmpchk.sh`) benchmarks vs `main` (`44b0df73`).
- Update `frozen/` (`BendLaws.lean` with `WRITE=1`, `Statements.lean`), run `FRESH=1 bun tools/verdict.ts WORK`, `tools/selfhost.ts`, `tools/milestones.ts`, `cost.ts`, rebuild `bin/*.wasm` if needed.
- Update `README.md` / `AGENTS.md` only where inaccurate.
- **Dedicated final cleanup commit:** delete `tools/refactor/` and `HANDOFF2.md`, then report final size reduction (proven area vs runtime code) and complete spec/law diff table.

## 4. Environment & Traps
- Always prepend `PATH="$HOME/.local/bin:$PATH"` (`bun 1.5.0` for multi-memory WASM, `Lean 4.34.0`, `Lake 5.0.0`).
- Always check every changed file by its own name via `tools/bend-synth/chk.sh FILE [REGEX]` (never `chkdefs` directly; `chk.sh` trusts imports!).
- Never `git add -A` while subagents have unstaged edits — stage ONLY the verified files of the completed agent.
- Monitor `free -h` / `ps` if multiple `chk.sh` runs stall (an orphaned `chkdefs` once held 14 GB RAM).
- Bend2 traps: `type Foo<A: Data> is Data:` (no `~` on type params; `~` on `def` params); `Set` is reserved in `Base`; never `match` a pattern var after local `+x = ...`; left-to-right structural termination; `~` values must be closed; `Bool.pick`/`Bool.and`/`Bool.or`/`Maybe.default` are strict (use `match` / lazy combinators on non-trivial branches).
