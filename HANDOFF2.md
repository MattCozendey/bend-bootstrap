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

## 2. Current State (`feature/refactor-2` @ `81b2287`)

### Committed Size vs `main` (`44b0df73`)
- **All `src/**/*.bend`:** `829,100` -> `~742,971` (**`~-86,129` net L / `-10.39%` committed**; plus **`~-9.5k` net L** finishing in `LINK` -> **`~-11.5%` live**).
- **Broken proofs in committed `HEAD` (`81b2287`):** **NONE (`0` failures)** — every committed wave was verified `fail=0` file-by-file via `tools/bend-synth/chk.sh`.
- **Boundary leaks:** **0** non-`Shared` imports inside `src/Shared/`; **0** concrete-target (`Wasm`/`Spirv`) imports inside `src/Targets/shared/`.

### Verified Benchmarks vs `main` (`44b0df73`)
- **Runtime (`front.wasm` @ `375eace`, deterministic WASM instruction & word counts):**
  - **100% `SAME BYTES`** on all 4 inputs (`shared.bend`, `tree.bend`, `Short/impl.bend`, `front.bend`).
  - `U=src/front.bend`: **`-1.18%` WASM instructions** (`120.98B -> 119.56B`, **`-1.42B` instructions**) and **`-0.59%` allocated words** (`-7.25M` words).
  - *(Not yet re-benchmarked since `1f23a6e` `Solver/Core` `O(2^N)` `Choices.fresh` / `Whys.headed` / `Defs.is_open` fixes and `0f8a61d` `Wasm/Link` `O(n log n)` `Funcs.edit`!)*
- **Comptime (`src/front.bend`):** `52.8s -> 50.1s` (`-5.2%`), `front.wasm` size `+1.01%` (`25.67 MB -> 25.93 MB`, `valid=true` — watch `~` monomorphization bloat).
- **Checktime:** Equal or dramatically faster (`Spirv/Link/proofs/tests.bend` `18.2s -> 1.9s` = 9.5x faster; `Spirv/Machine/proofs/module.bend` `140s+ -> 66.6s` = >2x faster; `plain_frames.bend` `14.6s -> 9.2s`; `control.bend` `1.5s -> 0.6s`; `bits_kept.bend` `0.4s -> 0.2s`; `quans.bend` & `bytes.bend` `0.2s -> 0.1s`).

### Landed Milestones on `feature/refactor-2` (all `chk.sh` `fail=0`)
- **Shared containers & proof kits:** `Shared/{tree,tree_nat,set,sort,leaf,queue,wire,bittree,path,vec}`, `Shared/proofs/{tree,tree_nat,set,leaf,list,bools,lin,linear,u32_group,tree_all,bittree,view_pick}`.
- **Canonical IR view kits:** `Book/proofs/view_term.bend` (full 5-case child-shape & inductive kit; unified all 3 `Bk.Term` equalities, added `Sm.Def.same`, deleted `Prims/proofs/same.bend`, cut `Theory/proofs` by **`-13,253` net L** = `-34%` in `81b2287`!), `Compiler/Code/proofs/view.bend`, `Compiler/Flow/proofs/view.bend` (compressed 52 `Select`/`Drive` files by **`-11,421` net L** in `f67f5d1`), `Compiler/Prims/proofs/view_prim.bend`, `Targets/Wasm/shared/proofs/view_wasm.bend`, `Targets/Wasm/Link/proofs/op_put.bend`, `Solver/Core/proofs/{kind_view,term_refs}.bend`.
- **Shared target layer:** `Targets/shared/{walk,homes,place,label,build,word,backend}` + `Targets/shared/proofs/{walk_*,place_*,label_*,build,modules,counts}`.
- **Unified domains:** `Wasm/Build`, `Wasm/Link` (labels/places/op_put/`O(n log n)` `Funcs.edit`), `Wasm/Emit` -> `Targets/shared/word.bend`, `Spirv/Build`, `Spirv/Link` (labels/places/word), `Spirv/Machine/proofs/{module,tree}` (`-3,324` L), `Drive:Ix` -> `Shared/tree`, `Front/Term:Quan` -> `Book:Quan`, 3 leaf-trees -> `Shared/leaf` (78 files), `Solver/Program/reader` -> `Shared/bittree` (`table.bend` `383 -> 20` L), `Wasm/Model/simd:Lanes` -> `Shared/vec`, `Demand/impl` -> `Shared/wire`.
- **Incremental SPIR-V (`42c5e8f`):** Target-agnostic `~`-parameterized `Incremental/Engine/core.bend` & `Session/Server/core.bend` + `Targets/Spirv/Link/edit.bend` (`O(log N)` `Pl.Places` + `tree_nat` slot cache, ref-counted `Lb.Labels`, dirty-slot `F[slot]` patching) + thin `{Engine,Server}/spirv.bend`.
- **Runtime, big-O & forced-eagerness fixes:** `O(n log n)` merge sort replacing 6+ insertion sorts, `O(1)` deque in `Front/Emit`, `O(d log d)` `Lookers` in `Incremental/Engine`, `O(N+M)` `Solver/Program/reply`, `O(n log n)` `Wasm/Link:Funcs.edit`, `Bounds.wrap`/`Ker.move`/`Ker.lams`/`Slices`/`Item.loc.end`/`Memo.name_tab`, dropped duplicate `Got.ker` pass in `Front/Short/compact`, fixed `Bytes.num.go` / `Words.clean` / `Ran.all` / `Defs.is_open` / `O(2^N)` `Choices.fresh` / `Whys.headed` and 25+ eager `Bool.pick`/`Bool.or`/`Bool.and` traps.
- **Guardrails & deletions:** Created `.agents/skills/shared-first-domains/SKILL.md`, added to `AGENTS.md` rule `2.1.3.1`, deleted 19+ obsolete/dead domain files.

### Recorded `spec.bend` / Law Changes So Far (report all in final PR)
1. `src/Targets/Wasm/Link/proofs/num_puts.bend`: pre-existing `fun.fine` condition strengthened from `fits(32n, 1n+u)` to `fits(32n, u)`.
2. `src/Targets/Wasm/Build/spec.bend`: `Bui.Out.{log,obj}` -> `Wk.Out.{log,obj}` (module move only; identical meaning).
3. `src/Session/Server/spec.bend`: `Bui.Walk`/`Bui.Homes.has`/`Bui.Program.walk`/`Bui.Out.*` -> `Wk.*`, and `Cmd.*`/`Reply.*`/`Live`/`Do`/`End` -> `Sc.*` (`Session/Server/core.bend`; module move only, identical meaning; `Incremental/Engine/spec.bend` is 100% unchanged).
4. `src/Targets/Spirv/spec.bend` and `src/Targets/Spirv/Link/spec.bend`: 0 changes.

## 3. Active Batch 2 & Remaining Roadmap

### Batch 2 (1 of 6 engineers finishing right now; `WALK`, `FRONT`, `SHARED`, `DRIVE`, `PROOFS` committed)
1. **`LINK` (`plain_code` + `Wasm/Flat` + `Flat` + `word`, minutes away):** `~-9,500+` net L (`plain_code.bend` `20,049 -> 9,549` L, `-52%`; `weight_lam.bend` `2,079 -> ~475` L, `-77%`; new `Targets/shared/proofs/word.bend`, `Compiler/Flat/proofs/{bytes_walk,refs,select_refs}.bend`; `rt_labs` `2,000 -> 47` L) — finishing `refs.bend` cleanup + final `chk.sh` & `compile.ts` check.

### Immediately After Batch 2: Fresh Shared Pass 2 + Fresh Adversarial Second-Eyes Audit #2
- **DO NOT run Batch 3 from a stale pre-Batch-2 checklist!** Once `LINK` lands:
  1. Inspect `src/Shared/` and `src/Targets/shared/` **from scratch** and run **Shared Pass 2** on everything currently in them.
  2. Spawn a **fresh adversarial Second-Eyes Auditor** (zero prior context) + live structural/LGG/eagerness/benchmark scan on the *post-Batch-2* codebase, and derive **Batch 3 fresh** from those findings (preserving hard requirements: incremental SPIR-V proofs, per-lane SPIR-V stacks, and attacking the `-30%` to `-50%+` structural levers).

### Shared Pass 2 (IMMEDIATELY after Batch 2 commits)
- Unify `Shared/proofs/lin.bend` + `Shared/proofs/linear.bend` into ONE linear solver; delete `Compiler/Naive/proofs/lin.bend` (`598` L, 114 importers) and retire `Runtime/proofs/gc_lin.bend` adapter once `Select/proofs/` unlocks.
- Unify `Shared/proofs/tree.bend:Way` + `Shared/path.bend:Path`.
- Consolidate lazy short-circuit combinators (`Wi.If`, `Solver/Core/rest:{Or.then,And.then}`) into `src/Shared/` (e.g. `Shared/bool.bend`).
- Compress `Shared/proofs/bits.bend` (`2,951` L); audit/retire unused `Shared/proofs/{leaf,set}.bend`.

### Batch 3 (Remaining Domain-Plucking + Target Simulation + Per-Lane SPIR-V)
- Wire remaining `Shared/{bittree,path}` clones: delete `Targets/Spirv/Model/shared/shared/tree.bend` + proof; migrate `Targets/Wasm/Model/shared/shared/memory.bend:Wasm.Bytes` (+ 2 `Wasm/Link/proofs/{start,subset}.bend` callers); unify `Wasm/Object:Place` onto `Shared/path.bend`; check `Targets/shared/place:Sums` -> `MonTree`.
- Unify `Compiler/Levels` + `Drive/impl.bend:5338-5413` (`Env`/`Part`) -> `src/Shared/ralist.bend` and **delete `src/Compiler/Levels/`**.
- Pluck `Compiler/Names/impl.bend` (`Nm.Trie`) -> canonical parallel-mergeable `src/Shared/trie.bend` (must benchmark equal or faster on `cntfront.ts`).
- Unify `Bk.Def` equality (`Solver/Program/same.bend`, `Engine/proofs/same.bend`) -> `Book/Same/`; unify `Fl.Val` equality -> `Compiler/Flow/`; unify `Nt.Prim` equality -> `Compiler/Native/`; unify `U32` 4-byte LE codec -> `Shared/wire.bend`; wire `Demand` onto `Session/Server/core.bend`.
- **Target-abstract `Nt` machine simulation (`Targets/shared/proofs/sim.bend`)** + `Wasm/Emit` vs `Spirv/Code` `Nt` lowering unification + one shared `~Backend` linker.
- **Per-lane SPIR-V stacks** (design blueprint from `WALK` Wave 7: `LaneBase = Mul(Exp.lane{}, Stride)` = `0` for lane 0 so all single-lane proofs stay unchanged; `Frames.pages(lanes, n)`; `Head.put` workgroup size + active-lane gate; atomic/per-lane bump allocation) + prove incremental SPIR-V `Spirv/Link/edit.bend` equivalence.
- **Mass IR-view rollout** across the remaining `138k` `case` lines (`Solver/Core/proofs`, `Wasm/Link/proofs`, `Spirv/Link/proofs`, `Naive/proofs`, `Runtime/proofs`, `Flat/proofs`, `Engine/proofs`).

### Shared Pass 3 + Adversarial Fixpoint Loop (Audit #2, #3, ...)
- After EVERY batch: run a **within-`Shared` compression pass**, then spawn a **fresh adversarial Second-Eyes Auditor** + `fix.py`/`mods.py`/`schemes.py`/`bigo.py`/`lgg.py` + `thermo-nuclear`/`erasure`/`shared-first-domains`/`cyclomatic-complexity` sweeps until fixpoint (stop to ask user after sweep 3 per `AGENTS.md` 2.1.3).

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
