# HANDOFF 2: the compression refactor (branch `feature/refactor-2`, Draft PR #51)

You are continuing the compression & architecture refactor on branch `feature/refactor-2` (branched from `feature/refactor` `efff13d`, base `main` = `44b0df73`). Draft PR: https://github.com/MattCozendey/bend-bootstrap/pull/51. Read this file, then `AGENTS.md` (it reigns), then `README.md`.

## 0. Hard Rules & Standing Permissions

1. **Stay on `feature/refactor-2`. Never commit to `feature/refactor`.**
2. **Temporary files to delete before marking PR ready** (in their own commit): the entire `tools/refactor/` folder and this file `HANDOFF2.md`. Until then, **keep `HANDOFF2.md` up to date on every push** (user requested).
3. **Hard limits**:
   - `src/solver_contract` is **fully off-limits** (do not rename or modify).
   - The `bend/` submodule must **not** change (pinned at `6dda2093ab084e21529e1906b3d0e55b8b5ebe50`). Never link/junction `bend/` into git worktrees.
   - Do **not** weaken any law. Record every changed `spec.bend` / law statement explicitly for the final PR report.
4. **User-approved standing permissions on `feature/refactor-2`**:
   - **Review sweeps (Q1 = YES):** Aggressive sweeps until fixpoint (stopping after sweep 3 to check in per `AGENTS.md` 2.1.3), with a **fresh adversarial Second-Eyes Auditor** on every fixpoint pass.
   - **`AGENTS.md` / `README.md`:** Standing permission to update where needed on this branch (already added `shared-first-domains` to `AGENTS.md` rule `2.1.3.1` per Q2 = YES).
   - **`Model/` changes approved:** User explicitly approved unifying `Targets/*/Model/` general containers (`Lanes` -> `Shared/vec.bend`, `Tree`/`Wasm.Bytes` -> `Shared/bittree.bend`).
   - **Within-`Shared` compression after EVERY batch:** User requested compressing inside `src/Shared/` right after each batch lands so duplicate shared helpers never propagate.
   - **Draft PR #51:** User requested pushing checkpoints to Draft PR #51 so work is never lost.

## 1. Optimization Axes (all 7 required until fixpoint)

1. **One concept -> one representation:** Compress types, defs, laws, and proofs until fixpoint (second copy only if proven equal AND measured faster).
2. **Strict domain boundaries (`.agents/skills/shared-first-domains/SKILL.md`):** `src/Shared/` imports ONLY `Base` + `src/Shared/`; `src/Targets/shared/` never names concrete targets (`Wasm`, `Spirv`, `x86`, `PTX`); domain folders never hide general containers or generic proof combinators.
3. **Zero loss on runtime, compile time, and check time** (aim for speedups, bit-exact output where semantics don't change).
4. **Parallel-allowing structures:** Replace sequential `List` folds over associative ops and order-dependent structures (`Nm.Trie`, sequential `Labels`) with parallel-allowing ones (`Leaf`, `Tree`, `BitTree`, canonical Patricia `Trie`).
5. **No hidden `O(n^2)`+:** Eliminate quadratic loops, linear scans, and exponential double recursions across defs, laws, and proofs.
6. **No forced eagerness:** Eliminate forced evaluation of dead branches (`Bool.pick`, `Bool.and`/`Bool.or`, `Maybe.default` with non-trivial calls) and eager full-list materialization where a lazy/short-circuiting interface allows skipping work.
7. **Future scope preserved:** Multi-target (`WASM`, `SPIR-V`, future `x86`/`PTX`), incremental SPIR-V, multi-lane SPIR-V, nested languages.

## 2. Current State (`feature/refactor-2` @ `1f23a6e`)

### Committed Size vs `main` (`44b0df73`)
- **All `src/**/*.bend`:** `829,100` -> `~773,800` (**`~-55,300` net L / `-6.67%` committed**; plus **`~-20k+` net L** actively in flight across the 4 remaining Batch 2 engineers -> **`~-9%+` live**).
- **Boundary leaks:** **0** non-`Shared` imports inside `src/Shared/`; **0** concrete-target (`Wasm`/`Spirv`) imports inside `src/Targets/shared/`.

### Verified Benchmarks vs `main` (`44b0df73`)
- **Runtime (`front.wasm` @ `375eace`, deterministic WASM instruction & word counts):**
  - **100% `SAME BYTES`** on all 4 inputs (`shared.bend`, `tree.bend`, `Short/impl.bend`, `front.bend`).
  - `U=src/front.bend`: **`-1.18%` WASM instructions** (`120.98B -> 119.56B`, **`-1.42B` instructions**) and **`-0.59%` allocated words** (`-7.25M` words).
  - *(Note: `1f23a6e`'s `O(2^N)` `Choices.fresh`, `Whys.headed`, `Defs.is_open`, and `Solver/Core` forced-eagerness fixes are not yet in that benchmark.)*
- **Comptime (`src/front.bend`):** `52.8s -> 50.1s` (`-5.2%`), `front.wasm` size `+1.01%` (`25.67 MB -> 25.93 MB`, `valid=true` — watch `~` monomorphization bloat).
- **Checktime:** Equal or dramatically faster (`Spirv/Link/proofs/tests.bend` `18.2s -> 1.9s` = 9.5x faster; `plain_frames.bend` `14.6s -> 9.2s`; `control.bend` `1.5s -> 0.6s`; `bits_kept.bend` `0.4s -> 0.2s`; `quans.bend` & `bytes.bend` `0.2s -> 0.1s`).

### Landed Milestones on `feature/refactor-2` (all `chk.sh` `fail=0`)
- **Shared containers & proof kits:** `Shared/{tree,tree_nat,set,sort,leaf,queue,wire,bittree,path,vec}`, `Shared/proofs/{tree,tree_nat,set,leaf,list,bools,lin,linear,u32_group,tree_all,bittree,view_pick}`.
- **Canonical IR view kits:** `Book/proofs/view_term.bend`, `Compiler/Code/proofs/view.bend`, `Compiler/Flow/proofs/view.bend`, `Compiler/Prims/proofs/view_prim.bend`, `Targets/Wasm/shared/proofs/view_wasm.bend`, `Solver/Core/proofs/{kind_view,term_refs}.bend`.
- **Shared target layer:** `Targets/shared/{walk,homes,place,label,build,word,backend}` + `Targets/shared/proofs/{walk_*,place_*,label_*,build,modules,counts}`.
- **Unified domains:** `Wasm/Build`, `Wasm/Link` (labels/places), `Spirv/Build`, `Spirv/Link` (labels/places/word), `Drive:Ix` -> `Shared/tree`, `Front/Term:Quan` -> `Book:Quan`, 3 leaf-trees -> `Shared/leaf` (78 files), `Solver/Program/reader` -> `Shared/bittree` (`table.bend` `383 -> 20` L), `Wasm/Model/simd:Lanes` -> `Shared/vec`, `Demand/impl` -> `Shared/wire`.
- **Incremental SPIR-V (`42c5e8f`):** Target-agnostic `~`-parameterized `Incremental/Engine/core.bend` & `Session/Server/core.bend` + `Targets/Spirv/Link/edit.bend` (`O(log N)` `Pl.Places` + `tree_nat` slot cache, ref-counted `Lb.Labels`, dirty-slot `F[slot]` patching) + thin `{Engine,Server}/spirv.bend`.
- **Runtime & big-O / forced-eagerness fixes:** `O(n log n)` merge sort replacing 6+ insertion sorts, `O(1)` deque in `Front/Emit`, `O(d log d)` `Lookers` in `Incremental/Engine`, `O(N+M)` `Solver/Program/reply`, `Bounds.wrap`/`Ker.move`/`Ker.lams`/`Slices`/`Item.loc.end`/`Memo.name_tab`, dropped duplicate `Got.ker` pass in `Front/Short/compact`, fixed `Bytes.num.go` / `Words.clean` / `Ran.all` / `Defs.is_open` / `O(2^N)` `Choices.fresh` / `Whys.headed` and 25+ eager `Bool.pick`/`Bool.or`/`Bool.and` traps.
- **Guardrails & deletions:** Created `.agents/skills/shared-first-domains/SKILL.md`, added to `AGENTS.md` rule `2.1.3.1`, deleted 18+ obsolete/dead domain files (`walk_*`, `lab_nums`, `num_labels`, `num_sorted`, `places`, `Spirv/shared/word`, `tab_ix`, `lin_nat`, `divide_nat`, `join`, `fv`, `fv_bits`, `bad_within`, `host/fits`, etc.).

### Recorded `spec.bend` / Law Changes So Far (report all in final PR)
1. `src/Targets/Wasm/Link/proofs/num_puts.bend`: pre-existing `fun.fine` condition strengthened from `fits(32n, 1n+u)` to `fits(32n, u)`.
2. `src/Targets/Wasm/Build/spec.bend`: `Bui.Out.{log,obj}` -> `Wk.Out.{log,obj}` (module move only; identical meaning).
3. `src/Session/Server/spec.bend`: `Bui.Walk`/`Bui.Homes.has`/`Bui.Program.walk`/`Bui.Out.*` -> `Wk.*`, and `Cmd.*`/`Reply.*`/`Live`/`Do`/`End` -> `Sc.*` (`Session/Server/core.bend`; module move only, identical meaning; `Incremental/Engine/spec.bend` is 100% unchanged).
4. `src/Targets/Spirv/spec.bend` and `src/Targets/Spirv/Link/spec.bend`: 0 changes.

## 3. Active Batch 2 & Remaining Roadmap

### Batch 2 (4 of 6 engineers finishing right now; `WALK` & `FRONT` committed)
1. **`LINK` (`plain_code` + `Wasm/Flat` + `word`):** Creating `Targets/shared/proofs/word.bend`, lifting `plain_code`'s `~13.7k` L target-agnostic `Naive->Flat->Select` closedness (`Compiler/Flat/proofs/{refs,select_refs}.bend`) & `By.Code.cost` traversal shared with `Wasm/Flat/proofs/`, unifying `rt_len`+`rt_labs`, shrinking `Spirv/Link/proofs/{tests,ins_step}.bend`.
2. **`DRIVE` (`Flow`/`Select`/`Drive`):** Killing `Fl.Val` 11-arm `K.ff` explosions in `Compiler/Select/proofs/` (`59k` L) via `Flow/proofs/view.bend` + `Compiler/Drive/proofs/` Wave 2.
3. **`PROOFS` (`Book`/`Theory`/`Prims`):** 5-case `Bk.Term` view in `Book/proofs/view_term.bend`, unifying all 3 `Bk.Term` equalities (deleting `Prims/proofs/same.bend` & `swap_test:term.eq`), compressing `Theory/proofs/` (`35k` L).
4. **`SHARED` (`Runtime`/`Spirv/Machine`/`Wasm/Emit`/`Wasm/Link`):** `Wasm/Emit` -> `Targets/shared/word.bend`, compressing `Runtime/proofs/{gc_lin,arr_hold,arr_set}` and `Spirv/Machine/proofs/{tree,module}` (`9.3k` L), fixing `Wasm/Link/impl.bend` `O(n^2)` `Funcs.edit`.

### Shared Pass 2 (IMMEDIATELY after Batch 2 commits)
- Unify `Shared/proofs/lin.bend` + `Shared/proofs/linear.bend` into ONE linear solver; delete `Compiler/Naive/proofs/lin.bend` (`598` L, 114 importers).
- Unify `Shared/proofs/tree.bend:Way` + `Shared/path.bend:Path`.
- Consolidate lazy short-circuit combinators (`Wi.If`, `Solver/Core/rest:{Or.then,And.then}`) into `src/Shared/` (e.g. `Shared/shared.bend` or `Shared/bool.bend`).
- Compress `Shared/proofs/bits.bend` (`2,951` L) and retire unused `Shared/proofs/{leaf,set}.bend` or wire them cleanly.

### Batch 3 (Remaining Domain-Plucking + Per-Lane SPIR-V)
- Wire remaining `Shared/{bittree,path}` clones: delete `Targets/Spirv/Model/shared/shared/tree.bend` + proof; migrate `Targets/Wasm/Model/shared/shared/memory.bend:Wasm.Bytes` (+ `Wasm/Link/proofs/{start,subset}.bend`); migrate `Wasm/Link:{Changes,Cells,Pages}` and `Targets/shared/place:Sums`; unify `Wasm/Object:Place` onto `Shared/path.bend`.
- Unify `Compiler/Levels` + `Drive/impl.bend:5338-5413` (`Env`/`Part`) -> `src/Shared/ralist.bend` and **delete `src/Compiler/Levels/`**.
- Pluck `Compiler/Names/impl.bend` (`Nm.Trie`) -> canonical parallel-mergeable `src/Shared/trie.bend` (must benchmark equal or faster on `cntfront.ts`).
- Unify `Bk.Def` equality (`Solver/Program/same.bend`, `Engine/proofs/same.bend`) -> `Book/Same/`; unify `Fl.Val` equality -> `Compiler/Flow/`; unify `Nt.Prim` equality -> `Compiler/Native/`; unify `U32` 4-byte LE codec -> `Shared/wire.bend`; wire `Demand` onto `Session/Server/core.bend`.
- Implement & prove **per-lane SPIR-V stacks** (design blueprint from `WALK` Wave 7: `LaneBase = Mul(Exp.lane{}, Stride)` = `0` for lane 0 so all single-lane proofs remain unchanged; `Frames.pages(lanes, n)`; `Head.put` workgroup size + active-lane gate; atomic/per-lane bump allocation) + prove incremental SPIR-V `Spirv/Link/edit.bend` equivalence.

### Shared Pass 3 + Audit #2 (Fixpoint Loop)
- Compress newly fed `src/Shared/` & `src/Targets/shared/`.
- Run **fresh adversarial Second-Eyes Auditor** + `fix.py`/`mods.py`/`schemes.py`/`bigo.py`/`lgg.py` + `thermo-nuclear`/`erasure`/`shared-first-domains`/`cyclomatic-complexity` sweeps until fixpoint (stop to ask user after sweep 3 per `AGENTS.md` 2.1.3).

### Batch 4 (Final Whole-Repo Verification & Cleanup)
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
