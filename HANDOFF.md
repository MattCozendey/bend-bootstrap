# HANDOFF: the SPIR-V target

Branch `feature/spir-v`. Updated 2026-12-29 (Step 3 complete). Read this, then README 3.2, then `src/Targets/Spirv/Model/impl.bend` (its comment is the contract with the host).

## 1. The goal

Less coupling to WASM, by a second target that is as different as possible: SPIR-V, "as if done from the start".

- SPIR-V is a whole-program target. WASM and SPIR-V are orthogonal: neither imports the other. WASM must not regress (`bun src/Compiler/bench/cost.ts WORK main` passes with 0 regression).
- A program runs in parallel by default. `foo!()` is only a preference: parallel, or else sequential.
- Floats give the same bits as `src/Shared/f32.bend` by default. `*_fast` comes later, with one defined answer. There is no `*_unsafe`.
- The host works on Windows and on Linux, with the same program.
- Independent data (Khronos' tests, real drivers) is worth more than tests that we write.

## 2. Where the seams are

```
Book -> Code -> Flow -> Native -+-> src/Targets/Wasm/    model: src/Targets/Wasm/Model/
                                +-> src/Targets/Spirv/   model: src/Targets/Spirv/Model/
```

Everything above `Native` is shared. Neither target imports anything from the other.

| What | Where |
|---|---|
| Model of SPIR-V 1.6, validator, contract with the host | `src/Targets/Spirv/Model/` (`impl.bend` is the contract) |
| Small language in which our one shader is written | `src/Targets/Spirv/Shader/` |
| **The machine**: the one fixed shader. It runs the program's code as data | `src/Targets/Spirv/Machine/impl.bend` |
| Native function -> instructions of the machine | `src/Targets/Spirv/Code/impl.bend` |
| Places, numbers of names, start code, turn code | `src/Targets/Spirv/Link/impl.bend` |
| Book -> bytes of the program | `src/Targets/Spirv/Build/impl.bend` |
| **The law of the target** (`right`; src/Targets/shared/target.bend says what it asks) | `src/Targets/Spirv/spec.bend`, `src/Targets/Spirv/proof.bend` |
| Tests against Khronos | `src/Targets/Spirv/Model/tests/` |
| Host: runs a program on a Vulkan driver, on Windows and Linux | `src/Targets/Spirv/Model/host/` |

## 3. State

| Step | State |
|---|---|
| 1. Tests of the model | done |
| 2. Interface below `Native` | done, merged (PR #45) |
| 3. SPIR-V: model, contract, machine, code, link, build, floats, laws | **done** |
| 3. SPIR-V: proofs (L1–L9 + 4 top-level laws + `S`-command twin law) | **done**, verified fresh in Lean kernel (`VERDICT: ALL PROOFS CHECK`, 76,530/76,530 defs, 0 failed) |
| 3. SPIR-V: host (`src/Targets/Spirv/Model/host`) | **done**, safe mode only, wired into `tools/run.ts` |
| 3. SPIR-V: command `S` in front end + `bin/front.wasm` | **done**, verified byte-identical (`tools/frontSelfhost.ts` + `BEND=1`, `2,011 files, 0 different` in `src/Front/tests/run.ts`) |
| 3. SPIR-V: `bin/seed.spirv` (~26 MB) | **open (owner decision)** — not committed per handoff instructions |
| 4. Speed (`feature/spir-v-speed`) | **open**, waiting for Step 3 PR #48 |
| 5. WASM or x86 that uses SPIR-V for `foo!()`; then x86 | open |

## 4. Proofs & Verification Summary (Step 3)

All 15/15 SPIR-V laws + the front-end `S`-command twin law are proven with zero `sorry`, zero holes, and zero imports from `Targets/Wasm/Model/`.

| | What | State |
|---|---|---|
| L1–L4 | Lone lane matches shader meaning (`Machine/proofs/turn.bend`, `lone`) | **proven** |
| L5 | Other lanes change nothing, any number, any order (`Machine/proofs/dispatch.bend`, `Targets/Spirv/Model/shared/proofs/order.bend`) | **proven** |
| L6 | Machine operations (`Machine/proofs/{does,results,changes,tests}.bend`) | **proven** |
| L6 floats | All 9 float ops (`Machine/proofs/floats/proof.bend`: `add`, `sub`, `mul`, `div`, `sqrt`, `floor`, `ceil`, `trunc`, `convert`) | **proven (9/9)** |
| L7 lower | Real host matches small model (`Machine/proofs/host/proof.bend`: `ends`, `early`, `goes_on`) | **proven** |
| L7 upper | Dispatch boundaries invisible (`Machine/proofs/host/awake.bend`: `wake`, `going`, `ending`) | **proven** |
| L8 | Native's run is the machine's run (`Link/proofs/laws.bend`: `sound`, `complete`, `enough`) | **proven** |
| L9 | Start/turn/plain/build => the law (`Build/proofs/{status,plain_labs,plain_code,plain_frames,rt_labs,rt_len,rt_top_ok}.bend`, `proofs/{modules,build,laws}.bend`) | **proven** |
| Top-level | `right` (`src/Targets/Spirv/spec.bend`; src/Targets/shared/target.bend says what it asks) | **proven & frozen** |
| Front Gate | `a_spirv_comes_from_a_good_part` (`src/Front/Gate/spec.bend`, twin of `M` law for command `S`) | **proven & frozen** |

### Verified checks (all run after final code edits)
- **Official fresh kernel verdict (`FRESH=1 THREADS=5 bun tools/selfhost.ts`):** `VERDICT: ALL PROOFS CHECK` (`76,530/76,530` defs, `0 failed`, `5m40s`, peak Lean RAM `6.91 GB`). `Trusted.lean`: `missing or different: []` across main (`524` defs, `21` laws), server (`4,512` defs), and front end (`6,470` defs). `bin/seed.wasm`: `15,998,228` bytes, unchanged (`as before`) across Bun and Node.
- **Frozen laws & statements:** `BendLaws.lean` (all 12 laws match; only the 5 new lines appended to `frozen/laws.txt`, 0 existing lines changed) and `Statements.lean` both pass.
- **Front compiler (`bin/front.wasm`):** `tools/frontSelfhost.ts` and `BEND=1 bun tools/frontSelfhost.ts` produce byte-identical `bin/front.wasm` (`25,667,089` bytes, SHA-256 `5937305511f66cd4ee7ce4a189ba59c8387427e362e5eb55e1e394a2810ddbb0`) across Bun and Node.
- **Front parser differential test (`THREADS=2 bun src/Front/tests/run.ts` in WSL):** `2011 files, 0 different, 595 refused by both, 541 s`.
- **Deep-match check (`src/Front/tests/deep.ts` on final `main.front.bendtt`):** `0 defs with a match deeper than Succ.deep`.
- **TypeScript (`bun run typecheck`):** `0` errors across `69` files.
- **IO & GPU safe-mode check:** `src/Front/tests/io.ts` passes `5/5` (`exit`, `die`, `print`, `atomic`, `floats`); `tools/compile.ts` + `tools/run.ts` compiled and ran `print.bend` and `floats.bend` as `.spirv` on Windows GPU (safe mode) with matching output (`olá, λ → 世界 🌍`, `1050253722`, `12`, `True`).
- **WASM cost regression (`bun src/Compiler/bench/cost.ts WORK main`):** passes with `0` regressions across all 19 benchmarks.

### Decisions & Counterexamples Recorded
1. **`enough_memory` restated with `Spirv.need` (`src/Targets/Spirv/spec.bend` & `README.md` §3.2):**
   - Refuted with two reproducible counterexamples against `Session.need`:
     - **Buffer 3 (code limit):** nested `Lam{Q2}` with all 3 sides reachable emits `4,239` U32 words per `80` Book nodes (`52.99` U32 words/node = `211.95` bytes/node). At `40,000,000` nodes, `Session.need <= 2.58 GB <= 4.29 GB = Spirv.memory(65535)`, yet `Bodies.len = 2.12B` U32 words (`8.48 GB`) > `Code.limit() = 1,073,725,440` U32 words, returning `Outcome.out_of_memory{}`.
     - **Buffer 0 (frames limit):** each local slot uses `16` depths × `2` banks × `8` bytes = `256` bytes. `ds_lam` uses `0.5` locals/node (`128` bytes/node) and bare `Prj` uses `1.0` local/node (`256` bytes/node), exceeding `Session.need`'s `64` bytes/node.
   - Decision: keep heap memory (`64 * Session.largest + 16 MiB`) identical to `Session.need` and add `960 * Pg.Program.size(p)` in `Spirv.need` (`1024` bytes/node total for fixed-width shader bytecode and frame buffers).
2. **Front-end SPIR-V command (`S`):** chose ASCII `83` (`'S'`) in `src/Front/Gate/` (`Command.spirv`), auto-selected by `tools/compile.ts` when `OUT` ends in `.spirv`, and executed via `src/Targets/Spirv/Model/host` from `tools/run.ts`. Added twin law `a_spirv_comes_from_a_good_part` without modifying `a_module_comes_from_a_good_part`.
3. **4 GB emit memory fit (`src/Front/Emit/` & `src/Front/Short/ids.bend`):** importing `Targets/Spirv/proof.bend` pushed `src/main.bend` past `bin/front.wasm`'s 4 GiB WASM memory ceiling during emit; fixed by packing emit state and compacting short IDs (verified by `2,011 files, 0 different` and `Trusted.lean: []`).
4. **VK-GL-CTS `1.4.8` release tag:** checked `https://github.com/KhronosGroup/VK-GL-CTS.git` on 2026-12-29 — no `1.4.8` tag exists yet; kept the pinned commit `32f64956879de6a683f75805f578c10a44455839` in `src/Targets/Spirv/Model/tests/spec.ts`.

### Proven code touched (for owner review sweep — `AGENTS.md` §3)
Because no human was available during autonomous execution to approve review sweeps before touching previously proven code, every touched proven file (relative to `origin/main`) is listed here for review:
- **Front Gate (new `S` command + twin law; existing `M` law untouched):** `src/Front/Gate/impl.bend`, `src/Front/Gate/spec.bend`, `src/Front/Gate/proof.bend`, `src/Front/Gate/proofs/fast.bend`.
- **Front Emit / Short (4 GB memory fit for `main.bend`):** `src/Front/Emit/impl.bend`, `src/Front/Emit/items.bend`, `src/Front/Emit/pack.bend`, `src/Front/Emit/solve.bend`, `src/Front/Emit/state.bend`, `src/Front/Short/ids.bend`, `src/front.bend`, `bin/front.wasm`.
- **SPIR-V proofs (Lean `bendtt.lean` call-by-name RAM/fuel refactors; all public signatures & statements preserved):**
  - `src/Targets/Spirv/Machine/proofs/{checks,tree,module,start,turn,asks,dispatch,others}.bend`
  - `src/Targets/Spirv/Machine/proofs/host/{one,proof}.bend`
  - `src/Targets/Spirv/Machine/proofs/floats/{floats,rounded,add,mul,div,root}.bend`
  - `src/Targets/Spirv/Link/proofs/{boot,decode_prog,grow,ins_step,session,turn}.bend`
  - `src/Targets/Spirv/Build/proofs/{status,plain_labs,plain_code,plain_frames,rt_labs,rt_len,rt_top_ok}.bend`
- **Root & frozen laws:** `src/main.bend` (+1 import `Targets/Spirv/proof.bend`), `frozen/laws.txt` (+5 appended lines only).

## 5. Open items (owner decision / follow-up)

1. **`bin/seed.spirv` (~26 MB):** Not committed on `feature/spir-v` per handoff instructions; owner decides whether to check it in.
2. **VK-GL-CTS `1.4.8` release tag:** Switch commit pin `32f64956879de6a683f75805f578c10a44455839` in `src/Targets/Spirv/Model/tests/spec.ts` once Khronos tags `1.4.8`.
3. **Owner review sweep** of the touched proven files listed above and of the 5 new frozen law statements in PR #48.
4. **Host fast mode on Linux** (memory reserved at start, no copies) — still safe mode only on both Windows and Linux. Do not use fast mode on Windows.

## 6. Speed (Step 4 — next branch `feature/spir-v-speed`)

Start from `feature/spir-v` (same submodule pin `6dda2093`) after PR #48 is reviewed/stable, without regressing WASM (`src/Compiler/bench/cost.ts`):

1. **Many lanes.** Parallel by default; `foo!()` as a preference (parser already reads `foo!(` in `src/Front/Parse/{tokens,grammar}.bend`; thread it neutrally through `Book`/`Front/Term`/`Flow`/`Native` so WASM stays sequential with 0 regression). The contract and L5 already hold for any number of lanes.
2. **Hot functions as modules of their own**, compiled from Native to the shader language (up to 3x in early measurement).
3. **Fewer turns:** fused instructions for frequent pairs, results straight into the next frame (each new op needs one L6 lemma).
4. **Pipeline cache & Linux fast mode** in `src/Targets/Spirv/Model/host`.
5. **Per-target optimizer tuning record** in the shared layer (keeping WASM defaults unchanged).
6. **GPU solver search:** wide batches of independent candidates (one lane each, fixed memory); small inputs stay on CPU.

## 7. Limits that hold

- `AGENTS.md`: never changed by agents (commit `b540b63e` is the owner's own human-authored edit).
- `README.md`: only §3.2 (`Spirv.need`) updated.
- `bend` submodule: pinned at `6dda2093ab084e21529e1906b3d0e55b8b5ebe50` (untouched).
