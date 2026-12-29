# HANDOFF: the SPIR-V target

Branch `feature/spir-v`. Written 2026-12-28. Read this, then README 3.2, then `src/Spirv/impl.bend` (its comment is the contract with the host).

## 1. The goal

Less coupling to WASM, by a second target that is as different as possible: SPIR-V, "as if done from the start".

- SPIR-V is a whole-program target. WASM and SPIR-V are orthogonal: neither imports the other. WASM must not regress.
- A program runs in parallel by default. `foo!()` is only a preference: parallel, or else sequential.
- Floats give the same bits as `src/Shared/f32.bend` by default. `*_fast` comes later, with one defined answer. There is no `*_unsafe`.
- The host works on Windows and on Linux, with the same program.
- Independent data (Khronos' tests, real drivers) is worth more than tests that we write.

## 2. Where the seams are

```
Book -> Code -> Flow -> Native -+-> src/Compiler/Wasm/    model: src/Wasm/
                                +-> src/Compiler/Spirv/   model: src/Spirv/
```

Everything above `Native` is shared. The rule for it (from the owner; use common sense):
- **Allowed:** a change that makes the shared part easier to extend with targets, such as a record of tuning for each target.
- **Off limits:** a change that makes the shared part specific to SPIR-V, or that makes WASM slower.

The proofs that are left need no change of a shared statement, as far as is known.

| What | Where |
|---|---|
| Model of SPIR-V 1.6, validator, contract with the host | `src/Spirv/` (`impl.bend` is the contract) |
| Small language in which our one shader is written | `src/Compiler/Spirv/Shader/` |
| **The machine**: the one fixed shader. It runs the program's code as data | `src/Compiler/Spirv/Machine/impl.bend` |
| Native function -> instructions of the machine | `src/Compiler/Spirv/Code/impl.bend` |
| Places, numbers of names, start code, turn code | `src/Compiler/Spirv/Link/impl.bend` |
| Book -> bytes of the program | `src/Compiler/Spirv/Build/impl.bend` |
| **The four laws of the target** (stated, NOT proven) | `src/Compiler/Spirv/spec.bend` |
| Tests against Khronos | `src/Spirv/tests/` |
| Host: runs a program on a Vulkan driver, on Windows and Linux | `src/Spirv/host/` |

## 3. State

| Step | State |
|---|---|
| 1. Tests of the model | done |
| 2. Interface below `Native` | done, merged (PR #45) |
| 3. SPIR-V: model, contract, machine, code, link, build, floats, laws | done |
| 3. SPIR-V: proofs | **in progress**, see 4 |
| 3. SPIR-V: host | done, safe mode only |
| 3. SPIR-V: command in the front end | **open**, see 5 |
| 4. Speed | open, see 6 |
| 5. WASM or x86 that uses SPIR-V for `foo!()`; then x86 | open |

Measured: 22 programs x 4 inputs give the bytes of WASM on NVIDIA, Intel and lavapipe (264 results). Our compiler, compiled to SPIR-V, compiled `echo` on the NVIDIA GPU with the same bytes. Floats: 180,900 results on GPUs, 0 wrong. The proofs below do not yet reach the four laws, so today this is evidence and not a proof.

## 4. The proofs

All in `src/Compiler/Spirv/**/proofs` and `src/Spirv/shared/proofs`.

| | What | State |
|---|---|---|
| L1-L4 | A lone lane does what the shader's meaning says (`Machine/proofs/turn.bend`, `lone`) | proven |
| L5 | Other lanes change nothing, any number, any order (`Machine/proofs/dispatch.bend`, `dispatch`; `Spirv/shared/proofs/order.bend`) | proven |
| L6 | What each operation of the machine does (`Machine/proofs/{does,results,changes,tests}.bend`) | proven |
| L6 floats | The 9 operations on floats (`Machine/proofs/floats/proof.bend`: `flo`) | **proven (9/9)** (`add`, `sub`, `mul`, `div`, `sqrt`, `floor`, `ceil`, `trunc`, `convert`) |
| L7 lower | The host's run is that of a small model (`Machine/proofs/host/law.bend`: `ends`, `early`, `goes_on`) | proven (`Machine/proofs/host/proof.bend`, 39 defs ok, 1.5 s) |
| L7 upper | A program does not see where a dispatch ends (`Machine/proofs/host/awake.bend`: `wake`, `going`, `ending`) | proven |
| L8 | Native's run is the machine's run | in progress (`Link/proofs/{rel,decode,state,frames,block,step,places,refs,writes,nums,layout,host_step,ops_*,tests,control,boot,exp}.bend` proven) |
| L9 | Start code, turn code, the host's answers => the four laws | in progress (`Build/proofs/{code_names,walk_ends,walk_prog,status}.bend` + `proofs/build.bend` proven; `program.prog` & `program.status` filled) |

**The meeting point** is `Machine/proofs/host/model.bend`: one step is one turn of the machine, or what the host does between two dispatches. L7 lower goes from the real host to it. L8 and L9 go from Native to it.

**How L8 uses the engine.** From a state `At` between two turns, `wake` gives at most one step to `Up`, with a memory `m2` that differs only in the words 0 to 11 of control (`Lows`). Then the lemma of the operation gives `S.Turns`, and `going` makes it one step to the next `At`. `ending` is for an operation that asks the host.

**L7 lower: DONE.** `Machine/proofs/host/proof.bend` fills `Lw.ends`, `Lw.early`, and `Lw.goes_on` (39 defs, `ok=39 fail=0` in 1.5 s via `chk.sh`). Abstracting `Lw.Host(...)` in `run.is` and `early.run` avoided expanding the fixed shader tree during conversion checks.

**L6 floats: DONE (9/9).** All 9 operations match `src/Shared/f32.bend`, dispatched via `Machine/proofs/floats/proof.bend: flo`: `convert` (`ok=12`, 1.5 s), `whole` (`floor`, `ceil`, `trunc`, `ok=100`, 1.7 s), `mul` (`ok=103`, 11.5 s), `root` (`sqrt`, `ok=127`, 12.6 s), `div` (`ok=138`, 18.0 s), `add` (`add` and `sub`, `ok=167`, 15.7 s). No counterexample is known.
- `half.bend` and `rround.bend` are generated text. Helper scripts (`mac.py`, `runlib.py`, etc.) were copied to the conversation scratch folder.

**Lean kernel fuel fix: DONE (4/4).** All 4 previously fuel-failing `{==}` proofs over `Machine.shader()` (`checks.bend: ok/fresh`, `tree.bend: tree`, `module.bend: valid`) have been replaced with structural proofs and verified in `preflight.ts`, `chk.sh`, and `Verdict.lean`:
- `Machine/proofs/ks.bend` (`ok=60 fail=0`; `Verdict.lean` PASS)
- `Machine/proofs/checks.bend` (`ok=83 fail=0`; `Verdict.lean` 2,595/2,595 PASS)
- `Machine/proofs/raws.bend` (`ok=108 fail=0`; `Verdict.lean` 2,009/2,009 PASS)
- `Machine/proofs/tree.bend` (`ok=95 fail=0`; `Verdict.lean` 2,106/2,106 in 34.2 s)
- `Machine/proofs/module.bend` (`ok=325 fail=0`; `Verdict.lean` 2,822/2,822 in 2m09s)
- `Machine/proofs/host/proof.bend` (`ok=39 fail=0`)

**Proven code touched (for owner review sweep):**
- `src/Compiler/Prims/impl.bend` (float fix)
- `src/Compiler/Spirv/Machine/proofs/checks.bend` (replaced `{==}` fuel proofs `ok` and `fresh` with structural proofs)
- `src/Compiler/Spirv/Machine/proofs/tree.bend` (replaced `{==}` fuel proof `tree` with structural proof)
- `src/Compiler/Spirv/Machine/proofs/module.bend` (replaced `{==}` fuel proof `valid` with structural proof)

**`enough_memory` refuted by two reproducible counterexamples (to restate honestly with `Spirv.need` in `src/Compiler/Spirv/spec.bend`):**
- Counterexample 1 (Buffer 3 code limit): nested `Lam{Q2}` with all 3 sides (`call`, `value`, `tree`) reachable emits `4,239` U32 words per `80` Book nodes = **52.99 U32 words/node = 211.95 bytes/node** (measured directly on `Sb.Book.bodies.of`: `ds_lam(10)` -> `size=1091, words=2885, top=44`; `ds_lam(20)` -> `size=1171, words=7124, top=84`). At `40,000,000` nodes, `Session.need <= 2.58 GB <= 4.29 GB = Spirv.memory(65535)`, yet `Bodies.len = 2.12B` U32 words (`8.48 GB`) > `Code.limit() = 1,073,725,440` U32 words (`4.29 GB`), so `Bytes.build` returns `Status.bytes(memory)` -> `Outcome.out_of_memory{}`.
- Counterexample 2 (Buffer 0 frames limit): each local slot uses 16 depths x 2 banks x 8 bytes = 256 bytes in Buffer 0. `ds_lam` uses `0.5` locals/node (`128 bytes/node`) and bare `Prj` uses `1.0` local/node (`256 bytes/node`), exceeding `Session.need`'s `64 bytes/node` (WASM uses 1-byte opcodes at <= 55 bytes/node, whereas SPIR-V's fixed-width VM uses 16-byte instructions + 256-byte frame slots).
- Design decision: keep heap memory (`64 * Session.largest + 16 MiB`) identical to `Session.need` and adjust only the per-Book-node code/frames constant in `Spirv.need` (`src/Compiler/Spirv/spec.bend`) to the tight provable bound matching `Code/impl.bend` + `Flat/proofs/whole_plain.bend`.

**L8, what to write, in this order**
1. DONE, `Link/proofs/rel.bend`. Relation of words `Is(n, w, lo, hi)`: the two halves are the numbers that `Code.Wd.ref` with `Link.Word32.number` gives for `w`. Of `raw` bytes only the first ones are known. The WASM twin to read, not to import: `src/Compiler/Wasm/Link/proofs/rel.bend`.
2. DONE, `Link/proofs/state.bend` (`ok=47 fail=0` in 0.1 s), `Link/proofs/frames.bend` (`ok=31 fail=0` in 0.2 s), `Link/proofs/block.bend` (`ok=30 fail=0` in 0.1 s). Full state relation (`Is`, `Words`, `Counts`, `Room`, `Calls`, `Block`, `Same3`) + `Lows` and `T.Puts` preservation + operand decoding (`local.arg`, `reg.arg`, `const.arg`, `whole.const`, `any.arg`).
3. DONE, `Link/proofs/decode.bend` (`ok=40 fail=0` in 0.1 s). `instr` proves that the four words of `Code.Modes.instr` decode to `Step.Ins`.
4. DONE, `Link/proofs/step.bend` (`ok=20 fail=0` in 0.5 s). Proves `wake.calm`, `Inv`, `inv.low`, `inv.put.snoc`, `snoc.woke`, and end-to-end `move.local` (`Aw.At` -> `Aw.At` in `<= 2` model steps). Now splitting the rest: `nums`/`layout`, `ops`, `tests`, `exp`/`cells`/`grow`/`control`/`start`.
- Shape of the theorem: when `Ins.run(n, ...)` gives r, there are at most bound(n) steps of the model that lead to the state of r (`ret`), to the status 6 (`trap`), or that still go on (`more`). Nothing for `wrong`.
- Shared theorems that rule out `wrong` and invalid programs: `src/Compiler/Select/proofs/spec.bend` (`a_run_is_never_wrong`, `a_program_is_valid`, `a_run_has_enough_memory`), `src/Compiler/proofs/core.bend` (`sound`, `complete`), `src/Compiler/proofs/memory.bend` (`enough`).
- L9 templates: `src/Compiler/Wasm/proofs/{laws,modules,build}.bend`.

**Rules that save time**
- Check a file with `tools/bend-synth/chk.sh FILE` (in WSL).
- A match must be on a parameter, before any `let`. A computed pair needs its own def.
- `is` is a keyword. A list or a record in a `+x = ...` needs a def that gives its type.
- The 28 variables of the machine are written out in each lemma. Generate such text with a script.

## 5. Open for step 3, besides the proofs

1. **Command in the front end** that writes a SPIR-V program. It must do what the command `M` of `src/front.bend` does: put in the real definitions of floats (`src/Front/Host/float.bend`) and the IO sessions. A `.book` has only stand-ins for floats that give 0.
2. **The host is `src/Spirv/host`** (Rust, pinned; `cargo build --release --locked` there). It gives the bytes of WASM for 22 programs x 4 inputs on NVIDIA and on Intel (Windows). No command of the repository starts it yet, and CI does not build it. The owner agreed to keep it in Rust.
3. Tests that compare programs on SPIR-V with WASM, in the repository.
4. The pull request for step 3: draft PR #48 opened from `feature/spir-v` to `main`.
5. CI on PR #48: **ALL 6/6 CI jobs PASS** (`milestones` 8m09s, `modules` Linux 53s / Windows 1m18s, `spirv` Linux 6m31s / Windows 6m11s, and full Lean kernel `verdict` 23m11s)! All 4 Lean kernel fuel blockers (`checks.bend`, `tree.bend`, `module.bend`) are fixed and verified in CI.
6. Move the pin of VK-GL-CTS to the release tag `1.4.8`. Pin lavapipe and SwiftShader in CI as extra judges.
7. Ask the owner about a review sweep: `src/Compiler/Prims/impl.bend` (proven code) was touched by the fix of the floats.

**Host modes.** Today there is only the safe one, on both systems: buffers on the device, copies when they grow, a limit on pages, dispatches of about 20 ms, a fence limit of 1.5 s. The fast mode for Linux (memory reserved at the start, no copies) is NOT written. It is a change of the host only: the program and the laws stay the same. Do not use it on Windows.

## 6. Speed (step 4)

Do this without a regression of WASM. Today the whole compiler is about 100 times slower on the GPU than on WASM: 1.1 KB of input takes 320 ms on NVIDIA, 1,650 ms on Intel and 3 ms on WASM.

Measured: a turn takes 70-90 ns on NVIDIA and 400-500 ns on Intel, whatever the layout of the data. The best of 7 layouts gave 1.27x. So a large gain must come from here:

1. **Many lanes.** Parallel by default; `foo!()` as a preference. The contract and L5 are ready for it: they hold for any number of lanes.
2. **Hot functions as modules of their own**, compiled from Native to the shader language. The contract allows more modules. Up to 3x in an early measurement.
3. **Fewer turns**: one instruction for a frequent pair, results straight into the next frame. Each new operation of the machine needs one more lemma of L6.
4. A cache of the driver's pipelines; the fast mode of the host on Linux.
5. A record of tuning for each target, in the shared part (allowed, see 2). Today the optimizer is tuned by hand for WASM. Those values stay as they are for WASM.
6. **The solver's search on the GPU**: wide batches of independent candidates, one lane each, with a small fixed memory; small inputs stay on the CPU. The owner expects much from this. 10-50x on the search part is a guess, not a measurement.

## 7. Limits that hold

- `AGENTS.md`: no agent may change it. `README.md`: only the section on SPIR-V. Other `.md` files: ask first.
- The `bend` submodule: never change, update or rebuild it. git has `submodule.recurse=true` on this PC, so a switch to a branch with another pin moves it.
- A law is refuted only by a real counterexample that can be run again.

## 8. Tests, and what does not run on native Windows

- What was run last, on Windows from a clean folder: `program` 0 failures, `random` 0 mismatches. `official` and `validator` had the right numbers on Windows before their last changes, and on Linux (clang 18); their last clean Windows run had not finished at the time of this handoff.
- The tests of SPIR-V run on Windows without WSL and on Linux: `bun src/Spirv/tests/{program,random,official,validator}.ts WORK`. `src/Spirv/tests/spec.ts` says which tools they need.
- `bun src/Front/tests/io.ts WORK`: programs with IO, as a user compiles and runs them.
- `bun src/Compiler/bench/cost.ts WORK BASE`: fails when a WASM program costs over 2% more than with the compiler of the commit BASE. A cost taken on purpose is a new line in `src/Compiler/bench/trades.txt`.
- Not on native Windows, as they need a Unix shell: `bun run chkdefs`, `src/Front/tests/run.ts` (both tried); `bendcheck`, `src/Compiler/bench/js.ts`, a command of `search.ts`, `tools/bend-synth/{chk,remaining}.sh` (only read). The WASM tests need opam.
- To do: start `chkdefs`, `bendcheck` and `src/Front/tests/run.ts` from TypeScript, as `src/Shared/shared.ts` starts Bend (`BIG_STACK`), with no `sh` on Windows. First test that the stack of Windows is large enough for the deepest proofs.
