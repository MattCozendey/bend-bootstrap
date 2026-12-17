# HANDOFF: re-proving the fast runtime

For provers that continue this work. AGENTS.md is the source of truth. This file only records the
state, the tools and the pitfalls that we found.

## 1. Goal

The runtime was rewritten for speed: VM speed-ups (4-field cells, packed tuples, a new copy and
walk) and hybrid codegen (some defs compile to Cir functions). The VM calls these functions through
`FN.cg_dispatch`. The last proven commit is `9b26ed3`. The goal is to make this a proven Bend
compiler again, with these rules:

- The 4 laws of 3.6.1 (`no_wrong_result`, `no_other_failure`, `enough_memory`, `in_subset`) and the
  theorems of 3.6 never change. No `@unsafe`, no new axioms.
- The runtime (`Machine/impl.bend`, `Codegen/impl.bend`, `Cir/impl.bend`) stays as it is. Change
  it only when the checker shows a real counterexample. Do not measure speed.
- You may restate, split or replace internal lemmas and internal `law`s (for example `se.op.*`)
  without asking. Do not check by hand whether a lemma is false: try to prove it, and let the
  checker show it.
- Do not use `--verdict` until the end (once, on `src/main.bend`). Use `--check-only` before
  that.

## 2. Tools

Run all of them from the repo root. Run `bun install` once.

- `bun run preflight <file>`: static errors (parse, arity, undefined names, open brackets). It is
  fast. It flags each law fill as `duplicate-def`; that is a false positive.
- `bun run chkdefs <file> [REGEX] [--all]`: the kernel's per-def check (`term_check` +
  `def_check`) on each def of the file. It trusts imported defs and prints every failure
  (`==== FAIL <def>`), then `DONE ok= fail= trusted=`. It takes seconds to a few minutes. With a
  REGEX of the defs you changed, it takes under a second. On a parse error it prints `LOADFAIL`.
  This is the repair loop.
- `bun run synth goals|prove <file> <def>`: shows the goals at `?TODO` holes and searches for
  proofs (AGENTS 2.1.6: use it first for every proof). It works only on `?TODO` holes.
- `bun run bendcheck <file>`: `bend --check-only` with the big stack. This is the judge. It
  stops at the first error and takes 1 to 6 minutes per file.

Both `chkdefs` and `bendcheck` need the big stack (`ulimit -s` and `BUN_JSC_maxPerThreadStackUsage`).
The scripts set it.

How to read the judge:

- `Error: N TODOs found` counts the `?TODO` holes, plus each imported spec `law` whose proof is
  in a file that is not imported. If `chkdefs` gives `fail=0` and the judge prints only a TODO
  count, the file is done when N equals the number of imported laws that it does not prove.
- `SOME PROOFS FAIL` also appears when there is only a TODO count.

## 3. Pitfalls we hit (read before you start)

- **Law fills**: `law X:` in a spec file is filled by `def Alias.X(...)` in a proof file. The
  internal name is `spec:X`. A checker that selects defs by name misses fills; `chkdefs` selects
  them by source file.
- **A law whose proof is not loaded cannot be used live** ("a def whose body is implemented before
  the def is used"). If your file cannot import the proof, take the law as a premise type (pattern:
  `VmIncLaw(funcs)` in `sem_vm.bend`, `DecOk`/`DecSupply` in `sem_prims.bend`). Pass it up to the
  top level, which gives the real proof.
- **Rewrite direction**: with `e : {a == b}`, `%e : P; body` has the goal `P(b)` and `body : P(a)`.
  Many ported proofs had it the wrong way: use `Equal.sym`. A `%` whose motive has no `_` rewrites
  nothing.
- **Linearity** ("consumed more than once"): rebuild the value from its `+` fields to get a copy
  that can be used again (pattern: `dec.node_bang`, `dec.st_bang` in `routines/dec.bend`). A
  hypothesis that is a function can be used only once. Make it a Bool equation
  (`{f(..) == True}`) if the proof needs it many times (`cp.SameIn` in `copy.bend`).
- **Reduction**: `with_regs`, `set`, `Lg.St.reg` and `Cell.get` reduce only on a constructor. Match
  the state into `Cr.Cir.State{...}` first. A `case _` branch does not reduce: write out each
  constructor. `Nat.cmp(0n, b)` needs `b` split into `0n` and `1n+_`.
- **Kinds**: a Sigma (`&x: A -> B`) is a Type, so it cannot take a `+` binder. Erase binders that
  have function types (`-f`), or you get "expected Data, observed Type".
- **`TODO` without `?`** is an undefined name, so the file does not load. Use `?TODO`.
- **Runtime facts**: cells have 4 fields, and `Cr.Cir.Cell.get` maps every field ≥ 3 to f3.
  `M.make` takes 4 args (r, h, a, b). `M.walk`, `M.walk.scr`, `R.Alloc.put/st/st.of`,
  `Mc.R.free()` and `Me.Need.of` are gone (`R.Make.st`, `R.Alloc.cell`, `Lg.St.make.bump`). The
  move laws take an `extra` parameter (`funcs = R.Funcs(extra)`).
- **Codegen meta**: a Ref cell's f3 can hold a function id above its low 8 bits. Under the VM
  invariant (`Hp.V.ref.prim`) those bits are 0, so the VM laws never reach `cg_dispatch`. The
  codegen layer (`sem_vm` Section 4) must prove that path. `StripCell`/`StripState` remove the meta
  (f3 → f3 & 255), so a codegen state follows a VM state step by step.
- **Memory**: the machine had 15 GB. Two whole-file checks at the same time, or many agents, got
  killed (`Killed` in the log, no `DONE`). Run one check at a time.
- **Never delete a law fill, even for a moment**, without a backup. Keep scratch output out of
  the repo: redirecting checker output to a bad path once left junk files in the repo root.
- **Do not change** the `bend` submodule, `.md` files or AGENTS.md.

## 4. State at commit 3ce576f

Clean: every def checks, law fills included. These are 61 files not listed below, plus
`routines/dec.bend`, `Cir/runs_as_cir.bend`, `Codegen/sem_inline_prims.bend` and
`Codegen/sem_prims.bend`.

Open work, roughly in dependency order:

| File | State | What remains |
|---|---|---|
| `Machine/routines/walk.bend` | 503/504 | `R.walk.spec`: proof must be written again for the new walk (old: about 10k lines in 9b26ed3, `wk.walk_spec_go`) |
| `Machine/routines/copy.bend` | 417/417, law is `?TODO` | `R.copy.spec`: new loop invariant for `Fn.copy`/`Fn.copy_slow` (build stack, todo bits, poison, compact cells); old proof about 25k lines |
| `Machine/moves/ret.bend` | let-binding part checks | `Mv.mv.ret.tupa`: tuple packing (6 compact branches + fallback), never proven. `rt.let.after_one` needs the copy import back on (it is commented out with `# TEMP`) |
| `Machine/moves/call.bend` | first part mostly checks | Port the tail (sections 7a–9c and the 9 fills `mv.ev.ref`, `mv.ret.app.*`, `mv.ret.fun.*`) to `extra`, 4-arg make, no `M.walk`. Prove the new `M.prim1`/`M.prim2` fast paths |
| `Machine/moves/ev.bend`, `moves/round.bend`, `moves.bend`, `Machine/runs_as_eval.bend` | not checked yet | Port to the new runtime |
| `Codegen/sem_vm.bend` | 500/500 | Section 4: `CgIncOk` and `CgReleaseOk` done. Next: make/make4, the `Stmt.call` case of `vm.rr_exec`, `CgDecOk`, the other routines, then Part B (lift `Mach.round` + the dispatch branch) |
| `Codegen/sem_expr.bend` | 274/275 | 21 of the 27 `se.op.*` laws are open. Take the routine specs as premises from sem_vm (`Cg*Ok`). `env_ok_frame`/`ctx_ok_frame` have no caller yet. Then the main theorem |
| `Codegen/sem_tree.bend`, `sem_image.bend` | being repaired | `FuncOk`; the compile-loop invariant to `DispatchMapOk`; what `cg.input.*` needs |
| `Codegen/runs_as_eval.bend` | checks apart from holes | The 5 `?TODO`: `cg.dispatch.ok`, `cg.input.spec`, `cg.input.mem`, `cg.round.safe`, `cg.round.tot` |

Proof chain: sem_vm Section 4 → `se.op.*` → sem_expr's main theorem → sem_tree `FuncOk` →
`DispatchMapOk` → `cg.dispatch.ok`. Section 4 Part B → `cg.round.*`. sem_image → `cg.input.*`.

## 5. Closing steps

1. 37 proof files cannot be reached from `src/main.bend` (all VM proofs, all `sem_*`,
   `Machine/runs_as_eval`). Import them into the chain (for example through
   `Codegen/runs_as_eval.bend` or `Compiler/proof.bend`) so every law has its proof in the book.
2. `bun run bendcheck src/main.bend` must print `ALL PROOFS CHECK`. Then run `--verdict` once.
3. Sweeps (AGENTS 2.1.3), the WASM tests for the extended subset (`src/milestones.ts`, 3.9.1.3.4),
   then `bun run selfhost` to build `src/main.wasm` again (3.8.7).

## 6. Plans for the large proofs

### `Mv.mv.ret.tupa` (`moves/ret.bend`)

- Branch control: about 20 runtime conditions. Invert the switch index
  (`br_table.target(12, t3-2, 0) == j` → `t3 == j+2`; copy `U32.subadd` from the Cir sim files).
- Node lemmas for the new con, word, u32 and nat cells (patterns: `wk.node_word`, `wk.node_nat`,
  `wk.v_tm_word_at`). U32 shift lemmas for wcon (`k = (bits<<1)|b` at width w+1; at width 8 the
  byte cache cell `27+k`).
- The kid-read-after-make shrink: copy from `sem_prims.bend` (`sp.make_kid_ready`,
  `sp.v_tm_shrink_go`, `sp.node_ok_app`). Replace the 39 old `rt.v_*`/`rt.alloc_*`/`rt.tupa.*`
  defs with it.
- Structure: a predicate `rt.tp.Pre(s)`, plus `pre_set`, `fallback` (port of
  `after_pop`/`after_make` to `R.make.spec` with 3 fields), `skip`, one def per packing arm, and a
  shared finish lemma with root `Rt{focus, 0, Tup{q, a, v}}`. The new `M.ret.tup` writes no `ij`.

### sem_vm Section 4

- make/make4 need the eval of the header expression on `WR(crg, st)` as a premise of
  `vm.strip_exec_make`.
- dec, copy, one, walk and the others run through `Stmt.call`: add that case to `vm.rr_exec`
  first. If strip commutation fails when a Ref cell with meta is freed (release keeps f3), restate
  `StripCell` so that it also masks f3 of FREE cells.
- For sem_expr: a conversion between `Hp.V.Held` on the stripped state and `SS.V.held.at` on the
  real state, and `ImgOK.agree` on the real cells. Carry `hb` (`len rs ≤ 64`) to the top.
