# HANDOFF: re-proving the fast runtime

## Start here. Prove as much as possible as fast as possible.

The user wants proof work only. Skip linting, polishing, review sweeps and unrelated
cleanup. Keep the four laws fixed. Change runtime code only for a real counterexample
from the checker. No unsafe code, axioms, weakened guarantees or bypassing checks.

1. Group failures by shared cause. Read the first mismatch in each group. Fix the
   shared lemma, missing premise, import or rewrite, then recheck the group together.
   Check for an existing proof before writing a new one. Reuse it across callers.
2. In WSL, use preflight and synth first. Run `bun run chkdefs FILE REGEX --quick
   --keep-going` during repairs. Check that the names and counts match your intent.
   Drop REGEX for the file check. Use `--changed` before committing to isolate edits.
   A passing local check trusts imports and accepts holes. Keep the final gates in §5.
3. If a check stalls, read the last CHECK line. Isolate that definition with a timeout.
   Check for accidental reduction of large terms or mismatched types. Keep working
   on independent proofs while a long check runs. Stop stale jobs you started.
4. If using subagents, give each a disjoint set of files and a specific proof goal.
   One coordinator owns shared interfaces, imports, checkpoints and the check queue.
   Serialize heavy checks with `flock /tmp/bend-bk.lock` in WSL. Monitor progress,
   memory, the last CHECK line and blockers. Reassign stalled work promptly. Verify
   each agent's results against the current checkout before merging or committing.
5. Save frequent focused checkpoints. Record actual checker counts, remaining holes
   and the next useful proof here. No runtime benchmarks.

## Current checkpoint (2026-12-17, session 4, cloud)

Session 4 runs in a Linux cloud container (no WSL), on branch `claude/confident-pasteur-tso8yl`.
Last commit: `0fd58c2`. About 20 Opus subagents are running, each on its own files (list
below). The working tree holds their unchecked WIP. Before you commit it, check that each
changed file loads.

### Decisions in this session (all approved; the 4 laws in `Compiler/spec.bend` did not change)

- **Runtime 1:** non-tail direct calls are removed (`can_direct` requires tail).
- **Runtime 2 (loop Q2):** the loop register is `U32.or(1, U32.shln(Cg.args_q2mask(args,0n,0),1n))`,
  and `build_self_apps` reads the Q2 bits back. `SS.LoopOk` replaces the old pick.
  `se.op.self_call` needs arity <= 4, which `Cg.sig.go` (impl.bend:436) gives.
- **Runtime 3 (register guard, in progress, agent RootBound):** `Cg.compile_def.built` commits
  only if `Nat.is_le(Cg.nat_max(mr, Cg.r.first(ar)), 64n)`. Otherwise the def stays on the VM.
  Why: `Hp.h.count` needs <= 64 roots.
- **Kept:** `SS.Kept(st, st2, rs) = Hp.Agree(Rts.cells(rs, st), KCells(cells st), KCells(cells st2)) && U32.is_le(next st, next st2)`.
  `NonTailPost.of 0n` and `ArgsPost.of 0n` end in `... & {SS.Kept(st, st2, RR)}`, with
  RR = OwnItems.rts ++ ParamRts ++ rs_caller. The lemmas are `se.kept.*`.
- **FRoom:** `SS.FRoom` includes `List.is_empty(rs_caller)` (true at every function entry).
- **Fin-mode memory:** `sx.bd_room` is FALSE as stated. It is being replaced by `pm.bd_room`,
  with `SS.ERoom` threaded into `sx.Pre` (agent exprB2; uses in sem_expr_main2:147/198, main3).
- **call_redex bail:** we do NOT change the 5-post contract of `rdp.ll4`. Instead,
  cap' = cap + 1 + 2*size(term s0) + 4*big. Agent callredex must first check that cap' fits the
  final bound (need.peak / F). If it does not fit, stop and report.
- **Tree skeleton V7:** W2 = Or(Or(W, Fwd), stuck & Ef). Fwd means "the call reaches this
  node's term". Pre's LV/vals facts are `|| Ef`. ScOk's cell vals moved to ScVals.
- **Open gap:** `ImgOK.agree.tbl` does not record field 0 of image table cells 283..307.
  Agent kept chooses: add f0 to `Machine/image/spec.bend`, or prove that no root reaches a table cell.

### Holes (`grep -c '?TODO'`, working tree): 111 raw, about 60 real

Not real: 28 in `sem_tree_main.bend` (case placeholders that the tree helpers fill), 5 in
`sem_expr_main.bend` (dispatch slots, proven in main2/main3), 11 in the scratch file
`routines/zz_part_tmp_*.bend` (delete it before the close; it is not source).

| Area | Files (holes) |
|---|---|
| Expression | sem_expr_main (`sx.case.app`, `args_live`, `args_q0`, `sx.bd_room` to delete), sem_eprim1 7, sem_eprim2 4, sem_expr 2 (`se.gap.dec_kept`, `make_kept`), sem_expr_ops3 1 |
| Tree | g1a 4, g1b 2, g2m 3, g3 3, g3m 3, g3n 2, g3p 1, g4 2 (`tg4.w2l` fails after V7: port it), `case.ann` |
| Function entry | sem_body 7 (`sb.hul`, `sb.names`, `sb.inc_ss`, `sb.dec_ss`, `sb.make_ss`, `sb.ref_cells`), sem_round_disp 2 (`rdp.st.bail`, `rdp.ll4`), sem_tree `st.funcok_nregs` (needs Runtime 3), `st.vmf_keep`, `st.funcok_vmf` |
| Machine | copy_loop 12, walk_prj_con 3, walk_prj_nat 3, walk_prj_word 1 (all three wait on `walk_bind.bend`, `wbd.*`), call_redex 1 (`cr.sw_b`) |

Done (0 holes, checked by regex): sem_expr_main3 152/0, sem_dtail 45/0, prim2 139/0,
prim_paths, prim_name, cr_dpre 40/0, call_bail 12/0, sem_post_mono 24/0, sem_tree_g5/g5s,
sem_expr_ops2 56/0, walk_go 11/0, sem_spec (last whole check 111/0).

New files this session: `sem_expr_top.bend` (`sxt.main`, the expression dispatcher; tree_g4
calls it), `sem_expr_room.bend`, `sem_post_mono_args.bend`, `sem_room_root.bend`,
`sem_eprim1/2.bend`, `sem_tree_g*.bend`, `sem_tree_go.bend` (`tgo.top`), `cr_dpre.bend`,
`call_bail.bend`, `walk_prj_{word,con,nat}.bend`, `copy_loop.bend`.

### Close (not started)

1. Wire every new file into `src/main.bend`. A file that USES a law must import the file
   that FILLS it, directly or transitively.
2. `bun run bendcheck src/main.bend` until ALL PROOFS CHECK, then `--verdict` once (3.2.5).
3. WASM tests for `br_table` and `call` (3.9.1.3.4): not started.

### Tools and rules (the scratchpad is lost when the container ends)

- Checker wrapper (scratchpad `chk.sh FILE [REGEX]`): `bun run chkdefs FILE REGEX --quick
  --keep-going` with 4 slots (one per core) and a 7 GB memory kill. Check by regex, a batch of
  5 to 15 defs at a time. A whole-file check of a file over 150 KB holds a slot for a long time.
  `--changed` compares to git HEAD only, so after a WIP commit it checks nothing.
- Load-only check: a regex that matches nothing, for example `'^NOMATCH$'`.
- bend-synth: start the server with `BEND_SYNTH_WORKERS=2 BEND_SYNTH_MEM_MB=3072 bun
  tools/bend-synth/synth.ts serve`. The defaults (1 worker, 1 GB) cannot load our files,
  and a client that finds no server starts one with the defaults. Run preflight, then
  `bun run synth prove FILE DEF --budget 60 --wait 90`, before you write a proof by hand (AGENTS 2.1.6).
- Never leave a shared file in a state that does not load: work in a scratch copy, then
  splice it in. One load failure blocks every agent downstream.

### Running agents (owner: files, goal)

expr (sem_expr_main), exprB2 (ERoom / bd_room switch), kept (se.gap.*, table f0), eprim1,
eprim2; tree (V7, case.ann), TreeG1a2, G1b, G2 (top Mat), G3n, G3p (pre_set), G3m, G4 (port
tg4.w2l), Ann (inst_subst); callredex (cr.sw_b, cap'), wfword (walk_bind, then wfw.con_prj),
wfcrest (walk_prj_con), wfnat (walk_prj_nat), CopyKid, CopyPart, CopyFin (copy_loop);
RootBound (Runtime 3). Unowned: sb.names, sb.hul, S3 wrap_body hfr, st.vmf_keep /
funcok_vmf, rdp.st.bail / ll4, sb.inc_ss/dec_ss/make_ss/ref_cells, and the close.

## Previous checkpoint (2026-12-17, session 3)

User decision: any route that keeps the compiler proven is fine. Small runtime changes are
allowed when they make a proof possible (no major rewrites). Laws of 3.6 stay fixed.

Checked counts (`chkdefs FILE --quick --keep-going`, working tree of the last commit):
ret 693+7/0, unpack 679/0, sem_loop 114/0, runs_as_eval 215/0, call 902/6,
walk_go 8/0, walk_app 88/0, walk_prj 71/0. sem_expr 417/3 (NOT committed, see below).

`?TODO` holes (13): ret 2 (`pack_con`, `pack_wcon` in `rt.tp.dispatch_j`), unpack 1
(`up.tot_con_case`, the last piece of `R.unpack.spec`), walk_prj 4 (`wp.after_unpack`, `wp.fast_con/nat/word`),
walk_go 1 (App case of `wg.go`), copy_slow 1 (build loop), runs_as_eval 3 (`cg.bodies.ok`,
`cg.round.safe`, `cg.round.tot`). Plus 14 unfilled `se.op.*` laws and 6 failing call defs.
unpack.bend: 698/0 after `9c8bf6b` (u32, nat and word arms proven). sem_expr 420/0 after `82d7ce2`.

Word arm: DONE (`up.tot_word_case`, `up.word_finish`). Templates and the generator are in
`tools/proofgen/` (`gen_word.py` fills state-link chains). Old recipe kept for reference ( w = Fd2, bits = Fd3, `Hp.view.word` gives
word.ok and t == V.word(to_nat w, bits)). Case on `U32.is_zero(w)` as in `up.tot_nat_case`.
- w = 0: copy `up.tot_nat_run0` (prefix also sets reg 6 = f3(g0)); labels wnil/unit.
- w > 0: target V.word(1n+n, bits) = Tup{Q1, Lab wcon, Tup{Q1, bit(is_ne(and(bits,1),0)),
  Tup{Q1, V.word(n, shrn(bits,1n)), unit}}}, n = to_nat(sub(w,1)). Kid in reg 4 by 3 branches:
  pw == 0: set4 `Mc.I.wnil()` (`up.fix_at_wnil`, `up.img_at_root_nv`); pw == 8: cache root
  `up.img_cache_root` with `up.word_ok_8_lt` + `up.word_ok_step`; else `up.tot_make_word_in`
  with `up.word_ok_step`. `Op.shr_u` evaluates to `U32.shrn(a, to_nat(and(1,31)))`.
  Then a shared `word_finish` (model: `up.nat_finish`): `up.tot_make_pair_in` reg 5 over (reg4,
  unit), then reg 4 over (bit cell, reg 5); the bit cell is `Mc.I.true/false()` by `K.bool.case`
  on the bit (`up.fix_at_true/false`), the pick via `up.eval_pick`. Missing small lemmas: U32.and(b,1)
  == Bool.to_u32(is_ne(and(b,1),0)), and is_data/vals of the inner pair Tup{Q1, word, unit}.
  Tail: `up.tot_pair_tail` with label wcon; |L4| = 3+|L| exactly when the kid is a new cell.
Con arm: two incs (`up.inc_in`, as in `up.tot_tup_case`) and two makes with computed headers
(`up.node_tup_val` with dflag/fv; see `rt.tp.mk_node` in ret.bend for the header proof).

Field-3 audit for `cg.round.*` (Machine/impl.bend, 2026-12-17): 58 raw `M.f(3n, ...)` reads; the 4
masked ones (`& 255`, lines ~1376/1449/1618/1621) are the Ref prim-id reads. By function: M.redex 7,
M.prim2 7, Fn.walk.prj.word 7, Fn.walk.prj.nat 6, M.ret.tup 4, M.out.byte 4, Fn.walk.prj.con 4,
Fn.unpack_pair 3, M.prim1 2, M.out.con 2, M.ev.rwt 2, Fn.walk.mat 2, and 1 each in M.ret.rwt, M.out,
M.last, M.get, M.ev.let, Fn.walk.app, Fn.copy.part, Fn.copy.finish. Most read cells whose tag was
just tested as non-Ref (tup/mat/word/nat/con/frame), where StripCell commutes. Only ~20 reads can
see a Ref cell: M.redex, M.prim1/2, Fn.copy.part/finish (raw copies: prove strip commutes with
copying f3 verbatim), M.get, M.last. So the strip lift needs a per-read "not Ref, or masked, or a
raw copy" fact at about 20 sites, not a generalization of every move law. Masking those few reads
in the runtime is the fallback (allowed by the user if small).

Largest remaining work, by size: (1) `cg.round.*` (strip lift of the whole round, see 7 below);
(2) `cl.redex_call` (NextM/HaltM restatement, 36 prim fast paths); (3) sem_expr main theorem;
(4) copy build loop. The compact arms are the most common but cheapest.

Pattern for compact arms (u32 done in `up.tot_u32_run`): sets, `up.tot_make_word_in`/`nat_in`,
`up.img_lab_root` + `Hp.h.rts_swap` for the unit root, `up.tot_make_pair_in` (generic 842 make
over two roots; kid reads via `SP.sp.make_kid_ready`), then a tail like `up.tot_u32_after_make4`.
Make lemmas now pass `est: st2 == R.Make.st(cst, r, cell)` to their continuation, so register
facts come from `up.reg_make_same/ne`. The generic tail is `up.tot_pair_tail` (any label id/name). The nat arm
(`up.tot_nat_case`: `tot_nat_run0`, `tot_nat_runS`, `nat_finish`) is the model for word: case on
the width, `K.bool.case` for the inner `if`, static image roots via `up.img_at_root_nv` +
`up.fix_at_*`, and the generator in the session scratchpad (`gen_nat.py`) builds the state-link
chains. Word needs two pair makes (bit pair, then wcon pair) and the byte-cache root for width 8.

Most shared cause: compact values (word, u32, nat, con). 9 of the holes are their arms.
`Hp.view.word/u32/nat/con` (heap laws) give the term from the tag.

Done this session:
- ret: `rt.tp.arm_u32` and `rt.tp.arm_succ` (copy of arm_u32; helpers `rt.tp.decs_make`,
  `mk_node_nat`, `succ_tgt`, `u32_add1_nat`). Pattern for one-make arms: `decs_make` + a node lemma.
- unpack: `R.unpack.spec` body checks (`up.body_ok` dispatch by tag, fail and tuple arms done).
  It rests on the 4 compact arms.
- codegen: `cg.dispatch.ok` = `SL.sl.dispatch.ok(..., cg.bodies.ok(...))`. `sl.dispatch.ok`
  restated to take `sl.BodyOks` (the old `hreqs` was unprovable). `CgTrie/CgExtra` are
  `SL.sl.cg/extra` by name (never compare images definitionally).

Next steps, by value:
1. unpack u32 arm (`up.tot_u32_case`): set 2, set 3, `up.tot_make_word_in` (reg 5, width 32,
   bits f2(g0), `up.word_ok_32`), `Hp.h.rts_swap` after `up.img_lab_root` (unit root), then
   `up.tot_make_tup842_in` (reg 4, ca = alloc5, cb = lab unit), then `up.tot_u32_after_make4`.
   V.u32(v) = Tup{Q1, Lab u32, Tup{Q1, word(32,v), unit}}, so cost_fst = 3. The kid reads of the
   842 make (ha_tm, hb_tm, ha_rc, hb_rc) come from the roots: Held at the pre-make state, then
   `view.frame` with `up.agree_make_only`. Nat/word arms follow with `up.tot_make_nat_in`.
2. ret `pack_wcon` (make path: `decs_make` + word node near ret.bend:11533; cache path ends
   with set focus 27+k) and `pack_con` (needs a con node lemma).
3. walk App (plan from agent): `wa.walk_app` matches the arg; Var goes to `wa.walk_app_var`,
   others to `wa.walk_app_leaf`. In-range path: `R.nth.spec`, `wk.inc_in_64`, `wk.make4_in`,
   `wa.var_tail`; needs a chain lemma (j-th element gives `AM.local(e,q,j)` with KNOWN flag;
   model `cp.nth_chain_elem`, copy.bend:4648). Out of range: poison make + `hn_new` for L+2.
4. call: (a) register lemma: `R.unpack.spec` with in_func=False gives H on
   `Regs.with(st2, regs(sr))`; apply `Hp.h.set` for regs 29,20,15,19 and `Regs.kept`
   (`cl.regs_kept_get/set`). Then rewrite `cl.redex_prj*` on `R.unpack.spec` (non-pair or q=0
   halts with 2; raise constant in `after_push2` from 2 to 5). (b) `mv.ev.ref`: prove the takes
   path and the closed-value path (`am.ok_val`). (c) `cl.redex_call`: restate as NextM/HaltM; the
   36 prim fast paths need machine proofs against `eval.*` laws; cg_dispatch unreachable via
   `Hp.V.ref.prim` ((f3>>8)&8191 == 0).
5. copy build loop: aux pair cells (tags 23, 24) and Con cells carry no Bk.Term, so the old
   invariant needs a piece type (`Pc.t{term} | Pc.p{tg,a,b}`). `Inv` reads H at
   `cp.with_regs(st, regs st0)`, regs 10=croot, 4=cs, 6=cd, 1=ce, 2=cl, nregs 14. Use
   `cp.SameIn`/`SameF1(outer_nodes)`.
6. sem_expr (uncommitted work in the tree; backup of the committed file is in git): `MakeSS`/`MakeB`
   restated to match `CgMakeOk`; new `se.mk.*` helpers, 3 fail. Laws `lab/rfl/expr_fold/make_*/
   build_apps_ret` need `hmk: MakeSS` and a `BdRoom(x, n, L, bd)` premise (fin mode: n+|L| <= cap);
   `check_q2/self_call` need `DecSSs`; `env_ok_frame` needs env cells held at st2.
7. cg.round.*: the round reads f3 without the 255 mask, so strip does not commute. Cheapest route
   (allowed by the user): a small runtime change that masks those f3 reads (or keep meta out of
   reads the VM does), then lift `round.sim` through `StripState`. Else generalize move laws over meta.

## Previous checkpoints (2026-12-17, after section 7.1)

This section supersedes the older progress reports below. The compiler still needs
a full check. No runtime changes, no changes to the four laws, no `--verdict`.

### Current status

- `f833c34`, `31790da`, `4a8c300` close `cg.input.spec` and `cg.input.mem` and wire
  them into `Codegen/runs_as_eval.bend`. The six targeted input and metadata definitions
  there check. All 368 local definitions in `Codegen/sem_image.bend` check (83.7 s).
  `CgMeta` and `CgIn` use the image definitions directly to avoid expanding the trie.
- `0d3bd7e` proves `wp.arith_cost`. Four holes remain in `walk_prj.bend` for the
  unpack continuation and the three fast paths.
- `bun run preflight src` counts 16 explicit holes in 13 definitions. The other
  twelve holes are in `moves/ret` (5), `walk_go` (2), `copy` (1), `unpack` (1)
  and `Codegen/runs_as_eval` (3, dispatch and both round proofs).
- 16 more laws have no matching definition in the source. All are `se.op.*` in
  `sem_expr.bend`. Its 400 implemented definitions check, including
  `se.finish_val.tail_zero`. The 11 duplicate declarations reported there by
  preflight are law fills. Six stale references remain in the two Machine smoke files.
- The 32 visible gaps exclude failing definitions and missing intermediate lemmas.
  `unpack.bend` checks 650 with one failure in `up.make_next_ge2`, in addition to its
  hole. Start there. For `se.op.ctx_ok_frame`, reuse `SI.img_ok.at.frame` and
  `SI.ref_cells.frame` in `sem_image.bend` and carry `ConstsOk.of` through each case.
- `bun run chkdefs src/main.bend --open` reports 51 bodyless declarations in the
  loaded book. Matching definitions exist elsewhere in the source. Bring their
  proof files into the import chain and check them. Do not add 51 to the gap count.
  The loader does not count explicit holes in bodies. TypeScript checking passes.

### Repair loop

- `1a31454` and `58b42a5` add compact diagnostics, `--open` and `--keep-going`.
  Use `bun run chkdefs FILE --quick --keep-going` for a file, or add a name regex
  to isolate errors. The checker prints each name before starting it. Quick mode
  avoids normalizing the entire error context. The unmodified Bend checker still
  decides the final result. Run one heavy check at a time in WSL.
- If checking stalls, look for a missing rewrite placeholder, a missing constructor
  annotation, or a comparison of two image expressions. For example, use
  `IP.st.cells.len` for the VM cell count and `SI.cells_of.encode_len` for the
  codegen to VM length equality. Both avoided large reductions in the image proofs.

### Earlier checkpoints in this session

- `097259a` fixes the three App helper proofs. All 88 local definitions check.
  `bendcheck` reports eight imported TODOs. The full App case is still missing.
- `3641108` fixes projection dispatch and the double use of the unpack premise.
  `walk_prj.bend` checks 73 definitions with five holes. `walk_go.bend` checks eight
  definitions with two holes. These counts include definitions with holes.
- `215568b` proves the image tag condition for stripping FREE cells and repairs both
  term transfer steps. The 18 edited definitions checked. The whole file is still open.
- `de6df10` adds `bun run chkdefs FILE --quick --changed`. It prints each name before
  checking and stops at the first failure. The filter uses the working diff from HEAD
  for tracked definitions. After committing, use a regex or drop `--changed`.
  It skips unchanged callers. Use `timeout 30s bun run chkdefs FILE REGEX --quick`
  to locate expensive definitions without exhausting WSL memory.
- Proof work only. Skip review sweeps per user request. Keep the runtime and laws fixed.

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

> **Last checkpoint warning.** The final commit saved `sem_vm.bend`, `sem_image.bend`,
> `moves/ret.bend` and `routines/unpack.bend` while agents were editing them, and they were not
> checked. If one fails, compare with commit `b4db0b3`, the last state known to check.
> `sem_expr.bend` was checked: 338/339 (only `se.finish_val.tail_zero` fails, as expected). The
> planned new files (`walk_cases.bend`, `walk_prj.bend`, `sem_loop.bend`, `copy_slow.bend`) do
> not exist yet. The old proofs to port are in `git show 9b26ed3:<path>`.

## 4. State (updated at each checkpoint; see `git log` for the commit)

**These files CHECK.** `chkdefs` gives `fail=0` on every def, law fills included. Do not "fix" them,
and do not believe an old note that says otherwise. If the judge (`bendcheck`) fails on one of
them, the error is almost always in an IMPORTED file that is still being edited: read the
location in the error.

- All of `Cir/*`. This includes `runs_as_cir.bend`, `halt.bend`, `impl.bend`, the
  `simulation_*` files, `module_*`, `leb_round_trip`, `instrs_round_trip`, `more_fuel`.
- `Machine/impl.bend`, `Machine/shared.bend`, every `Machine/*/spec.bend` and `*/impl.bend`
  (logic, header, canon, am, image, heap, prims, memory), `heap/view.bend`, `heap/count.bend`.
- `Machine/routines/`: `dec`, `input`, `prims`, `nth`, `out`.
- `Machine/moves/`: `ev.bend` (its 10 `mv.ev.*` laws), `round.bend` (`round.sim`, `inv.vb`,
  `inv.val`). Also `Machine/moves.bend` and `Machine/runs_as_eval.bend`.
- `Codegen/`: `impl`, `spec`, `sem_spec`, `proof`, `valid`, `valid_stmt`, `valid_tree`,
  `size`, `round`, `sem_prims`, `sem_inline_prims`, `sem_tree` (incl. `st.make_dispatch_ok`
  and `st.wrap_body_ok`). `sem_vm` checks fully, but its Section 4 is not complete.
- `Compiler/impl.bend`, `spec.bend`, `proof.bend`, `need_big.bend`, `img_small.bend`.

**Open work**, roughly in dependency order:

| File | State | What remains |
|---|---|---|
| `Machine/routines/walk.bend` | all defs check; the law fill is a bare `TODO` | Frame done: `wk.walk_top` proves the whole walk call from the loop invariant `wk.Rec`. The cases leaf, tag, tup and efq are done (`wk.walk_*`), with `wk.loop_step`, `wk.fin` and `wk.IH`. Open: the cases Lam/Mat/App (`walk_cases.bend`) and Prj (`walk_prj.bend`), then the dispatcher `wk.walk_go`. Plan in 6 |
| `Machine/routines/walk_cases.bend`, `walk_prj.bend` (new) | in progress | `wc.walk_lam/mat/app` and `wp.walk_prj`, each proving `wk.Rec(..., term)`, with the induction hypothesis as a parameter |
| `Machine/routines/copy.bend` | 455/455, the law is `?TODO` | `cp.copy_spec_of` gives the law from ONE obligation, `hslow`: the run of `Fn.copy_slow`'s body in its callee frame. The fast paths (share, local Var 0) are done. Open: the slow body (Var root, then the build-stack loop). It may go in a new `copy_slow.bend`. Plan in 6 |
| `Machine/routines/unpack.bend` (new) + `routines/spec.bend` | in progress | New internal law `unpack.spec` for `FN.unpack_pair` (used by Prj and walk) |
| `Machine/moves/ret.bend` | all but 1 check | `Mv.mv.ret.tupa`: the skeleton checks, with one `?TODO` (plan in 6). `rt.let.after_one` fails only because the copy/walk imports are commented out (`# TEMP`). Turn them back on when copy and walk check |
| `Machine/moves/call.bend` | loads; first part checks | 3 of 10 laws proven (`call.frames`, `ret.app.lam`, `ret.fun.lam`). Plan in 6 |
| `Codegen/sem_vm.bend` | all defs check | Section 4: `CgIncOk`, `CgReleaseOk`, `CgMakeOk` and `CgMake4Ok` are done (crg/`StripStateRegs` form). Next: adapters to sem_expr's `IncSS`/`DecSS`/`MakeSS`, then `CgDecOk` and the other routines, then Part B |
| `Codegen/sem_expr.bend` | 335/336 | 9 of the 27 `se.op.*` laws are proven (`img_agree_refl/trans`, `mem_ok_trans`, `frame_below_trans`, `cgh_nregs`, `env_ok_cons`, `static_root`, `var`, `q0_var`). Next: `ret_val` (it unblocks the last failing def, `tail_zero`), then the laws that use `make`, then the main theorem. Routine behaviour enters as premise types in CgH form (real state, `chs = []`, no crg) defined here: `IncSS` exists; `DecSS` and `MakeSS` are planned. All open `se.op` laws take `hmem: MemOk(x, st, st, L, bd)` |
| `Codegen/sem_loop.bend` (new) | in progress | Compile-loop invariant → `DispatchMapOk` → `cg.dispatch.ok`, with the per-def body proof as a premise |
| `Codegen/sem_image.bend` | being repaired | What `cg.input.*` needs |
| `Codegen/runs_as_eval.bend` | checks apart from holes | The 5 `?TODO`: `cg.dispatch.ok`, `cg.input.spec`, `cg.input.mem`, `cg.round.safe`, `cg.round.tot` |

Proof chain: sem_vm Section 4 → `se.op.*` → sem_expr's main theorem → (sem_tree `FuncOk`, done)
→ sem_loop `DispatchMapOk` → `cg.dispatch.ok`. Section 4 Part B → `cg.round.*`. sem_image →
`cg.input.*`.

## 5. Closing steps

1. 37 proof files cannot be reached from `src/main.bend` (all VM proofs, all `sem_*`,
   `Machine/runs_as_eval`). Import them into the chain (for example through
   `Codegen/runs_as_eval.bend` or `Compiler/proof.bend`) so every law has its proof in the book.
2. `bun run bendcheck src/main.bend` must print `ALL PROOFS CHECK`. Then run `--verdict` once.
3. Sweeps (AGENTS 2.1.3), the WASM tests for the extended subset (`src/milestones.ts`, 3.9.1.3.4),
   then `bun run selfhost` to build `src/main.wasm` again (3.8.7).

## 6. Plans for the large proofs

### `R.walk.spec` (`routines/walk*.bend`)

The fill, once the cases exist: `wk.walk_top(extra, x, st, L, rs, fs, chs, tc, tt, ca, xs, hs, hw,
<proof of wk.Rec for tt>)`.

1. The cases Lam (about 700 lines), Mat (about 1,200), App (about 1,800) and Prj (4,000 or more).
   Port 9b26ed3's `walk_lam`/`walk_mat`/`walk_app`/`walk_prj` to the registers inside the
   function. Use `wk.loop_step`, `wk.fin` and `wk.IH`; `wk.pot` pays for the extra cells. Copy the
   form of `wk.walk_tup`, `wk.walk_efq` and `wk.walk_set4`.
   - The general path of Prj uses `R.unpack.spec` with `st = cst`, `sv = cregs`, `s = 6`, outs
     `[8, 9, 11, 12]` and `in_func = True`.
   - The fast paths of Prj (con, nat, word) loop over Mat chains, so recurse on size (fuel). They
     copy the header from field 0, so they may need a more general `R.h.arg`.
2. The dispatcher `wk.walk_go`: recurse on fuel `n` with `size(sub) ≤ n`. Each case gets
   `ih = s => h => walk_go(k, s, ...)`. The cases must be defs, because a function premise can be
   used only once. Put it, and the law fill, in a file that imports both case files.
3. Budget: check the measure `|L| + 2·size(sub) + pot(cells, ca) ≤ 2 + N` in `wk.Rec` against
   the fast paths of Prj.

### `R.copy.spec` (`routines/copy.bend`)

The fill: `cp.copy_spec_of(extra, ..., hs, hc, he, hb, hfv => hv => <slow lemma>)`. The slow
lemma runs `cp.fn_body(Mc.Fn.copy_slow())` on `cp.with_regs(st, [c, ce, cl, 0, …])` (14
registers), with the budget `R.Copy.budget` and the post `cp.FPost`.

1. Var root (fv ≠ 0): if `F2 < clen`, run `nth_in(12, 13)` inside the frame, then inc (post via
   `cp.tot_inc_in` + `cp.fpost_local`). Else make a poison cell inside the frame
   (`cp.wp_make_room`).
2. Any other root: the build loop. Port the old invariant from 9b26ed3 (`cp.Env`, `cp.Frame`,
   `cp.FrameOK`, `cp.StackOK`, `cp.Inv`, `step_finish/share/local/poison/push/todo`,
   `while_loop`, `copy_init`, `copy_exit`, `copy_assemble`) to 4-field cells (todo bits
   8192/16384 in fields 2 and 3), the callee frame's registers, and make with field 1 = cs
   directly. Exit: set 3 = f2(g10), release 10, then `cp.FPost`.

### `Mv.mv.ret.tupa` (`moves/ret.bend`)

Done: the 47 old tupa defs are removed. The law's skeleton checks (`enter_noij`, set x, pop). The
helpers check: `rt.tp.w1/w2` (copies of the two `when`s of `M.ret.tup`), `rt.tot_when`,
`rt.tp.next` (the shared end), `rt.tp.skip`, `rt.tp.node(_held)`, `rt.tp.mk_goal/mk_node`, and
`rt.sp.*` (copied from sem_prims). The hole's goal is
`Tot.with(funcs, M.do([set t4 0, rt.tp.w1(), rt.tp.w2()]), s5, …)`. To see it, run
`bun run synth goals src/Compiler/Machine/moves/ret.bend Mv.mv.ret.tupa`.

1. `rt.tp.fallback`: `R.make.spec` with the header computation. Port `he_h`/`ehdr` from the old
   `rt.tupa.after_pop` (`git show 9b26ed3:src/Compiler/Machine/moves/ret.bend`). Then
   `R.h.node` with `rt.tp.mk_node`, set focus, and `rt.tp.next`.
2. Show that the fallback's hypotheses stay true when t1, t2, t3, p and k are set.
3. The hole: t4 := 0, then `rt.tot_bind` over `w1`, with `rt.tot_when` on `q==1 && tag==lab`.
4. Switch: case on `to_nat(t3)` over `br_table.target(12, t3-2, 0)` (copy
   `st.br_table_target_hit` from sem_tree). The nop arms and the default go to the fallback.
5. The packing arms, in this order: wnil/zero (image constants, `Hp.h.static_root`), u32/succ
   (make), wcon (byte cache `27+k`, or make), con (needs a new node lemma; model:
   `in.con_node_ok`). Each arm ends with `rt.tp.skip` + `rt.tp.next`. Copy `cl.node_word` and
   `cl.node_nat` from call.bend.

### `moves/call.bend`

1. Mat (`ret.app.mat`, `ret.fun.mat`): the Mat cell keeps h and m in an aux cell. Write an aux
   version of `cl.kid_held_rc` (on `Hp.view.aux`). Then rewrite `cl.tm_mat_info`,
   `cl.tm_lab_info` (`V.build` takes `r3p`, `V.leaf.ok` takes `Fd3`) and `cl.redex_mat_*`.
2. Prj (`ret.app.prj`, `ret.fun.prj`): `M.redex` Prj calls `FN.unpack_pair`, so use
   `R.unpack.spec`.
3. Sections 7a–9c (`mv.ev.ref`, `ret.app.call`, `ret.fun.call`): change `Lg.Tot` to
   `Lg.Tot.with(funcs, …)`. Replace `M.walk` with the `FN.walk` call (`R.walk.spec`). Raise the
   cap from 214748364 to 268435456; use a general bound `B < 2^32-1`, because the literal made the
   checker run out of memory. Change tags `< 19` to `< 25`, `R.Alloc.*` to `R.Make.st`, and
   `Wa.Wasm.Op.*` to `Cr.Cir.Op.*`. `cl.call_waits_run` and `cl.tm_ref_f2` are not ported yet
   and make the checker run out of memory.
4. The `M.prim1`/`M.prim2` fast paths in the 2 call laws need new proofs.
5. `cg_dispatch` cannot be reached: derive t1 == 0 from `Hp.V.ref.prim` of the head cell
   (`(f3>>8)&8191 == 0`).

### sem_vm Section 4

Done (section 4.0): `CgIncOk`/`IncPost`/`VmIncLaw` + `vm.inc.cg_ok`, `CgReleaseOk` +
`vm.release.cg_ok`, and `CgMakeOk`/`CgMake4Ok` (post `Make4Post`, at the end of the file). Also done: the renaming transfer `vm.rr_exec` (4.1), the generic lift
`vm.cg_lift`, `vm.cg_post0`, and `vm.make_inv_exec` (4.5). The lifted laws take the VM laws as
premise types (`VmIncLaw`, …), and the top level gives them.

1. Adapters from the `Cg*Ok` form to sem_expr's CgH form (`IncSS` is in sem_expr.bend, before
   `law se.op.var`). Missing: `Hp.V.Held` ↔ `SS.V.held.at && V.in`, `ImgOK.agree` on the real
   cells, and `RefMetaOk` threading.
2. Add the `Stmt.call` case to `vm.rr_exec` (dec, copy, one and walk run as calls). If strip
   commutation fails when a Ref cell with meta is freed (release keeps f3), restate `StripCell` so
   that it also masks f3 of FREE cells.
3. Then `CgDecOk` (sem_expr needs it first), copy, one, nth, out (in_func=False), walk,
   push/pop/swap.
4. For sem_expr: a conversion between `Hp.V.Held` on the stripped state and `SS.V.held.at` on
   the real state, and `ImgOK.agree` on the real cells. Carry `hb` (`len rs ≤ 64`) to the top.
5. Part B: lift `Mach.round` (`round.sim`) through `StripState` step by step. The dispatch
   branch (t1 ≠ 0) goes through `SS.DispatchOk`/`FuncOk`. `cg.round.*` needs it.

## 7. Orchestration (2026-12-17 session; updated at each event)

- **Checks need WSL.** On Windows, Git Bash loses the drive letter in import paths (`LOADFAIL: no such
  file /Users/...`). Run every tool inside WSL: `wsl -e bash -lc 'cd /mnt/c/Users/mathe/source/repos/bend-bootstrap && bun run chkdefs ...'`.
  WSL has 15 GB: a whole-file `chkdefs` of `sem_image.bend` was OOM-killed (11 GB) while other checks ran.
  Serialize heavy checks with `flock /tmp/bend-bk.lock`.
- **Commits.** A loop commits `src/` every 5 minutes as `WIP: auto-checkpoint (unchecked ...)`. Those commits
  are NOT checked. A commit without "auto-checkpoint" was checked with `chkdefs`.
- **Agents and the files they own** (one owner per file; no agent commits):

| Agent | Model | Files | Goal |
|---|---|---|---|
| unpack | DeepSeek flash (opencode) | `routines/unpack.bend` | `up.ret_regs`, then `unpack.spec` |
| ret | DeepSeek flash | `moves/ret.bend` | `rt.tp.bt_split`, then `Mv.mv.ret.tupa` |
| semvm | DeepSeek flash | `Codegen/sem_vm.bend`, `sem_bridge.bend` | `CgDecOk` (with `DecSSB` in sem_bridge), then copy/one/nth/out/walk/push/pop/swap, then Part B |
| semloop2 | DeepSeek flash | `Codegen/sem_loop.bend`, `runs_as_eval.bend`, `Codegen/proof.bend` | `qmask(pack_info ..) == qm` lemma; alias `CgMeta/CgExtra/CgTrie/CgCells` to `sl.*`; fill `cg.dispatch.ok` from `sl.dispatch.ok`, restated to take the per-def premise |
| semimage | DeepSeek flash | `Codegen/sem_image.bend` | `cg.input.spec`, `cg.input.mem` |
| o_walk_measure | Opus | `routines/walk.bend`, `walk_prj.bend`, `walk_go.bend` (new), `Walk.budget`/`walk.spec` in `routines/spec.bend` | measure fix, Prj, dispatcher, `R.walk.spec` fill |
| o_walk_cases | Opus | `routines/walk_cases.bend`, `walk_app.bend` | Mat, App (Lam is proven) |
| o_copy | Opus | `routines/copy.bend`, `copy_slow.bend` | `R.copy.spec` |
| o_call | Opus | `moves/call.bend` | the 7 open laws |
| o_semexpr | Opus | `Codegen/sem_expr.bend` | `se.op.*`, main theorem |

- **Proven this session (checked):** `wc.walk_lam` (walk Lam case, `walk_cases.bend`). `sem_vm.bend` gained the
  inc adapter (`sem_bridge.bend`, `IncSSB`) and the `Stmt.call` case of `vm.rr_exec` (agent report: fail=0).
- **sem_loop.bend (checked: chkdefs ok=109 fail=0, no `?TODO`):** `sl.dispatch.ok` proves `SS.DispatchOk(I.Cx.of(ds, k, first),
  sl.meta(ds), sl.extra(ds), sl.cg(ds))` from a premise `hreqs` (each committed def's `SS.FuncOk`). Do NOT compare
  `sl.meta` with `CgMeta` by definitional equality: the kernel then evaluates `Mc.Img.prims` (over 60 s, 12 GB, WSL crash).
- **sem_vm restated `StripCell`:** it now also masks f3 of FREE cells. `CgReleaseOk`/`ReleasePost` use
  `StripState(R.Release.st(...))`; `CgMakeOk`/`CgMake4Ok` and `strip_cell_non_ref` take a new not-FREE premise. This
  breaks `si.cell_pair.same.strip` in `sem_image.bend` (it must pass the not-FREE proof: image cells are not FREE).
- **Open finding:** the walk measure `|L| + 2·size(sub) + pot ≤ 2 + N` in `wk.Rec` may be too weak for Prj:
  `R.unpack.spec` needs a budget of `3 + |L|` (short by 1), and the IH after unpack+make is short by 2 to 4 cells.
  `Walk.budget` is `2·size` in 9b26ed3 too; the old Prj unpacked inline. o_walk_measure checks and fixes it.
- **sem_expr warning:** a DeepSeek edit removed many defs (`se.out.*`, `se.ao.*`, ...). If they are lost, restore
  them from `git show e377617:src/Compiler/Codegen/sem_expr.bend`.
- **Line endings:** agents' edits turned some files to CRLF; git stores LF (`.gitattributes`), so this is harmless.

### 7.1 Stop state (all agents stopped at 10:30; usage limit)

All Opus and DeepSeek agents are stopped, and their opencode sessions are deleted. The last commit holds every
file as the agents left it (NOT checked as a whole; run `chkdefs` on each changed file first).

- **opencode pitfall:** killing an `opencode run` client does NOT stop its session. The session keeps running in the
  background server and keeps editing files. Delete it: `opencode session list`, then `opencode session delete <id>`.
- **Walk measure: restated (checks in walk.bend).** `wk.pot` now reads the term of the first argument, not the cells:
  `wk.pot(ys)`; `pot_tm(Tup{_, a, _}) = pot_fst(a)`; `pot_fst(Lab) = 2`; `pot_fst(Tup{_, b, _}) = 1` if b is a Lab;
  else 0. `wk.Rec`'s `hn` keeps its form: `|L| + 2·size(sub) + wk.pot(ys) <= 2 + N`. `Walk.budget` and `walk.spec`
  did NOT change, so the callers and F are untouched. `wk.pot_le2(ys)` replaces `wk.pot_le2(m, ca)`.
- **walk_cases.bend: Lam and Mat proven** (Opus report: `chkdefs '^wc\.'` ok=42 fail=0, no `?TODO`), on the new
  measure. `dec_fn` is unused in Mat but kept, because `walk_go.bend` passes it.
- **walk_app.bend:** started by DeepSeek (about ok=84 fail=3 at 10:20). Port it to the new measure: the new argument
  list is `Con{AM.local(e, q, v), ys}`, so `1 + pot(new) <= 2·size(Var) + pot(ys)`. It probably needs `hb` for `M.inc(6n)`.
- **walk_prj.bend / walk_go.bend:** o_walk_measure was writing the Prj general path when it stopped. `walk_go.bend`
  holds the dispatcher with `?TODO`s for the unfinished cases.
- **sem_vm CgDecOk (DeepSeek, 3 approaches):** the call-body commutation approach is the right one. The helpers
  `vm.strip_call_done_empty`, `vm.dec.rn`, `vm.fc_get`, `vm.dec_get` check. Still needed: a guarded-f3 evaluation
  lemma (mask bit set => tag is not Ref/FREE, via `I.img.table`/`Tbl.mask`) and a loop invariant for
  `free_cascade`'s `while`.
- **sem_image:** `si.cell_pair.same.strip` must pass the new not-FREE premise to `VM.vm.strip_cell_non_ref`.
- **sem_expr, copy, call:** the Opus agents stopped while editing them (sem_expr was changing a law statement to
  add `ctx_ok_frame`). Check each against `git show 3501539:<path>` and keep the better one.
- **cg.dispatch.ok:** not started. Plan: add `qmask(pack_info ..) == qm` to `Codegen/proof.bend`, alias
  `CgMeta/CgExtra/CgTrie/CgCells` to `sl.*`, then fill it from `sl.dispatch.ok`, restated to take the per-def premise.
- **DeepSeek vs Opus:** DeepSeek did the mechanical work (Lam, sem_loop, the strip restatement) but stopped at each hard
  decision. Opus closed Mat and fixed the measure in under 30 minutes. Use Opus for the hard laws.
