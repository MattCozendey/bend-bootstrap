# Handoff: the solver replaces the front end's own checker

Branch `feature/own-parser`. This is **partial work: 72 programs that worked before are refused now.**
`src/front.wasm` is still the old build. **Start at step 1 below.**

## What the user decided

- No second checker. "Its only the solver." Report what the swap does to speed.
- Question 1 = B: types that the emitter needs come from the solver. No typing code in the front end.
- Question 2 = A: every type that the source wrote goes into the book, and the solver judges it. Books no longer match
  `bend -o` byte for byte, so the front-end test must compare meaning.
- I told the user I will show them the change to `src/Front/tests/run.ts` before I make it. Not done yet.
- No question is open. The next number is 3.

## Done (compiles with the old front end)

- `src/Front/Check/` is deleted. Old code: `git show 27eb154c:src/Front/Check/impl.bend`.
- `src/front.bend`: `M` and `B` both ask the solver, and a refusal names the def.
- In `src/Front/Term/impl.bend`, `Ann` = a type the source wrote; `At` = the type of the place, which nobody wrote.
- `src/Front/Emit/solve.bend` is a **draft: never compiled, not imported**. No proven code was changed.

## To do, in order (tests are below `bend/tests/`)

1. **4 lost.** `Job.bound` (`src/Front/Emit/impl.bend:765`) gives a λ's body no type. Pass the function type `f` from
   `Arm.job` (line 112) and wrap the body in `T.At{body, S.Fun.at(f, x)}`. Line 416 has the same gap.
   Tests: `import/word_lemmas proof/template_law proof/word_add_comm reg/rwt_carb_binders`
2. **12 lost.** `+p2 = {p : Nat}`, then `go(p2)`, goes out as `go({p : Nat})`, and the kernel sees no smaller argument.
   My proposal: write the type once in an erased `let`, and use the bare variable in the call.
   Tests: `compile/{array_swap_header,spin_machine,flat_ctor_args,array_large_literal,flat_record_suite,array_literal_gaps}`
   `run/{matrix_multiply_array,array_fill_fold,graph_bfs,list_string_lookups,string_algorithms,sieve_eratosthenes}`
3. **51 lost.** "an application past its head's known type": ask the solver, as in `f = make(t)`, then `f(x)`. Finish
   `solve.bend` with `Ch.Job.run(n, Ch.Job.infer{s, c, t})` (a probe showed that it works; call `So.St.freeze` before
   `So.St.begin`). Pass the store through the emitter's monad: `C(A) = St -> Ses -> Out<A>`.
   Tests: most of `io/*`, `run/fn_capture_owns`, `check/partial_self_call`, `compile/erasure_through_binder`
4. **4 lost.** "no model for a def with no body": the old code took a model from a template's instances (`Pick.first`,
   `Model.fit` in `27eb154c`).
   Tests: `check/safe_parameterized_unit proof/{template_inst_model,template_proof_involution,template_proof_nested}`
5. **1 lost.** `comptime/dead_arm_shared`. Not looked into.
6. **14 wrongly accepted.** Variable used too often: `comptime/dup_lone spec/comp_curried_lambda halt/contraction_growth`
   `io/reuse_across_effect check/{meet_charges_its_operands,erased_local_live_use,operator_chain_linear}`. Used before its
   body: `comptime/later_def check/{forward_reference,forward_reference_scope,assert_fill_scope}`. Others:
   `comptime/err_let_arg spec/comp_any_term check/quant_tag_conversion_001`. The old template limits (64 nested
   instances) are gone too; `comptime/err_grow` probably never ends.
7. Run all tests and our own `src` files, change `run.ts`, rebuild with `bun src/frontSelfhost.ts WORK`, run lint and type
   checks, and tell the user the speed. None of this has run on the new code, except Bend's tests with `B`.

## Speed so far (rough, not final)

Old, `src/front.bend`: `B` 3.3 s, `M` 10.9 s; the old check pass was about 0.4 s of it. All tests with `B`, summed: old
932 s, new 865 s, though the new `B` also runs the solver. Step 3 will add work.

## Build and test (WSL; the scripts are in a scratch folder that a cleanup can delete)

```bash
S=/mnt/c/Users/mathe/AppData/Local/Temp/claude/s/308893522785/scratchpad
bash $S/new.sh                           # builds /var/tmp/front-work/new.wasm
bash $S/refuse.sh new.wasm new           # all tests, about 70 s
bun /var/tmp/front-out/diff.ts old new   # compare with the old front end (its rows are saved)
bun /var/tmp/front-out/list.ts new       # each lost (LOST) or wrongly accepted (GAIN) file, without step 3's
```

"NO ANSWER" often means another file in the same group hung: run that file alone.
