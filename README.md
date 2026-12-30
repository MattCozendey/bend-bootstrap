# Human Disclaimer

Only human hands may touch this file. Any documentation or source code that references or implements capabilities herein stated must reference or implement said capabilities exactly as stated with no contradiction or even refinement. If any contradiction, refinement or ambiguity is found either during development or before, all work must be paused and a human must be notified so that they decide the way forward.

# Bend-in-Bend

A proven Bend2 compiler, written in proven Bend2.

# How?

1. Assume:

   1.1: Lean's checker, compiler, its compiler's bundled C compiler and its runtime to be sound.

   1.2: "Bend2" to be the proven-sound-by-lean programming-and-proof language described in ./bend/bend2/bendtt.lean.

   1.3: "Evaluating a Bend2 program" to be: given a "Bend2 program" (A list of `Def`s[see the Lean file] that contains exactly one def whose name is `main`) + an input (a list of bytes encoded as a Bend2 `Term`[also see the Lean file]), stepwise rewrite `main` applied to the input (`App Q1 (Ref "main") input`[see `App` in the Lean file]) using the rules defined in the Lean file's deterministic `Eval`[see `eval_det` in ./src/Shared/OneResult.lean]. If it stops at a list of bytes (same shape as the input) return it; if not, return nothing at all. For a session (an input + a finite list of host response bytes), each turn stops at a list of bytes (end, returning the trace of requests + final bytes) or `Do{req, k}` (emit `req`; if a response `r` remains, continue with `App Q1 k r`, else yield the trace so far); if not, return nothing at all.

   1.4: `bend -o` to faithfully translate the meaning of a .bend file + its resolved imports into a .bendtt text when `bend -o` doesn't print "BendTT: out of scope". See 5.1.

   1.5: `KERNEL=1 FRESH=1 bun tools/verdict.ts` printing "VERDICT: ALL PROOFS CHECK" to imply the Lean file's `Book.check` accepting the .bendtt text of ./src/main.bend[see `checkAll_shards` in ./src/Shared/Check.lean], which implies that all proofs in that .bendtt text hold. See 5.1 and 5.4.

   1.6: Each target's interpreter[see 3] to match the target's spec on every program not rejected as `unsupported`, for every choice the spec leaves open; the machine running our binary to follow that same spec; and the program running our binary to call our binary as the target's interpreter does.

2. Then:
   2.1: Write a Bend2 interpreter using Lean and prove that, given enough steps, it evaluates a Bend2 program as stated in 1.3 so that our compiler, itself a Bend2 program, can compile itself without trusting the TypeScript compiler beyond `bend -o`. **DONE**

   2.2: Write `Eval` using Bend2 and prove that, on terms written as Bend2 values, it rewrites as the Lean file's `Eval` does, step for step, so that our compiler's laws, written in Bend2, can use it in place of the Lean file's `Eval`. **DONE**

   2.3: Write a Bend2 program writer using Lean + a Bend2 program reader using Bend2 and prove that the reader gets back exactly what the writer wrote, minus the defs `main` can never reach, and that no two programs are read back the same, so that our compiler, itself a Bend2 program, can take itself as input without parsing .bendtt text. **DONE**

   2.4: Write each target's interpreter using Bend2 as stated in 1.6 so that a compiled Bend2 program can be proven, in Bend2, to match the Bend2 program's evaluation as stated in 1.3. **DONE**

   2.5: Write a Bend2 compiler using Bend2 and prove, in Bend2, for each target[see 3], every Bend2 program, accepted by the Lean file's checker or not, and every input (and session responses) + every choice the target's spec lets the machine make, that the compiled program: never returns a result (bytes, or a session trace) other than what the Bend2 program's evaluation[see 1.3] returns; returns what the evaluation returns, or runs out of memory or call stack, or has its program refused; returns it with enough memory + call stack and its program accepted; and is never rejected as `unsupported`. Then have 2.1's interpreter run our compiler on its own program, only once, and prove that the binary it writes follows those same laws, so that this binary becomes our compiler on that target, trusted without the interpreter. From then on, have the trusted binary compile each new version of our compiler, have the result compile that same version again, and prove that the binary this gives follows those same laws, so that it becomes the next trusted binary. **DONE**

3. Targets:
   3.1: WASM: the WASM 3.0 spec, interpreted by ./src/Targets/Wasm/Model/impl.bend[reviewed + tested against the spec's official tests + our own, whose expected results the spec's reference interpreter gives], for every memory + call stack + module + NaN + relaxed SIMD choice of the engine, with enough memory + call stack as ./src/Session/impl.bend's `Session.need` (a program is a session with no responses) + ./src/Program/impl.bend's `Program.frames` state, self-hosted as ./bin/seed.wasm. **DONE**

   3.2: SPIR-V: the SPIR-V 1.6 spec (revision 9) as Vulkan uses it, interpreted by ./src/Targets/Spirv/Model/impl.bend[reviewed + tested against Khronos' official tests + our own, whose expected results several drivers agree on], for every memory + number of lanes + order of lanes + time limit + NaN + small-float flush choice of the driver, with enough memory as ./src/Targets/Spirv/spec.bend's `Spirv.need` states, for programs and sessions alike, self-hosted as ./bin/seed.spirv.

   3.3: Pairs: any two targets of this list, pairs included, as one target: the first runs the program and gives pure calls to the second. For every choice that the two let their machines make + every choice of which calls are given + every way that the two reach each other's memory (never, between steps, always), with enough memory + call stack as the first one's states. The first pair is WASM + SPIR-V.

4. Always:
   4.1: The compiler may change in any way (new targets, optimizations, caches, incrementality, other representations) as long as 2.5 holds; only the laws' statements, each target's interpreter and each target's "enough" need my review.

   4.2: Each target's "enough" to depend only on the program, its input (and session responses) and the number of steps of its evaluation, never on the compiler.

5. Notes:
   5.1: My own parser is ./src/front.bend, written in Bend2, whose binary is ./bin/front.wasm. Does not mean we stop trusting or replace `bend -o`. We just start trusting my own parser too :). That it gives a .bend file its meaning is trusted, not proven. Proven[see `trusted_front` in ./src/Solver/Front.lean]: when ./bin/front.wasm gives a module instead of a message, that module is what 2.5's compiler gives for the book that my own parser made, minus defs that `main` can never reach. The defs that stay are all well typed and live[see `Book.WellTyped` and `Book.Live` in the Lean file] as a book of their own, and their names are all different. The defs left out are not checked: a module says nothing about a def or a law that `main` can never reach.

   5.2: A `main` of type `IO` is not a "Bend2 program" by itself[see 1.3]. My own parser turns it into one: a session that ignores its input, emits one `Do{req, k}` per effect, in order, where `req` names the effect and its arguments, continues with the host's response, and ends with the exit code (+ the message, if it dies) as its final bytes. What the host does for an effect is trusted, not proven. If the host's response is not valid for that effect, the session ends with exit code 1 and a message that names the effect. My own parser's replacement of Base's `IO` with these requests is trusted, not proven.

   5.3: My own parser replaces Base's `F32` operations that `bend -o` writes as opaque defs with defs written in Bend2. They follow IEEE 754 binary32, rounding to nearest, ties to even. Where IEEE 754 leaves the bits of a NaN open, they give 0x7fc00000. `bend -o` gives 0 for these operations, so 1.4 does not hold for a program that uses them. My own parser's replacement is trusted, not proven. A program that runs an operation of Base with no body in Bend2 and no such def is refused.

   5.4: My own solver is ./src/Solver/Program/main.bend, written in Bend2. Does not mean we stop trusting or replace the Lean file's `Book.check`. We just start trusting my own solver too :). `FRESH=1 bun tools/verdict.ts`, which asks only my solver, printing "SOLVER: ALL DEFS ARE FOUND" counts as 1.5 too, without `Book.check` running on that .bendtt text, when the solver that ran is the one of a .bendtt text of ./src/main.bend that holds the laws of my solver + our compiler[the run tests this], and that 1.5 or such a solver accepted before. Proven[see `chain` in ./src/Solver/Chain.lean]: a .bendtt text accepted this way has only well typed and live defs[see `Book.WellTyped` and `Book.Live` in the Lean file] with all names different, which implies that all its proofs hold. It does not imply that `Book.check` accepts it: 1.5 asks only the kernel, and `KERNEL=1 SOLVER=1` asks both. Trusted, not proven: that the run gives the solver that whole .bendtt text and reports its answers as they are, that ./bin/solver.wasm and ./.cache/verdict/accepted come from what 1.5 or a solver accepted, and that the binary at the start of the chain is the one that 2.5's interpreter would write.

   5.5: My own parser replaces Base's `Array.atomic` operations, which `bend -o` writes as opaque defs, with defs written in Bend2. An array has one owner, so on any number of threads each of them reads the old value, writes the new one, and returns the array with the old value. An index past the end wraps around, as in Base's `Array.get`. `bend -o` gives wrong results for these operations, so 1.4 does not hold for a program that uses them. My own parser's replacement is trusted, not proven.