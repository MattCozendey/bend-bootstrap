# ALERT: THIS IS TENTATIVE. AGENTS.MD IS MORE ACCURATE FOR NOW. THIS DOC IS INCOMPLETE.

# Human Disclaimer

Only human hands may touch this file. Any documentation or source code that references or implements capabilities herein stated must reference or implement said capabilities exactly as stated with no contradiction or even refinement. If any contradiction, refinement or ambiguity is found either during development or before, all work must be paused and a human must be notified so that they decide the way forward.

# Bend-in-Bend

A proven Bend2 compiler, written in proven Bend2.

# How?

1. Assume:

   1.1: Lean's checker, compiler, its compiler's bundled C compiler and its runtime to be sound.

   1.2: "Bend2" to be the proven-sound-by-lean programming-and-proof language described in ./bend/bend2/bendtt.lean.

   1.3: "Evaluating a Bend2 program" to be: given a "Bend2 program" (A list of `Def`s[see the Lean file] that contains exactly one def whose name is `main`) + an input (a list of bytes encoded as a Bend2 `Term`[also see the Lean file]), stepwise rewrite `main` applied to the input using the rules defined in the Kernel's `Eval`, then return either an output in the form of bytes or return no output at all (`Eval` may run forever ot stop at something else).

   1.6: `--verdict` to be sufficient evidence that all proofs hold check when it says "ALL PROOFS CHECK" after evaluating a .bendtt text produced by `bend -o` which faithfully translates the meaning of a .bend file and its resolved imports.

   1.7: A WASM engine to follow the WASM spec.

2. Then:
   2.1: Write a
