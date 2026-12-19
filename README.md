# ALERT: THIS IS TENTATIVE. AGENTS.MD IS MORE ACCURATE FOR NOW. THIS DOC IS INCOMPLETE.
# Human Disclaimer

Only human hands may touch this file. Any documentation or source code that references or implements capabilities herein stated must reference or implement said capabilities exactly as stated with no contradiction or even refinement. If any contradiction, refinement or ambiguity is found either during development or before, all work must be paused and a human must be notified so that they decide the way forward.

# Bend-in-Bend

A proven Bend2 compiler, written in proven Bend2.

# How?

1. Assume:

   1.1: "Bend2" to be the programming-and-proof language described in ./bend/bend2/bendtt.lean.

   1.2: "Bend2 program" to be a list of `Def` structures (see `Def` in the Lean file) that contains exactly one def whose name is "main".

   1.3: "Evaluating a Bend2 program" to be inputting a list of bytes into its `main` definition with Bend2's `Eval` rules, and expecting either a list of bytes back or no result at all.

   1.4: Lean's checker, compiler (and its bundled C compiler) and runtime to be sound.

   1.5: `bend -o` to faithfully write a .bendtt text file that means what a .bend file (and its resolved import chain) semantically "says".

   1.6: The `--verdict` parameter to be sound. When it says "ALL PROOFS CHECK", they do.

   1.7: A WASM engine to follow the WASM spec.

2. Then:
   2.1: Write a
