# Human Disclaimer

Only human hands may touch this file. Any documentation or source code that references or implements capabilities herein stated must reference or implement said capabilities exactly as stated with no contradiction or even refinement. If any contradiction, refinement or ambiguity is found either during development or before, all work must be paused and a human must be notified so that they decide the way forward.

# Bend-in-Bend

A proven Bend2 compiler, written in proven Bend2.

# How?

1. Assume:

   1.1: "Bend2" to be the programming-and-proof language described in ./bend/bend2/bendtt.lean.

   1.2: "Bend2 program" to be a list of named definitions, each with its own type and body (see `Def` in the Lean file).

   1.3: "Evaluating a Bend2 program" to be inputting a list of bytes into its `main` definition with Bend2's `Eval` rules, and expecting either a list of bytes back or no result at all.

2. Then:
   2.1: Write a
