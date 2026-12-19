# ALERT: THIS IS TENTATIVE. AGENTS.MD IS MORE ACCURATE FOR NOW. THIS DOC IS INCOMPLETE.
# Human Disclaimer

Only human hands may touch this file. Any documentation or source code that references or implements capabilities herein stated must reference or implement said capabilities exactly as stated with no contradiction or even refinement. If any contradiction, refinement or ambiguity is found either during development or before, all work must be paused and a human must be notified so that they decide the way forward.

# Bend-in-Bend

A proven Bend2 compiler, written in proven Bend2.

## WebAssembly targets

The compiler emits the baseline i32 subset. The [fast target](src/Wasm/target.bend) also accepts 24 instructions for i64 integers and v128 SIMD on the operand stack. Addresses, locals, function signatures and block interfaces remain i32.

- Integer instructions include i64 constants, loads, stores, equality tests, addition, subtraction, bitwise operations, left and unsigned right shifts, unsigned extension from i32 and wrapping to i32.
- SIMD instructions include v128 constants, loads, stores, bitwise AND, OR and XOR, plus `i8x16.splat`, `i8x16.eq` and `i8x16.bitmask`. The subset has no scalar i128 or floating-point operations.

The [preservation theorem](src/Wasm/preserves.bend) proves that both targets give the same outcome for every supported baseline execution at the same fuel and memory growth decisions. The [wide instruction tests](src/Wasm/tests/wide.ts) compare the extended model with native Wasm and optionally the pinned reference interpreter.

# How?

1. Assume:

   1.1: "Bend2" to be the programming-and-proof language described in ./bend/bend2/bendtt.lean.

   1.2: "Bend2 program" to be a list of named definitions, each with its own type and body (see `Def` in the Lean file).

   1.3: "Evaluating a Bend2 program" to be inputting a list of bytes into its `main` definition with Bend2's `Eval` rules, and expecting either a list of bytes back or no result at all.

   1.4: Lean's checker, compiler (and its bundled C compiler) and runtime to be sound.

   1.5: `bend -o` to faithfully write a .bendtt text file that means what a .bend file (and its resolved import chain) semantically "says".

   1.6: The `--verdict` parameter to be sound. When it says "ALL PROOFS CHECK", they do.

   1.7: A WASM engine to follow the WASM spec.

2. Then:
   2.1: Write a
