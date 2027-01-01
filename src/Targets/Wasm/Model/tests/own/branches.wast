;; Branches
;; ========
;;
;; Tests of kind b (bend2 skill): the Bend version of WASM against the spec,
;; for forms of br, br_if and br_table that no official test of the pinned
;; commit runs (README 3.1). A law cannot state them: we know of no Lean or
;; Bend version of the spec. Each expected result is the spec's (convert.ts).

(module
  ;; i counts the runs of the loop's body; br 0 goes back to its start, br_if 1
  ;; leaves it once i reaches n
  (func (export "count") (param $n i32) (result i32)
    (local $i i32)
    (block
      (loop
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br_if 1 (i32.ge_u (local.get $i) (local.get $n)))
        (br 0)))
    (local.get $i))

  ;; br 1 and br 2 from the innermost of three blocks: each block that it
  ;; leaves skips its rest, which would set a bit of x
  (func (export "out1") (result i32)
    (local $x i32)
    (block
      (block
        (block
          (local.set $x (i32.const 1))
          (br 1))
        (local.set $x (i32.or (local.get $x) (i32.const 2))))
      (local.set $x (i32.or (local.get $x) (i32.const 4))))
    (local.get $x))
  (func (export "out2") (result i32)
    (local $x i32)
    (block
      (block
        (block
          (local.set $x (i32.const 1))
          (br 2))
        (local.set $x (i32.or (local.get $x) (i32.const 2))))
      (local.set $x (i32.or (local.get $x) (i32.const 4))))
    (local.get $x))

  ;; br 1 drops the values that its blocks pushed, and keeps the 7 under them
  (func (export "kept") (result i32)
    (i32.const 7)
    (block
      (block
        (i32.const 5)
        (i32.const 6)
        (br 1)))
    (i32.const 1)
    (i32.add))

  ;; br 1 to a block of a type index takes that block's results, the four
  ;; values on top, and skips the rest of the block
  (type $t04 (func (result i32 i32 i32 i32)))
  (func (export "out_typed") (result i32 i32 i32 i32)
    (block (type $t04)
      (block
        (i32.const 1) (i32.const 2) (i32.const 3) (i32.const 4)
        (br 1))
      (i32.const 5) (i32.const 6) (i32.const 7) (i32.const 8)))

  ;; br_table to the label of index i, or past them to the default 1: label 0
  ;; leaves the inner block, which then sets x to 2; label 1 leaves both
  (func (export "table") (param $i i32) (result i32)
    (local $x i32)
    (block
      (block
        (local.set $x (i32.const 1))
        (br_table 0 1 1 (local.get $i)))
      (local.set $x (i32.const 2)))
    (local.get $x))

  ;; br 1 in a loop's body leaves the block around the loop, and does not run
  ;; the loop again
  (func (export "out_of_loop") (result i32)
    (local $x i32)
    (block
      (loop
        (local.set $x (i32.add (local.get $x) (i32.const 1)))
        (br 1)))
    (local.get $x))

  ;; a loop that gives an i64: br 1 from the if in its body goes back to the
  ;; loop's start, and the end of the body leaves the loop with the value on top
  (func (export "loop_i64") (param $n i64) (result i64)
    (local $x i64)
    (loop (result i64)
      (if (i32.eqz (i64.eqz (local.get $n)))
        (then
          (local.set $x (i64.add (local.get $x) (local.get $n)))
          (local.set $n (i64.sub (local.get $n) (i64.const 1)))
          (br 1)))
      (local.get $x)))
)

;; br 0 in a loop goes back to the loop's start: its body runs exactly n times.
(assert_return (invoke "count" (i32.const 1)) (i32.const 1))
(assert_return (invoke "count" (i32.const 5)) (i32.const 5))
(assert_return (invoke "count" (i32.const 1000)) (i32.const 1000))

;; br k with k > 0 leaves k + 1 nested blocks at once, skips the rest of each,
;; and leaves the stack as it was.
(assert_return (invoke "out1") (i32.const 5))
(assert_return (invoke "out2") (i32.const 1))
(assert_return (invoke "kept") (i32.const 8))
(assert_return (invoke "out_of_loop") (i32.const 1))

;; br k with k > 0 to a block of a type index gives that block's results;
;; br_table with a label k > 0 leaves k + 1 blocks, by its index or by its
;; default.
(assert_return (invoke "out_typed") (i32.const 1) (i32.const 2) (i32.const 3) (i32.const 4))
(assert_return (invoke "table" (i32.const 0)) (i32.const 2))
(assert_return (invoke "table" (i32.const 1)) (i32.const 1))
(assert_return (invoke "table" (i32.const 2)) (i32.const 1))
(assert_return (invoke "table" (i32.const 9)) (i32.const 1))

;; br k with k > 0 to a loop of result i64 runs its body again, with no value;
;; the loop gives the value that its last run leaves: n + ... + 1.
(assert_return (invoke "loop_i64" (i64.const 0)) (i64.const 0))
(assert_return (invoke "loop_i64" (i64.const 1)) (i64.const 1))
(assert_return (invoke "loop_i64" (i64.const 5)) (i64.const 15))
