;; Types
;; =====
;;
;; Tests of kind b (bend2 skill): the Bend version of WASM against the spec,
;; for the function types that the compiler's modules hold and that no
;; official test of the pinned commit runs inside the subset (AGENTS.md
;; 3.9.1.3.2): [4 -> 1], [1 -> 4], [0 -> 4] and [0 -> 5] as functions' types,
;; and [2 -> 5] and [5 -> 2] as blocks' types. A law cannot state them: we
;; know of no Lean or Bend version of the spec. Each expected result is the
;; spec's (convert.ts).

(module
  (type $t41 (func (param i32 i32 i32 i32) (result i32)))
  (type $t14 (func (param i32) (result i32 i32 i32 i32)))
  (type $t04 (func (result i32 i32 i32 i32)))
  (type $t05 (func (result i32 i32 i32 i32 i32)))
  (type $t25 (func (param i32 i32) (result i32 i32 i32 i32 i32)))
  (type $t52 (func (param i32 i32 i32 i32 i32) (result i32 i32)))

  ;; the parameters in order: a - b + c - d
  (func (export "mix") (type $t41)
    (i32.sub (i32.add (i32.sub (local.get 0) (local.get 1)) (local.get 2)) (local.get 3)))
  (func (export "spread") (type $t14)
    (local.get 0)
    (i32.add (local.get 0) (i32.const 1))
    (i32.add (local.get 0) (i32.const 2))
    (i32.add (local.get 0) (i32.const 3)))
  (func (export "four") (type $t04)
    (i32.const 1) (i32.const 2) (i32.const 3) (i32.const 4))
  (func (export "five") (type $t05)
    (i32.const 1) (i32.const 2) (i32.const 3) (i32.const 4) (i32.const 5))

  ;; a block of [2 -> 5] takes the two values under it, and gives five
  (func (export "widen") (type $t25)
    (local.get 0) (local.get 1)
    (block (type $t25)
      (i32.const 7) (i32.const 8) (i32.const 9)))
  ;; a block of [5 -> 2] takes five values, and gives two: 1 - 2 and 3 + 4 + 5
  (func (export "narrow") (result i32 i32) (local i32)
    (i32.const 1) (i32.const 2) (i32.const 3) (i32.const 4) (i32.const 5)
    (block (type $t52)
      (i32.add) (i32.add) (local.set 0) (i32.sub) (local.get 0)))
)

;; Each function takes its parameters in order and gives its results in
;; order, the first result first.
(assert_return (invoke "mix" (i32.const 10) (i32.const 3) (i32.const 5) (i32.const 1)) (i32.const 11))
(assert_return (invoke "spread" (i32.const 7)) (i32.const 7) (i32.const 8) (i32.const 9) (i32.const 10))
(assert_return (invoke "four") (i32.const 1) (i32.const 2) (i32.const 3) (i32.const 4))
(assert_return (invoke "five") (i32.const 1) (i32.const 2) (i32.const 3) (i32.const 4) (i32.const 5))

;; A block takes its parameters from the stack under it, and leaves its
;; results there.
(assert_return (invoke "widen" (i32.const 1) (i32.const 2))
  (i32.const 1) (i32.const 2) (i32.const 7) (i32.const 8) (i32.const 9))
(assert_return (invoke "narrow") (i32.const -1) (i32.const 12))
