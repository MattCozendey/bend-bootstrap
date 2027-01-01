;; Tail calls
;; ==========
;;
;; Tests of kind b (bend2 skill): the Bend version of WASM against the spec,
;; for return_call and return_call_indirect, with which the functions that the
;; compiler emits go on. The modules of the official tests of the pinned
;; commit that hold them import a function, so they are outside the subset
;; (README 3.1). A law cannot state them: we know of no Lean or Bend version
;; of the spec. Each expected result is the spec's (convert.ts).

(module
  (type $words (func (param i64 i64) (result i64)))
  (type $word (func (param i64) (result i64)))
  (table funcref (elem $sub $rev $half $even $odd))

  (func $sub (type $words) (i64.sub (local.get 0) (local.get 1)))
  ;; the arguments in the other order: b - a
  (func $rev (type $words) (return_call $sub (local.get 1) (local.get 0)))
  (func $half (type $word) (i64.shr_u (local.get 0) (i64.const 1)))
  ;; whether n is even or odd, each by the other one of n - 1
  (func $even (export "even") (type $word)
    (if (i64.eqz (local.get 0)) (then (return (i64.const 1))))
    (return_call $odd (i64.sub (local.get 0) (i64.const 1))))
  (func $odd (export "odd") (type $word)
    (if (i64.eqz (local.get 0)) (then (return (i64.const 0))))
    (return_call_indirect (type $word) (i64.sub (local.get 0) (i64.const 1)) (i32.const 3)))

  (func (export "rev") (type $words) (return_call $rev (local.get 0) (local.get 1)))
  ;; the function i of the table on two words, and on one
  (func (export "words") (param i32 i64 i64) (result i64)
    (return_call_indirect (type $words) (local.get 1) (local.get 2) (local.get 0)))
  (func (export "word") (param i32 i64) (result i64)
    (return_call_indirect (type $word) (local.get 1) (local.get 0)))
  ;; what is on the stack under the arguments goes, and the rest does not run
  (func (export "last") (param i64) (result i64)
    (i64.const 7)
    (i64.const 8)
    (block (return_call $half (local.get 0)))
    (unreachable))
  ;; the function that called goes on after the one that a tail call gave
  (func (export "after") (param i64) (result i64)
    (i64.add (call $rev (local.get 0) (i64.const 100)) (i64.const 1)))
)

;; The arguments are the values on top of the stack, in order, and the result
;; is that of the function called.
(assert_return (invoke "rev" (i64.const 10) (i64.const 3)) (i64.const -7))
(assert_return (invoke "last" (i64.const 9)) (i64.const 4))
(assert_return (invoke "after" (i64.const 30)) (i64.const 71))
(assert_return (invoke "words" (i32.const 0) (i64.const 10) (i64.const 3)) (i64.const 7))
(assert_return (invoke "words" (i32.const 1) (i64.const 10) (i64.const 3)) (i64.const -7))
(assert_return (invoke "word" (i32.const 2) (i64.const 9)) (i64.const 4))

;; A tail call leaves its function first, so any number of them in a row
;; takes the call stack of one.
(assert_return (invoke "even" (i64.const 0)) (i64.const 1))
(assert_return (invoke "odd" (i64.const 0)) (i64.const 0))
(assert_return (invoke "even" (i64.const 200)) (i64.const 1))
(assert_return (invoke "odd" (i64.const 200)) (i64.const 0))
(assert_return (invoke "word" (i32.const 4) (i64.const 201)) (i64.const 1))

;; An indirect one traps past the end of the table, and when the function has
;; another type.
(assert_trap (invoke "word" (i32.const 5) (i64.const 1)) "undefined element")
(assert_trap (invoke "word" (i32.const -1) (i64.const 1)) "undefined element")
(assert_trap (invoke "word" (i32.const 0) (i64.const 1)) "indirect call type mismatch")
(assert_trap (invoke "words" (i32.const 3) (i64.const 1) (i64.const 2)) "indirect call type mismatch")

;; The function called gives the results of the one that calls it.
(assert_invalid
  (module (func $f (result i32) (i32.const 1)) (func (result i64) (return_call $f)))
  "type mismatch")
(assert_invalid
  (module (func $f (param i64)) (func (return_call $f (i32.const 1))))
  "type mismatch")
