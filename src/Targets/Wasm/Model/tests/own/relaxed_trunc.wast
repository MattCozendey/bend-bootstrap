;; Relaxed truncation
;; ==================
;;
;; Tests of kind b (bend2 skill): the Bend version of WASM against the spec,
;; for i32x4.relaxed_trunc_f32x4_s, _f32x4_u, _f64x2_s_zero and
;; _f64x2_u_zero, which no official test of the pinned commit asserts. Each
;; lane is a number whose truncation is in the result's range, where the
;; spec fixes the result (spec 4.3.6: relaxed_trunc); a NaN, a lane out of
;; range, or a zero (neither normal nor subnormal) is left open, so no lane
;; here is one. A law cannot state them: we know of no Lean or Bend version
;; of the spec. Each expected result is the spec's (convert.ts).

(module
  (func (export "f32x4_s") (param v128) (result v128) (i32x4.relaxed_trunc_f32x4_s (local.get 0)))
  (func (export "f32x4_u") (param v128) (result v128) (i32x4.relaxed_trunc_f32x4_u (local.get 0)))
  (func (export "f64x2_s_zero") (param v128) (result v128) (i32x4.relaxed_trunc_f64x2_s_zero (local.get 0)))
  (func (export "f64x2_u_zero") (param v128) (result v128) (i32x4.relaxed_trunc_f64x2_u_zero (local.get 0)))
)

;; Fractions truncate toward 0; the bounds are the largest f32 below 2^31
;; and -2^31 (signed), and the largest f32 below 2^32 (unsigned).
(assert_return (invoke "f32x4_s" (v128.const f32x4 1.5 -1.5 2147483520.0 -2147483648.0))
  (v128.const i32x4 1 -1 2147483520 -2147483648))
(assert_return (invoke "f32x4_s" (v128.const f32x4 0.9 -0.9 100.99 -7.5))
  (v128.const i32x4 0 0 100 -7))
(assert_return (invoke "f32x4_u" (v128.const f32x4 1.9 4294967040.0 0.5 65536.75))
  (v128.const i32x4 1 4294967040 0 65536))

;; Of f64x2, the two high lanes of the result are 0; the bounds are just
;; inside 2^31 and -2^31 - 1 (signed), and 2^32 (unsigned).
(assert_return (invoke "f64x2_s_zero" (v128.const f64x2 2147483647.9 -2147483648.9))
  (v128.const i32x4 2147483647 -2147483648 0 0))
(assert_return (invoke "f64x2_s_zero" (v128.const f64x2 -1.5 0.25))
  (v128.const i32x4 -1 0 0 0))
(assert_return (invoke "f64x2_u_zero" (v128.const f64x2 4294967295.9 1.5))
  (v128.const i32x4 4294967295 1 0 0))
(assert_return (invoke "f64x2_u_zero" (v128.const f64x2 0.75 1e9))
  (v128.const i32x4 0 1000000000 0 0))
