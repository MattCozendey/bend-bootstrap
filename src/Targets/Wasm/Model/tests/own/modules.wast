;; Modules
;; =======
;;
;; Tests of kind b (bend2 skill): the Bend version of WASM against the spec,
;; for the encodings of the numbers that a program decides in the modules
;; that the compiler writes (src/Compiler/Module/impl.bend and
;; src/Compiler/Object/impl.bend): the sizes of the sections of types,
;; functions, the table, its elements, the code and the names; how many
;; items the first five of them have; how many parameters a type has; the
;; size of a function and how many locals it has; and in its code, a local,
;; the offset of a load or of a store, and the type of an indirect call. The
;; compiler writes each one in its fewest bytes, so each may take each width
;; of an LEB128 of 32 bits. The official tests of the pinned commit run few
;; of these widths: the spec's reference encoder writes each size in 5
;; bytes, and their other numbers are small. A law cannot state them: we
;; know of no Lean or Bend version of the spec. Each expected result is the
;; spec's (convert.ts).
;;
;; Each module here has the sections of a module of the compiler, in its
;; order, and those numbers in k bytes, of which the last ones only pad, as
;; an LEB128 may (spec 5.2.2): the decoder reads such a number as one of that
;; width. The function of the direct call is in 4 bytes in each one, as the
;; linker writes it.
;;   (module
;;     (type (func (result i64)))
;;     (type (func (param i64) (result i64)))
;;     (table 4 funcref)
;;     (memory 1)
;;     (global (mut i64) (i64.const 42))
;;     (func (export "reg") (type 0) (global.get 0))
;;     ;; 2 (x + 1) + 42, by way of the memory and of the functions 2 and 3
;;     (func (export "run") (type 1) (local i64 i64)
;;       (local.set 1 (i64.add (local.get 0) (i64.const 1)))
;;       (i64.store offset=16 (i32.wrap_i64 (local.get 0)) (local.get 1))
;;       (local.tee 2 (i64.load offset=16 (i32.wrap_i64 (local.get 0))))
;;       (return_call_indirect (type 1) (i32.const 2)))
;;     (func (export "more") (type 1) (return_call 3 (i64.mul (local.get 0) (i64.const 2))))
;;     (func (type 1) (i64.add (local.get 0) (global.get 0)))
;;     (elem (i32.const 0) func 0 1 2 3))
;; and a section "name" that names the function 1.

;; Those numbers in 1 byte:
(module binary
  "\00\61\73\6d\01\00\00\00\01\0a\02\60\00\01\7e\60\01\7e\01\7e\03\05\04\00\01\01\01\04\04\01\70\00"
  "\04\05\03\01\00\01\06\06\01\7e\01\42\2a\0b\07\14\03\03\72\65\67\00\00\03\72\75\6e\00\01\04\6d\6f"
  "\72\65\00\02\09\0a\01\00\41\00\0b\04\00\01\02\03\0a\3c\04\04\00\23\00\0b\20\01\02\7e\20\00\42\01"
  "\7c\21\01\20\00\a7\20\01\37\03\10\20\00\a7\29\03\10\22\02\41\02\13\01\00\0b\0c\00\20\00\42\02\7e"
  "\12\83\80\80\00\0b\07\00\20\00\23\00\7c\0b\00\0d\04\6e\61\6d\65\01\06\01\01\03\72\75\6e")
(assert_return (invoke "reg") (i64.const 42))
(assert_return (invoke "run" (i64.const 5)) (i64.const 54))
(assert_return (invoke "more" (i64.const 5)) (i64.const 52))

;; Those numbers in 2 bytes:
(module binary
  "\00\61\73\6d\01\00\00\00\01\8d\00\82\00\60\80\00\01\7e\60\81\00\7e\01\7e\03\8a\00\84\00\80\00\81"
  "\00\81\00\81\00\04\85\00\01\70\00\84\00\05\03\01\00\01\06\06\01\7e\01\42\2a\0b\07\14\03\03\72\65"
  "\67\00\00\03\72\75\6e\00\01\04\6d\6f\72\65\00\02\09\8f\00\01\00\41\00\0b\84\00\80\00\81\00\82\00"
  "\83\00\0a\cd\00\84\00\84\00\00\23\00\0b\aa\00\01\82\00\7e\20\80\00\42\01\7c\21\81\00\20\80\00\a7"
  "\20\81\00\37\03\90\00\20\80\00\a7\29\03\90\00\22\82\00\41\02\13\81\00\00\0b\8d\00\00\20\80\00\42"
  "\02\7e\12\83\80\80\00\0b\88\00\00\20\80\00\23\00\7c\0b\00\8d\00\04\6e\61\6d\65\01\06\01\01\03\72"
  "\75\6e")
(assert_return (invoke "reg") (i64.const 42))
(assert_return (invoke "run" (i64.const 5)) (i64.const 54))
(assert_return (invoke "more" (i64.const 5)) (i64.const 52))

;; Those numbers in 3 bytes:
(module binary
  "\00\61\73\6d\01\00\00\00\01\90\80\00\82\80\00\60\80\80\00\01\7e\60\81\80\00\7e\01\7e\03\8f\80\00"
  "\84\80\00\80\80\00\81\80\00\81\80\00\81\80\00\04\86\80\00\01\70\00\84\80\00\05\03\01\00\01\06\06"
  "\01\7e\01\42\2a\0b\07\14\03\03\72\65\67\00\00\03\72\75\6e\00\01\04\6d\6f\72\65\00\02\09\94\80\00"
  "\01\00\41\00\0b\84\80\00\80\80\00\81\80\00\82\80\00\83\80\00\0a\de\80\00\84\80\00\84\80\00\00\23"
  "\00\0b\b4\80\00\01\82\80\00\7e\20\80\80\00\42\01\7c\21\81\80\00\20\80\80\00\a7\20\81\80\00\37\03"
  "\90\80\00\20\80\80\00\a7\29\03\90\80\00\22\82\80\00\41\02\13\81\80\00\00\0b\8e\80\00\00\20\80\80"
  "\00\42\02\7e\12\83\80\80\00\0b\89\80\00\00\20\80\80\00\23\00\7c\0b\00\8d\80\00\04\6e\61\6d\65\01"
  "\06\01\01\03\72\75\6e")
(assert_return (invoke "reg") (i64.const 42))
(assert_return (invoke "run" (i64.const 5)) (i64.const 54))
(assert_return (invoke "more" (i64.const 5)) (i64.const 52))

;; Those numbers in 4 bytes:
(module binary
  "\00\61\73\6d\01\00\00\00\01\93\80\80\00\82\80\80\00\60\80\80\80\00\01\7e\60\81\80\80\00\7e\01\7e"
  "\03\94\80\80\00\84\80\80\00\80\80\80\00\81\80\80\00\81\80\80\00\81\80\80\00\04\87\80\80\00\01\70"
  "\00\84\80\80\00\05\03\01\00\01\06\06\01\7e\01\42\2a\0b\07\14\03\03\72\65\67\00\00\03\72\75\6e\00"
  "\01\04\6d\6f\72\65\00\02\09\99\80\80\00\01\00\41\00\0b\84\80\80\00\80\80\80\00\81\80\80\00\82\80"
  "\80\00\83\80\80\00\0a\ef\80\80\00\84\80\80\00\84\80\80\00\00\23\00\0b\be\80\80\00\01\82\80\80\00"
  "\7e\20\80\80\80\00\42\01\7c\21\81\80\80\00\20\80\80\80\00\a7\20\81\80\80\00\37\03\90\80\80\00\20"
  "\80\80\80\00\a7\29\03\90\80\80\00\22\82\80\80\00\41\02\13\81\80\80\00\00\0b\8f\80\80\00\00\20\80"
  "\80\80\00\42\02\7e\12\83\80\80\00\0b\8a\80\80\00\00\20\80\80\80\00\23\00\7c\0b\00\8d\80\80\00\04"
  "\6e\61\6d\65\01\06\01\01\03\72\75\6e")
(assert_return (invoke "reg") (i64.const 42))
(assert_return (invoke "run" (i64.const 5)) (i64.const 54))
(assert_return (invoke "more" (i64.const 5)) (i64.const 52))

;; Those numbers in 5 bytes:
(module binary
  "\00\61\73\6d\01\00\00\00\01\96\80\80\80\00\82\80\80\80\00\60\80\80\80\80\00\01\7e\60\81\80\80\80"
  "\00\7e\01\7e\03\99\80\80\80\00\84\80\80\80\00\80\80\80\80\00\81\80\80\80\00\81\80\80\80\00\81\80"
  "\80\80\00\04\88\80\80\80\00\01\70\00\84\80\80\80\00\05\03\01\00\01\06\06\01\7e\01\42\2a\0b\07\14"
  "\03\03\72\65\67\00\00\03\72\75\6e\00\01\04\6d\6f\72\65\00\02\09\9e\80\80\80\00\01\00\41\00\0b\84"
  "\80\80\80\00\80\80\80\80\00\81\80\80\80\00\82\80\80\80\00\83\80\80\80\00\0a\80\81\80\80\00\84\80"
  "\80\80\00\84\80\80\80\00\00\23\00\0b\c8\80\80\80\00\01\82\80\80\80\00\7e\20\80\80\80\80\00\42\01"
  "\7c\21\81\80\80\80\00\20\80\80\80\80\00\a7\20\81\80\80\80\00\37\03\90\80\80\80\00\20\80\80\80\80"
  "\00\a7\29\03\90\80\80\80\00\22\82\80\80\80\00\41\02\13\81\80\80\80\00\00\0b\90\80\80\80\00\00\20"
  "\80\80\80\80\00\42\02\7e\12\83\80\80\00\0b\8b\80\80\80\00\00\20\80\80\80\80\00\23\00\7c\0b\00\8d"
  "\80\80\80\00\04\6e\61\6d\65\01\06\01\01\03\72\75\6e")
(assert_return (invoke "reg") (i64.const 42))
(assert_return (invoke "run" (i64.const 5)) (i64.const 54))
(assert_return (invoke "more" (i64.const 5)) (i64.const 52))
