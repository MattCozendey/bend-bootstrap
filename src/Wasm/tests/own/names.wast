;; Names
;; =====
;;
;; Tests of kind b (bend2 skill): the Bend version of WASM against the spec,
;; for the name section that the compiler writes after a module's other
;; sections (Wasm.encode.named of src/Compiler/Cir/impl.bend): a custom
;; section named name, of one subsection (id 1) that names each function.
;; Its size depends on the program's compiled defs, so it takes each width
;; that an LEB128 number of 32 bits can have, and no official test of the
;; pinned commit runs a module with a custom section. A law cannot state
;; them: we know of no Lean or Bend version of the spec. Each expected result
;; is the spec's (convert.ts).
;;
;; Each module is
;;   (module (func (export "f") (result i32) (i32.const n)))
;; with a name section that names its function f, of size 11, written in
;; n bytes.

(module binary
  "\00\61\73\6d\01\00\00\00\01\05\01\60\00\01\7f\03\02\01\00\07\05\01\01\66\00\00"
  "\0a\06\01\04\00\41\01\0b"
  "\00\0b\04\6e\61\6d\65\01\04\01\00\01\66")
(assert_return (invoke "f") (i32.const 1))

(module binary
  "\00\61\73\6d\01\00\00\00\01\05\01\60\00\01\7f\03\02\01\00\07\05\01\01\66\00\00"
  "\0a\06\01\04\00\41\02\0b"
  "\00\8b\00\04\6e\61\6d\65\01\04\01\00\01\66")
(assert_return (invoke "f") (i32.const 2))

(module binary
  "\00\61\73\6d\01\00\00\00\01\05\01\60\00\01\7f\03\02\01\00\07\05\01\01\66\00\00"
  "\0a\06\01\04\00\41\03\0b"
  "\00\8b\80\00\04\6e\61\6d\65\01\04\01\00\01\66")
(assert_return (invoke "f") (i32.const 3))

(module binary
  "\00\61\73\6d\01\00\00\00\01\05\01\60\00\01\7f\03\02\01\00\07\05\01\01\66\00\00"
  "\0a\06\01\04\00\41\04\0b"
  "\00\8b\80\80\00\04\6e\61\6d\65\01\04\01\00\01\66")
(assert_return (invoke "f") (i32.const 4))

(module binary
  "\00\61\73\6d\01\00\00\00\01\05\01\60\00\01\7f\03\02\01\00\07\05\01\01\66\00\00"
  "\0a\06\01\04\00\41\05\0b"
  "\00\8b\80\80\80\00\04\6e\61\6d\65\01\04\01\00\01\66")
(assert_return (invoke "f") (i32.const 5))
