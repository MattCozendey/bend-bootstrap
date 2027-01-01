import Shared.DataForm

-- Made by src/Shared/scripts/Defs.lean from the `bend -o` output of src/main.bend (src/Joining/generate.ts).
-- Do not edit it.

open Quan Term

set_option maxRecDepth 100000

def «compileVersion.Compiler_2f_Build_2f_impl_3a_Bytes.are__few» : Def :=
  ⟨"Compiler_2f_Build_2f_impl_3a_Bytes.are__few",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Bytes.few.go") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) (Term.Var 0)))),
    false⟩

def «compileVersion.Compiler_2f_Build_2f_impl_3a_Bytes.few.go» : Def :=
  ⟨"Compiler_2f_Build_2f_impl_3a_Bytes.few.go",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q2 (Term.Ref "U32") (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Bytes.few.go") (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__lt") (Term.Var 0)) (Term.Ref "U32.lit67108863"))) (Term.App Quan.Q1 (Term.Ref "U32.inc") (Term.Var 0)))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) Term.Efq) Term.Efq))) Term.Efq))))) (Term.Mat "Nil" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))),
    false⟩

def «compileVersion.Targets_2f_Wasm_2f_Build_2f_impl_3a_Book.build» : Def :=
  ⟨"Targets_2f_Wasm_2f_Build_2f_impl_3a_Book.build",
    (Term.All Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Object_2f_impl_3a_Obj") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_shared_2f_build_3a_Book.build.qvvvvv_2") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «compileVersion.Targets_2f_Wasm_2f_Build_2f_impl_3a_Bytes.build» : Def :=
  ⟨"Targets_2f_Wasm_2f_Build_2f_impl_3a_Bytes.build",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_shared_2f_build_3a_Bytes.build.qvvvvvvv_1") (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Build_2f_impl_3a_Own") (Term.Lab "()"))) (Term.Var 1)) (Term.Var 0)))),
    false⟩

def «compileVersion.Targets_2f_Wasm_2f_impl_3a_Compiler.compile» : Def :=
  ⟨"Targets_2f_Wasm_2f_impl_3a_Compiler.compile",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Bytes.build") (Term.Ref "Targets_2f_Wasm_2f_impl_3a_Compiler.fuel")) (Term.Var 0))),
    false⟩

def «compileVersion.Targets_2f_shared_2f_build_3a_Bytes.build.of.qvvvvvvv_1» : Def :=
  ⟨"Targets_2f_shared_2f_build_3a_Bytes.build.of.qvvvvvvv_1",
    (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Own") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Status.module") (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Own.runtime") (Term.Var 2))) (Term.Ref "Compiler_2f_Native_2f_impl_3a_Status.memory")))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Status.module") (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Own.runtime") (Term.Var 1))) (Term.Ref "Compiler_2f_Native_2f_impl_3a_Status.none")) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_shared_2f_build_3a_Book.build.qvvvvv_2") (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Own.runtime") (Term.Var 2))) (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq)))) Term.Efq) Term.Efq)))),
    false⟩

def «compileVersion.Targets_2f_shared_2f_build_3a_Bytes.build.qvvvvvvv_1» : Def :=
  ⟨"Targets_2f_shared_2f_build_3a_Bytes.build.qvvvvvvv_1",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Own") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_shared_2f_build_3a_Bytes.build.read.qvvvvvvv_1") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Bytes.are__few") (Term.Var 0)) (Term.Ref "U32.lit0"))) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «compileVersion.Targets_2f_shared_2f_build_3a_Bytes.build.read.qvvvvvvv_1» : Def :=
  ⟨"Targets_2f_shared_2f_build_3a_Bytes.build.read.qvvvvvvv_1",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Own") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Status.module") (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Own.runtime") (Term.Var 2))) (Term.Ref "Compiler_2f_Native_2f_impl_3a_Status.memory")))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Targets_2f_shared_2f_build_3a_Bytes.build.of.qvvvvvvv_1") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Book_2f_impl_3a_Book.read") (Term.Var 0))))) Term.Efq) Term.Efq)))),
    false⟩

def «compileVersion.Targets_2f_Wasm_2f_impl_3a_Compiler.fuel» : String × Term :=
  ("Targets_2f_Wasm_2f_impl_3a_Compiler.fuel",
    (Term.Ref "Nat"))

def compileVersion : List Def :=
  [«compileVersion.Compiler_2f_Build_2f_impl_3a_Bytes.are__few»,
   «compileVersion.Compiler_2f_Build_2f_impl_3a_Bytes.few.go»,
   «compileVersion.Targets_2f_Wasm_2f_Build_2f_impl_3a_Book.build»,
   «compileVersion.Targets_2f_Wasm_2f_Build_2f_impl_3a_Bytes.build»,
   «compileVersion.Targets_2f_Wasm_2f_impl_3a_Compiler.compile»,
   «compileVersion.Targets_2f_shared_2f_build_3a_Bytes.build.of.qvvvvvvv_1»,
   «compileVersion.Targets_2f_shared_2f_build_3a_Bytes.build.qvvvvvvv_1»,
   «compileVersion.Targets_2f_shared_2f_build_3a_Bytes.build.read.qvvvvvvv_1»]
