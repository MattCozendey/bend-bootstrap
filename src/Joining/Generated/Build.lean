import Shared.DataForm

-- Made by src/Shared/scripts/Defs.lean from the `bend -o` output of src/main.bend (src/Joining/generate.ts).
-- Do not edit it.

open Quan Term

set_option maxRecDepth 100000

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Body.code» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Body.code",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Body") (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Rows") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Body" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Parts.bytes") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) Term.Efq))))))) Term.Efq)),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Bytes.section» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Bytes.section",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.bind") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Wasm_2f_shared_2f_decode_3a_Wasm.Section"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Bytes.sections") (Term.Var 1))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Wasm_2f_shared_2f_decode_3a_Wasm.sections.find") (Term.Var 0)) (Term.Var 1)))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Bytes.sections» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Bytes.sections",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Wasm_2f_shared_2f_decode_3a_Wasm.Section")))),
    (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Wasm_2f_shared_2f_decode_3a_Wasm.decode.sections") (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.length") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 0))) (Term.Var 0))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice")) (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice")) (Term.Typ (Term.Lab "Q2")))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm.refl", "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm.skip",
 "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm.swap", "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm.trans"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm.arms") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm.arms» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm.arms",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice")) (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice")) (Term.All Quan.Q1 (Term.Enu ["Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm.refl", "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm.skip",
 "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm.swap", "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm.trans"]) (Term.Typ (Term.Lab "Q2"))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm.refl" (Term.Sig Quan.Q1 (Term.Eql (Term.Var 1) (Term.Var 0) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice"))) (Term.Enu ["()"])) (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm.skip" (Term.Sig Quan.Q1 (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice"))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice"))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm") (Term.Var 3)) (Term.Var 2)) (Term.Enu ["()"]))))))) (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm.swap" (Term.Sig Quan.Q1 (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice") (Term.Sig Quan.Q1 (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice"))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()")))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice"))) (Term.Enu ["()"])))))) (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm.trans" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm") (Term.Var 2)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm") (Term.Var 1)) (Term.Var 2)) (Term.Enu ["()"])))) Term.Efq)))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Codes.section» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Codes.section",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Wasm_2f_shared_2f_decode_3a_Wasm.decode.done") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Wasm_2f_shared_2f_decode_3a_Wasm.decode.list.qvv_19") (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Var 0)))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Def.obj» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Def.obj",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known") (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Side") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj"))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Out.obj") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Known.out") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))) (Term.Lab "()"))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function"]) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function.arms") (Term.Var 0))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function.arms» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function.arms",
    (Term.All Quan.Q1 (Term.Enu ["Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function" (Term.Sig Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Functions.con» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Functions.con",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function")))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Functions.zip» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Functions.zip",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named")) (Term.All Quan.Q2 (Term.Ref "U32") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function")))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq))))) Term.Efq))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Let Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 3)) (Term.Var 0)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Functions.con") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named.home") (Term.Var 0)) (Term.Var 3))) (Term.Var 6)) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Functions.zip") (Term.Var 5)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.next") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Var 2))) (Term.App Quan.Q1 (Term.Ref "U32.inc") (Term.Var 1)))))) Term.Efq))) Term.Efq))))) Term.Efq))) (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Functions.con") (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Home.rt") (Term.Lab "()"))) (Term.Var 2)) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Functions.zip") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.Ref "U32.inc") (Term.Var 0))))) Term.Efq) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Known.replay» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Known.replay",
    (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known") (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Side") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice"))) (Term.All Quan.Q2 (Term.Ref "Book_2f_impl_3a_Def") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj")))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.map") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Flow_2f_impl_3a_Block"))) (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj")) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj.of") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Select_2f_impl_3a_Blocks.funs") (Term.Var 0))))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Side.replay") (Term.Var 2)) (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Scope.infos") (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Scope.of") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Def.names") (Term.Var 0))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known.ifaces") (Term.Var 3))))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Iface.info") (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q0 (Term.Ref "Compiler_2f_Names_2f_impl_3a_Trie.get") (Term.Ref "Compiler_2f_Build_2f_impl_3a_Iface")) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Def.name") (Term.Var 0))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known.ifaces") (Term.Var 3))))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Def.code") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known.found") (Term.Var 3))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known.sigs") (Term.Var 3))) (Term.Var 0)))))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Linked.functions» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Linked.functions",
    (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked") (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function"))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Slots.functions") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Linked.slots") (Term.Var 2))) (Term.Var 1)) (Term.Var 0)) (Term.Var 2))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Log.Perm» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Log.Perm",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice"))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice"))) (Term.Typ (Term.Lab "Q2")))),
    (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Ref "Unit") Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Ref "Empty"))))) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm") (Term.Var 1)) (Term.Var 0)) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Ref "Empty"))))) Term.Efq))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.book", "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.none"]) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.arms") (Term.Var 0))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.arms» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.arms",
    (Term.All Quan.Q1 (Term.Enu ["Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.book", "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.none"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.book" (Term.Sig Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known") (Term.Enu ["()"])) (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.none" (Term.Enu ["()"]) Term.Efq)),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.obj» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.obj",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made") (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Compiler_2f_Names_2f_impl_3a_Trie") (Term.Ref "Book_2f_impl_3a_Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj"))))),
    (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.book" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Compiler_2f_Native_2f_impl_3a_Home.def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Def.obj") (Term.Var 3)) (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q0 (Term.Ref "Compiler_2f_Names_2f_impl_3a_Trie.get") (Term.Ref "Book_2f_impl_3a_Def")) (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.own» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.own",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made") (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj") (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj"))),
    (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.book" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Runtime.with") (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Start.funs") (Term.Var 1)))) Term.Efq))) (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.none" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Status.runtime") (Term.Var 0)) (Term.Ref "Compiler_2f_Native_2f_impl_3a_Status.memory"))) Term.Efq) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Module.functions» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Module.functions",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function")))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Module.functions.of") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.drop") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 0)) (Form.nat 8)))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Module.functions.of» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Module.functions.of",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function")))),
    (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.bind") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.bind") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named"))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Bytes.section") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.section") (Term.Var 0))))) (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.bind") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.bind") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Bytes.section") (Term.Var 1)) (Form.nat 10))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Codes.section") (Term.Var 0))))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Functions.zip") (Term.Var 0)) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.full") (Term.Var 1)) (Term.Var 1))) (Term.Ref "U32.lit0"))))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.full» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.full",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.full.of") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.number") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")))) (Term.Var 1)) (Term.Var 0)))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.full.of» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.full.of",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.default") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.at") (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "U32.from__nat") (Term.Var 2)))) (Term.Var 1)))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 1))) Term.Efq) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.home» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.home",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home")),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.home.back") (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.reverse") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 0)))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.home.at» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.home.at",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home")) (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home"))))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Home.def") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Side.call") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.reverse") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 1)) (Term.Lab "()"))))))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Home.def") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Side.value") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.reverse") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 1)) (Term.Lab "()")))))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Home.def") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Side.tree") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.reverse") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 1)) (Term.Lab "()"))))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Home.rt") (Term.Lab "()")))) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.home.back» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.home.back",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home")),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Home.rt") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Let Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.to__u32") (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.home.at") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit58"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit61"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit126"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__ge") (Term.Var 0)) (Term.Ref "U32.lit48"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__le") (Term.Var 0)) (Term.Ref "U32.lit57")))) (Term.Var 1)) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.home.back") (Term.Var 2))))) Term.Efq))))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.number» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.number",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Let Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.to__u32") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.number.at") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__ge") (Term.Var 0)) (Term.Ref "U32.lit48"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__le") (Term.Var 0)) (Term.Ref "U32.lit57")))) (Term.Var 0)) (Term.Var 1)) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.number") (Term.Var 3)) (Term.Var 0)))))) Term.Efq))))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.number.at» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.number.at",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat")))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.sub") (Term.App Quan.Q1 (Term.Ref "U32.to__nat") (Term.Var 2))) (Form.nat 48))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Nat.mul") (Term.Var 1)) (Form.nat 10))))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))) Term.Efq) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named"]) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named.arms") (Term.Var 0))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named.arms» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named.arms",
    (Term.All Quan.Q1 (Term.Enu ["Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named" (Term.Sig Quan.Q1 (Term.Ref "U32") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named.home» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named.home",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home"))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.home") (Term.Var 0))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Home.rt") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named.read» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named.read",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.Ref "Wasm_2f_shared_2f_decode_3a_Wasm.Decoded") (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named")))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Wasm_2f_shared_2f_decode_3a_Wasm.decode.bind") (Term.Ref "U32")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named")) (Term.App Quan.Q1 (Term.Ref "Wasm_2f_shared_2f_decode_3a_Wasm.decode.u32") (Term.Var 0))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Wasm_2f_shared_2f_decode_3a_Wasm.decode.map") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named")) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) (Term.App Quan.Q1 (Term.Ref "Wasm_2f_shared_2f_decode_3a_Wasm.decode.bytes") (Term.Var 0))))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.at» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.at",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named")) (Term.All Quan.Q2 (Term.Ref "U32") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.at.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 3)) (Term.Var 0))) (Term.Var 2)) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.at") (Term.Var 2)) (Term.Var 1))))) Term.Efq))) Term.Efq))))) Term.Efq))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.at.if» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.at.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.full» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.full",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.full") (Term.Var 2)) (Term.Var 0)) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.full") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))) Term.Efq))))) Term.Efq))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.next» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.next",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named"))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.section» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.section",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named")))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.bind") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.Ref "Wasm_2f_shared_2f_decode_3a_Wasm.Decoded") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named"))) (Term.App Quan.Q1 (Term.Ref "Wasm_2f_shared_2f_decode_3a_Wasm.decode.bytes") (Term.Var 0))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.section.of") (Term.Var 0))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.section.if» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.section.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named"))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.bind") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named"))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Bytes.section") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Wasm_2f_shared_2f_decode_3a_Wasm.decode.done") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named"))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Wasm_2f_shared_2f_decode_3a_Wasm.decode.list.qvv_18") (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Var 0)))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.section.of» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.section.of",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Wasm_2f_shared_2f_decode_3a_Wasm.Decoded") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named")))),
    (Term.Prj (Term.Mat "Wasm_2f_shared_2f_decode_3a_Wasm.Decoded" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.section.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Name.is__eq") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Ref "U32.lit110")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Ref "U32.lit97")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Ref "U32.lit109")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Ref "U32.lit101")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))))) (Term.Var 0)) Term.Efq))))) Term.Efq)),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Opt.blocks» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Opt.blocks",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Opt") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Flow_2f_impl_3a_Block"))),
    (Term.Prj (Term.Mat "Compiler_2f_Drive_2f_impl_3a_Opt" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 1) Term.Efq))))) Term.Efq)),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Parts.are__made» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Parts.are__made",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part")) (Term.All Quan.Q0 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made") (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Compiler_2f_Names_2f_impl_3a_Trie") (Term.Ref "Book_2f_impl_3a_Def")) (Term.Typ (Term.Lab "Q2"))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Ref "Unit"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q2")) (Term.Lab "Q2")) (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.obj") (Term.Var 1)) (Term.Var 4)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj")))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Parts.are__made") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)))))) Term.Efq))) Term.Efq))))) Term.Efq))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Side.replay» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Side.replay",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Side") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice"))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Compiler_2f_Names_2f_impl_3a_Trie") (Term.Ref "Compiler_2f_Face_2f_impl_3a_Info")) (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Face_2f_impl_3a_Info") (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Code_2f_impl_3a_Def") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Flow_2f_impl_3a_Block")))))))),
    (Term.Prj (Term.Mat "Compiler_2f_Native_2f_impl_3a_Side.call" (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Blocks.replayed") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Def.calls") (Term.Var 0)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Drive_2f_impl_3a_Ctx") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Def.home") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Info.own") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))))) (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Drive_2f_impl_3a_Oracle.log") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Acts.of") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Face_2f_impl_3a_Def.size") (Term.Var 0)))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Opt.blocks") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Side.opt") (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Side.call") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))) (Term.Lab "()")))))))))) Term.Efq) (Term.Mat "Compiler_2f_Native_2f_impl_3a_Side.value" (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Blocks.replayed") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Def.values") (Term.Var 0)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Drive_2f_impl_3a_Ctx") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Val.home") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Info.own") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))))) (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Drive_2f_impl_3a_Oracle.log") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Acts.of") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Face_2f_impl_3a_Def.size") (Term.Var 0)))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Opt.blocks") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Side.opt") (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Side.value") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))) (Term.Lab "()")))))))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Opt.blocks") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Side.opt") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Var 4))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))) (Term.Lab "()")))))))))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Slot.function» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Slot.function",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot") (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Rows") (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function"))),
    (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.fn" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Body.code") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))))))) (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.empty" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Home.rt") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Body.code") (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Body.filler")) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Slots.are__of» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Slots.are__of",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot")) (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part")) (Term.Typ (Term.Lab "Q2")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q0 (Term.Ref "Unit")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.empty" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Slots.are__of") (Term.Var 1)) (Term.Var 0))) Term.Efq))) Term.Efq) (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.fn" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q2")) (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj")) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q2")) (Term.Lab "Q2")) (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.find") (Term.Var 1)) (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj")))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q2")) (Term.Lab "Q2")) (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.get") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Body")) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Obj.bodies") (Term.Var 1))) (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Body")))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Slots.are__of") (Term.Var 4)) (Term.Var 3))))))))) Term.Efq))) Term.Efq))))))) Term.Efq)))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Slots.functions» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Slots.functions",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot")) (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part")) (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function")))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Slot.function") (Term.Var 4)) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.rows") (Term.Var 4)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Slots.functions") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.book", "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.plain",
 "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.none"]) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.arms") (Term.Var 0))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.arms» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.arms",
    (Term.All Quan.Q1 (Term.Enu ["Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.book", "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.plain",
 "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.none"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.book" (Term.Enu ["()"]) (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.plain" (Term.Enu ["()"]) (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.none" (Term.Enu ["()"]) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.made» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.made",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made")))),
    (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.book" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.book") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known.of") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq) (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.plain" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.book") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known.of") (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq) (Term.Mat "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.none" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.none") (Term.Lab "()")))) Term.Efq) Term.Efq)))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Body.type» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Body.type",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Body") (Term.Ref "U32")),
    (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Body" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 2) Term.Efq))))))) Term.Efq)),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Digits.of» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Digits.of",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "U32"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Ref "U32.lit48") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Digits.next") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Digits.of") (Term.Var 0))) Term.Efq))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Home.is__eq» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Home.is__eq",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home") (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__eq") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Home.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Linked.slots» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Linked.slots",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot"))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.slots") (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked.parts") (Term.Var 0)))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Name.bytes» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Name.bytes",
    (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "U32")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_shared_2f_bytes_3a_Uleb.nat") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.length") (Term.Lab "Q2")) (Term.Ref "U32")) (Term.Var 1))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Home.length") (Term.Var 2)))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Home.name") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Name.short» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Name.short",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))))),
    (Term.Prj (Term.Mat "Compiler_2f_Native_2f_impl_3a_Home.def" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Let Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Digits.of") (Term.App Quan.Q1 (Term.Ref "U32.to__nat") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Num.fn") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Home.def") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_shared_2f_bytes_3a_Uleb.nat") (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.length") (Term.Lab "Q2")) (Term.Ref "U32")) (Term.Var 0))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Digits.put") (Term.Var 0)) (Term.Var 1)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Name.bytes") (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Home.def") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Digits.of") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Var 2)))) (Term.Var 0)))))))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Name.bytes") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Var 3))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Digits.of") (Term.Var 2))) (Term.Var 0))))))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Num.fn» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Num.fn",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked") (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "U32")))),
    (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Compiler_2f_Native_2f_impl_3a_Home.rt" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.from__nat") (Term.Var 0))) Term.Efq) (Term.Mat "Compiler_2f_Native_2f_impl_3a_Home.def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Fns.at") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Member.fns") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Homes.get") (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Member")) (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Home.def") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked.members") (Term.Var 3))))) (Term.Var 0))) Term.Efq))))) Term.Efq)))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Num.label» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Num.label",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "U32"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Label.number") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Names_2f_impl_3a_Name.hash") (Term.Var 0))) (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked.labels") (Term.Var 1))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Obj.uses» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Obj.uses",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.is__some") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Place")) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q0 (Term.Ref "Compiler_2f_Names_2f_impl_3a_Trie.get") (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Place")) (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Obj.labels") (Term.Var 1)))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part"]) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part.arms") (Term.Var 0))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part.arms» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part.arms",
    (Term.All Quan.Q1 (Term.Enu ["Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part" (Term.Sig Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home") (Term.Sig Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj") (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.are__new» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.are__new",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part")) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.is__some") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj")) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.find") (Term.Var 0)) (Term.Var 3))))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.are__new") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))))) Term.Efq))) Term.Efq))))) Term.Efq))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.edits» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.edits",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Edit"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Edit") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.edits") (Term.Var 0)) (Term.Lab "()")))) Term.Efq))) Term.Efq))))) Term.Efq))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.find» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.find",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part")) (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.find.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Home.is__eq") (Term.Var 0)) (Term.Var 3))) (Term.Var 2)) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.find") (Term.Var 2)) (Term.Var 1))))) Term.Efq))) Term.Efq))))) Term.Efq))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.find.if» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.find.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj"))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.linked» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.linked",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Step.linked") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked.step") (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked.empty")) (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.edits") (Term.Var 0)))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.slots» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.slots",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Part")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Part" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.of") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.slots") (Term.Var 0))) Term.Efq))) Term.Efq))))))) Term.Efq))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.fn", "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.empty"]) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.arms") (Term.Var 0))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.arms» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.arms",
    (Term.All Quan.Q1 (Term.Enu ["Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.fn", "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.empty"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.fn" (Term.Sig Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home") (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Body") (Term.Enu ["()"])))) (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.empty" (Term.Enu ["()"]) Term.Efq)),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.body» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.body",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot") (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Body")),
    (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.fn" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 0) Term.Efq))))))) (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.empty" (Term.Mat "()" (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Body.filler") Term.Efq) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.of» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.of",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Slot") (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot")),
    (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Slot.fn" (Term.Prj (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Func" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.fn") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) Term.Efq) Term.Efq))))))))))))))))) Term.Efq))) (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Slot.free" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.empty") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.rows» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.rows",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot") (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part")) (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked") (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Rows"))))),
    (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.fn" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked.rows") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.default") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj")) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.find") (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Home.rt") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) (Term.Var 5))) (Term.Var 2))) (Term.Var 0))))) Term.Efq))))))) (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.empty" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Rows.none")))) Term.Efq) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.code» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.code",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot")) (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part")) (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Var 0))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Body.bytes") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.body") (Term.Var 5))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.rows") (Term.Var 5)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.code") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))))) Term.Efq))))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.count» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.count",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot")) (Term.Ref "Nat")),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.fn" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.count") (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) Term.Efq))))))) (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.empty" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.count") (Term.Var 0)) Term.Efq))) Term.Efq) Term.Efq)))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.module» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.module",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot")) (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part")) (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Let Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.sub") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Obj.count") (Term.Var 2))) (Form.nat 4)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Module_2f_impl_3a_Module.bytes") (Term.App Quan.Q1 (Term.Ref "U32.to__nat") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.top") (Term.Var 4)) (Term.Ref "U32.lit0")))) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.length") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot")) (Term.Var 4))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.types") (Term.Var 4))) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.size") (Term.Var 4))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.code") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Module_2f_impl_3a_Names.section") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_shared_2f_bytes_3a_Uleb.nat") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.count") (Term.Var 4))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.named") (Term.Var 4)) (Term.Var 1))))))))))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.named» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.named",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot")) (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.named.if") (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked.is__full") (Term.Var 0))) (Term.Var 1)) (Term.Var 0)))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.named.if» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.named.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot")) (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.names") (Term.Var 1)) (Term.Ref "U32.lit0")))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.short") (Term.Var 1)) (Term.Ref "U32.lit0")) (Term.Var 0)))) Term.Efq) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.names» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.names",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot")) (Term.All Quan.Q2 (Term.Ref "U32") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.fn" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_shared_2f_bytes_3a_Uleb") (Term.Var 0)) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Name.bytes") (Term.Var 4)) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Digits.of") (Term.Var 3))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.names") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "U32.inc") (Term.Var 0)))))) Term.Efq))) Term.Efq))))))) (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.empty" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.names") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "U32.inc") (Term.Var 0)))) Term.Efq))) Term.Efq) Term.Efq)))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.of» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.of",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Slot")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.of") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.of") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.short» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.short",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot")) (Term.All Quan.Q2 (Term.Ref "U32") (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_impl_3a_Linked") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.fn" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_shared_2f_bytes_3a_Uleb") (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Name.short") (Term.Var 5)) (Term.Var 4)) (Term.Var 0)) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.short") (Term.Var 2)) (Term.App Quan.Q1 (Term.Ref "U32.inc") (Term.Var 1))) (Term.Var 0)))))) Term.Efq))) Term.Efq))))))) (Term.Mat "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.empty" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.short") (Term.Var 2)) (Term.App Quan.Q1 (Term.Ref "U32.inc") (Term.Var 1))) (Term.Var 0)))) Term.Efq))) Term.Efq) Term.Efq)))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.size» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.size",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot")) (Term.Ref "Nat")),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Body.room") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.body") (Term.Var 1)))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.size") (Term.Var 0))) Term.Efq))))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.top» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.top",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot")) (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "U32"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.top") (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.max") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Body.type") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.body") (Term.Var 2)))) (Term.Var 0)))) Term.Efq))))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.types» : Def :=
  ⟨"Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.types",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_shared_2f_bytes_3a_Uleb") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Body.type") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.body") (Term.Var 1)))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.types") (Term.Var 0))) Term.Efq))))) Term.Efq))),
    false⟩

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_the__log__is__the__truth» : String × Term :=
  ("Compiler_2f_Wasm_2f_Build_2f_spec_3a_the__log__is__the__truth",
    (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Side") (Term.All Quan.Q2 (Term.Ref "Book_2f_impl_3a_Def") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Exists") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice")))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Log.Perm") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Out.log") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Known.out") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known.of") (Term.Var 4)) (Term.Var 3))) (Term.Var 2)) (Term.Var 1)))) (Term.Var 0))) (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Known.replay") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known.of") (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Var 3))) (Term.Var 2)) (Term.Var 0)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Out.obj") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Known.out") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known.of") (Term.Var 4)) (Term.Var 3))) (Term.Var 2)) (Term.Var 1))) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj")))))))))))

def «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_every__function__has__the__right__origin» : String × Term :=
  ("Compiler_2f_Wasm_2f_Build_2f_spec_3a_every__function__has__the__right__origin",
    (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Exists") (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried")) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Exists") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part"))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Parts.are__made") (Term.Var 0)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.made") (Term.Var 1)) (Term.Var 3)) (Term.Var 2))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Defs.of") (Term.Var 2)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.are__new") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Home.rt") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.own") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.made") (Term.Var 1)) (Term.Var 3)) (Term.Var 2))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj.of") (Term.Ref "Compiler_2f_Runtime_2f_impl_3a_Runtime.funs"))) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.App Quan.Q0 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Slots.are__of") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Linked.slots") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.linked") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.own") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.made") (Term.Var 1)) (Term.Var 3)) (Term.Var 2))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj.of") (Term.Ref "Compiler_2f_Runtime_2f_impl_3a_Runtime.funs")))) (Term.Var 0)))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Home.rt") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.own") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.made") (Term.Var 1)) (Term.Var 3)) (Term.Var 2))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj.of") (Term.Ref "Compiler_2f_Runtime_2f_impl_3a_Runtime.funs"))) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) (Term.Eql (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Module.functions") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Book.build") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj.of") (Term.Ref "Compiler_2f_Runtime_2f_impl_3a_Runtime.funs"))) (Term.Var 3)) (Term.Var 2))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Linked.functions") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.linked") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.own") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.made") (Term.Var 1)) (Term.Var 3)) (Term.Var 2))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj.of") (Term.Ref "Compiler_2f_Runtime_2f_impl_3a_Runtime.funs")))) (Term.Var 0))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.own") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.made") (Term.Var 1)) (Term.Var 3)) (Term.Var 2))) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj.of") (Term.Ref "Compiler_2f_Runtime_2f_impl_3a_Runtime.funs")))) (Term.Var 0)) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function"))))))))))))))

def buildVersion : List Def :=
  [«buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Body.code»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Bytes.section»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Bytes.sections»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Choices.Perm.arms»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Codes.section»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Def.obj»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Function.arms»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Functions.con»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Functions.zip»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Known.replay»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Linked.functions»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Log.Perm»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.arms»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.obj»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.own»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Module.functions»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Module.functions.of»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.full»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.full.of»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.home»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.home.at»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.home.back»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.number»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Name.number.at»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named.arms»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named.home»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Named.read»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.at»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.at.if»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.full»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.next»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.section»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.section.if»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Names.section.of»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Opt.blocks»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Parts.are__made»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Side.replay»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Slot.function»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Slots.are__of»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Slots.functions»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.arms»,
   «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.made»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Body.type»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Digits.of»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Home.is__eq»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Linked.slots»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Name.bytes»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Name.short»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Num.fn»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Num.label»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Obj.uses»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part.arms»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.are__new»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.edits»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.find»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.find.if»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.linked»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.slots»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.arms»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.body»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.of»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slot.rows»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.code»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.count»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.module»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.named»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.named.if»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.names»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.of»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.short»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.size»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.top»,
   «buildVersion.Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Slots.types»]
