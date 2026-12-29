import Shared.DataForm

-- Made by src/Shared/scripts/Defs.lean from the `bend -o` output of src/main.bend (src/Joining/generate.ts).
-- Do not edit it.

open Quan Term

set_option maxRecDepth 100000

def «gateVersion.Char» : Def :=
  ⟨"Char",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Chr"]) (Term.App Quan.Q1 (Term.Ref "Char.arms") (Term.Var 0))),
    false⟩

def «gateVersion.Char.arms» : Def :=
  ⟨"Char.arms",
    (Term.All Quan.Q1 (Term.Enu ["Chr"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Chr" (Term.Sig Quan.Q1 (Term.Ref "U32") (Term.Enu ["()"])) Term.Efq),
    false⟩

def «gateVersion.Front_2f_Gate_2f_impl_3a_Written» : Def :=
  ⟨"Front_2f_Gate_2f_impl_3a_Written",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Front_2f_Gate_2f_impl_3a_Written.book", "Front_2f_Gate_2f_impl_3a_Written.refused",
 "Front_2f_Gate_2f_impl_3a_Written.short"]) (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_impl_3a_Written.arms") (Term.Var 0))),
    false⟩

def «gateVersion.Front_2f_Gate_2f_impl_3a_Written.arms» : Def :=
  ⟨"Front_2f_Gate_2f_impl_3a_Written.arms",
    (Term.All Quan.Q1 (Term.Enu ["Front_2f_Gate_2f_impl_3a_Written.book", "Front_2f_Gate_2f_impl_3a_Written.refused",
 "Front_2f_Gate_2f_impl_3a_Written.short"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Front_2f_Gate_2f_impl_3a_Written.book" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.Enu ["()"])) (Term.Mat "Front_2f_Gate_2f_impl_3a_Written.refused" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])) (Term.Mat "Front_2f_Gate_2f_impl_3a_Written.short" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])) Term.Efq))),
    false⟩

def «gateVersion.Front_2f_Gate_2f_spec_3a_Bytes.begin» : Def :=
  ⟨"Front_2f_Gate_2f_spec_3a_Bytes.begin",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.to__u32") (Term.Var 3))) (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.to__u32") (Term.Var 1)))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Bytes.begin") (Term.Var 2)) (Term.Var 0))) Term.Efq))))) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «gateVersion.Front_2f_Gate_2f_spec_3a_Command.module» : Def :=
  ⟨"Front_2f_Gate_2f_spec_3a_Command.module",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Ref "U32.lit77")) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))),
    false⟩

def «gateVersion.Front_2f_Gate_2f_spec_3a_Command.spirv» : Def :=
  ⟨"Front_2f_Gate_2f_spec_3a_Command.spirv",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Ref "U32.lit83")) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))),
    false⟩

def «gateVersion.Front_2f_Gate_2f_spec_3a_Defs.miss» : Def :=
  ⟨"Front_2f_Gate_2f_spec_3a_Defs.miss",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Book_2f_impl_3a_Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 4)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 3)) (Term.Var 0)))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Defs.miss") (Term.Var 1)) (Term.Var 0)))) Term.Efq))) Term.Efq))))))))) Term.Efq))) Term.Efq))),
    false⟩

def «gateVersion.Front_2f_Gate_2f_spec_3a_Defs.without» : Def :=
  ⟨"Front_2f_Gate_2f_spec_3a_Defs.without",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Book_2f_impl_3a_Def" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Solver_2f_spec_3a_Defs.keep.if") (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Theory_2f_impl_3a_Names.has") (Term.Var 0)) (Term.Var 5)))) (Term.Tup Quan.Q1 (Term.Lab "Book_2f_impl_3a_Def") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Defs.without") (Term.Var 1)) (Term.Var 0)))) Term.Efq))) Term.Efq))))))))) Term.Efq))) Term.Efq))),
    false⟩

def «gateVersion.Front_2f_Gate_2f_spec_3a_Law.Module.Seals» : Def :=
  ⟨"Front_2f_Gate_2f_spec_3a_Law.Module.Seals",
    (Term.Typ (Term.Lab "Q1")),
    (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Front_2f_Gate_2f_impl_3a_Written")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_impl_3a_Gate.main") (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 3) (Term.Var 0)))) (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Command.module") (Term.Var 1))) (Term.Var 0) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Bytes.begin") (Term.App Quan.Q1 (Term.Ref "Front_2f_Text_2f_impl_3a_Bytes.of") (Term.Tup Quan.Q1 (Term.Lab "SCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Chr") (Term.Tup Quan.Q1 (Term.Ref "U32.lit69") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "SCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Chr") (Term.Tup Quan.Q1 (Term.Ref "U32.lit114") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "SCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Chr") (Term.Tup Quan.Q1 (Term.Ref "U32.lit114") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "SCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Chr") (Term.Tup Quan.Q1 (Term.Ref "U32.lit111") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "SCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Chr") (Term.Tup Quan.Q1 (Term.Ref "U32.lit114") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "SCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Chr") (Term.Tup Quan.Q1 (Term.Ref "U32.lit58") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "SCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Chr") (Term.Tup Quan.Q1 (Term.Ref "U32.lit32") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "SNil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))))) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Var 5) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Front_2f_Gate_2f_impl_3a_Written.book") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Ref "Front_2f_Gate_2f_impl_3a_Written")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Defs.miss") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Defs.without") (Term.Var 3)) (Term.Var 0))) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Theory_2f_impl_3a_Names.has") (Term.Var 0)) (Term.Ref "Program_2f_impl_3a_Program.name.main")) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Ref "Bool"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.Eql (Term.App Quan.Q1 (Term.Ref "Book_2f_impl_3a_Book.read") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Defs.without") (Term.Var 3)) (Term.Var 0)) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def"))))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.Eql (Term.Var 6) (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_impl_3a_Compiler.compile") (Term.Var 1)) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Solver_2f_Core_2f_laws_3a_Defs.Resealed") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Defs.without") (Term.Var 4)) (Term.Var 1))) (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Front_2f_Gate_2f_spec_3a_Opaques.Good") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Solver_2f_spec_3a_Defs.Good") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Var 2)))))))))))))))))))),
    false⟩

def «gateVersion.Front_2f_Gate_2f_spec_3a_Opaque.Good» : Def :=
  ⟨"Front_2f_Gate_2f_spec_3a_Opaque.Good",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Book_2f_impl_3a_Def") (Term.Typ (Term.Lab "Q1")))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Solver_2f_spec_3a_Def.Good") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Ref "Unit")))) Term.Efq) Term.Efq))),
    false⟩

def «gateVersion.Front_2f_Gate_2f_spec_3a_Opaques.Good» : Def :=
  ⟨"Front_2f_Gate_2f_spec_3a_Opaques.Good",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Ref "Unit") Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Book_2f_impl_3a_Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Opaque.Good") (Term.Var 1)) (Term.Var 6)) (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Book_2f_impl_3a_Def") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))))) (Term.Lam Quan.Q0 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Front_2f_Gate_2f_spec_3a_Opaques.Good") (Term.Var 7)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Lab "()")))) (Term.Var 1)))) Term.Efq))) Term.Efq))))))))) Term.Efq))) Term.Efq))))),
    false⟩

def «gateVersion.Front_2f_Gate_2f_spec_3a_Term.miss» : Def :=
  ⟨"Front_2f_Gate_2f_spec_3a_Term.miss",
    (Term.All Quan.Q1 (Term.Ref "Book_2f_impl_3a_Term") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Book_2f_impl_3a_Term.Ref" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Theory_2f_impl_3a_Names.has") (Term.Var 0)) (Term.Var 1)))) Term.Efq))) (Term.Mat "Book_2f_impl_3a_Term.Ann" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) (Term.Mat "Book_2f_impl_3a_Term.Let" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Book_2f_impl_3a_Term.Typ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 1)) (Term.Var 0))) Term.Efq))) (Term.Mat "Book_2f_impl_3a_Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) (Term.Mat "Book_2f_impl_3a_Term.All" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Book_2f_impl_3a_Term.Lam" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 1)) (Term.Var 0))) Term.Efq))))) (Term.Mat "Book_2f_impl_3a_Term.App" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Book_2f_impl_3a_Term.Sig" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Book_2f_impl_3a_Term.Tup" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Book_2f_impl_3a_Term.Prj" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 1)) (Term.Var 0))) Term.Efq))) (Term.Mat "Book_2f_impl_3a_Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Book_2f_impl_3a_Term.Eql" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 3)) (Term.Var 0))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 1)) (Term.Var 0))))) Term.Efq))))))) (Term.Mat "Book_2f_impl_3a_Term.Rwt" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 3)) (Term.Var 0))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Term.miss") (Term.Var 1)) (Term.Var 0))))) Term.Efq))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))))))))))))))))),
    false⟩

def «gateVersion.Front_2f_Text_2f_impl_3a_Bytes» : Def :=
  ⟨"Front_2f_Text_2f_impl_3a_Bytes",
    (Term.Typ (Term.Lab "Q2")),
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    false⟩

def «gateVersion.Front_2f_Text_2f_impl_3a_Bytes.of» : Def :=
  ⟨"Front_2f_Text_2f_impl_3a_Bytes.of",
    (Term.All Quan.Q1 (Term.Ref "String") (Term.Ref "Front_2f_Text_2f_impl_3a_Bytes")),
    (Term.Prj (Term.Mat "SNil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) (Term.Mat "SCon" (Term.Prj (Term.Prj (Term.Mat "Chr" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Front_2f_Text_2f_impl_3a_Bytes.of") (Term.Var 0)) (Term.Lab "()")))) Term.Efq))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «gateVersion.Program_2f_impl_3a_Program.name.main» : Def :=
  ⟨"Program_2f_impl_3a_Program.name.main",
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Ref "U32.lit109")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Ref "U32.lit97")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Ref "U32.lit105")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Ref "U32.lit110")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))),
    false⟩

def «gateVersion.Shared_2f_shared_3a_Byte.from__u32» : Def :=
  ⟨"Shared_2f_shared_3a_Byte.from__u32",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Word.low") (Form.nat 8)) (Form.nat 24)) (Term.Var 0)) Term.Efq))) Term.Efq)),
    false⟩

def «gateVersion.Shared_2f_shared_3a_Byte.to__u32» : Def :=
  ⟨"Shared_2f_shared_3a_Byte.to__u32",
    (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.Ref "U32")),
    (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Word.pad") (Form.nat 8)) (Form.nat 24)) (Term.Var 0)) (Term.Lab "()")))),
    false⟩

def «gateVersion.Shared_2f_shared_3a_Word.low» : Def :=
  ⟨"Shared_2f_shared_3a_Word.low",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.Var 1)) (Term.Var 0))) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 2))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()")))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Word.low") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «gateVersion.Shared_2f_shared_3a_Word.pad» : Def :=
  ⟨"Shared_2f_shared_3a_Word.pad",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.Var 2)) (Term.Var 1)))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.zero") (Term.Var 1)))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Word.pad") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «gateVersion.String» : Def :=
  ⟨"String",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["SNil", "SCon"]) (Term.App Quan.Q1 (Term.Ref "String.arms") (Term.Var 0))),
    false⟩

def «gateVersion.String.arms» : Def :=
  ⟨"String.arms",
    (Term.All Quan.Q1 (Term.Enu ["SNil", "SCon"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "SNil" (Term.Enu ["()"]) (Term.Mat "SCon" (Term.Sig Quan.Q1 (Term.Ref "Char") (Term.Sig Quan.Q1 (Term.Ref "String") (Term.Enu ["()"]))) Term.Efq)),
    false⟩

def «gateVersion.U32.lit105» : Def :=
  ⟨"U32.lit105",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 105) (Term.Lab "()"))),
    false⟩

def «gateVersion.U32.lit114» : Def :=
  ⟨"U32.lit114",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 114) (Term.Lab "()"))),
    false⟩

def «gateVersion.U32.lit32» : Def :=
  ⟨"U32.lit32",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 32) (Term.Lab "()"))),
    false⟩

def «gateVersion.U32.lit83» : Def :=
  ⟨"U32.lit83",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 83) (Term.Lab "()"))),
    false⟩

def «gateVersion.Front_2f_Gate_2f_spec_3a_a__module__comes__from__a__good__part» : String × Term :=
  ("Front_2f_Gate_2f_spec_3a_a__module__comes__from__a__good__part",
    (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Front_2f_Gate_2f_impl_3a_Written")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_impl_3a_Gate.main") (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 3) (Term.Var 0)))) (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Command.module") (Term.Var 1))) (Term.Var 0) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Bytes.begin") (Term.App Quan.Q1 (Term.Ref "Front_2f_Text_2f_impl_3a_Bytes.of") (Term.Tup Quan.Q1 (Term.Lab "SCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Chr") (Term.Tup Quan.Q1 (Term.Ref "U32.lit69") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "SCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Chr") (Term.Tup Quan.Q1 (Term.Ref "U32.lit114") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "SCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Chr") (Term.Tup Quan.Q1 (Term.Ref "U32.lit114") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "SCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Chr") (Term.Tup Quan.Q1 (Term.Ref "U32.lit111") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "SCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Chr") (Term.Tup Quan.Q1 (Term.Ref "U32.lit114") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "SCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Chr") (Term.Tup Quan.Q1 (Term.Ref "U32.lit58") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "SCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Chr") (Term.Tup Quan.Q1 (Term.Ref "U32.lit32") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "SNil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))))) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Ref "Bool")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Exists") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Exists") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def"))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Exists") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.Eql (Term.App Quan.Q1 (Term.Var 7) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Front_2f_Gate_2f_impl_3a_Written.book") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Ref "Front_2f_Gate_2f_impl_3a_Written"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Solver_2f_spec_3a_Defs.Good") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Defs.without") (Term.Var 1)) (Term.Var 0))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Defs.without") (Term.Var 1)) (Term.Var 0)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.App Quan.Q1 (Term.Ref "Solver_2f_Core_2f_laws_3a_Defs.Distinct") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Defs.without") (Term.Var 1)) (Term.Var 0)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Defs.miss") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Defs.without") (Term.Var 1)) (Term.Var 0))) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Theory_2f_impl_3a_Names.has") (Term.Var 0)) (Term.Ref "Program_2f_impl_3a_Program.name.main")) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Ref "Bool"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.Eql (Term.App Quan.Q1 (Term.Ref "Book_2f_impl_3a_Book.read") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Front_2f_Gate_2f_spec_3a_Defs.without") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def"))))) (Term.Eql (Term.Var 5) (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Wasm_2f_impl_3a_Compiler.compile") (Term.Var 2)) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))))))))))))))))))))

def gateVersion : List Def :=
  [«gateVersion.Char»,
   «gateVersion.Char.arms»,
   «gateVersion.Front_2f_Gate_2f_impl_3a_Written»,
   «gateVersion.Front_2f_Gate_2f_impl_3a_Written.arms»,
   «gateVersion.Front_2f_Gate_2f_spec_3a_Bytes.begin»,
   «gateVersion.Front_2f_Gate_2f_spec_3a_Command.module»,
   «gateVersion.Front_2f_Gate_2f_spec_3a_Command.spirv»,
   «gateVersion.Front_2f_Gate_2f_spec_3a_Defs.miss»,
   «gateVersion.Front_2f_Gate_2f_spec_3a_Defs.without»,
   «gateVersion.Front_2f_Gate_2f_spec_3a_Law.Module.Seals»,
   «gateVersion.Front_2f_Gate_2f_spec_3a_Opaque.Good»,
   «gateVersion.Front_2f_Gate_2f_spec_3a_Opaques.Good»,
   «gateVersion.Front_2f_Gate_2f_spec_3a_Term.miss»,
   «gateVersion.Front_2f_Text_2f_impl_3a_Bytes»,
   «gateVersion.Front_2f_Text_2f_impl_3a_Bytes.of»,
   «gateVersion.Program_2f_impl_3a_Program.name.main»,
   «gateVersion.Shared_2f_shared_3a_Byte.from__u32»,
   «gateVersion.Shared_2f_shared_3a_Byte.to__u32»,
   «gateVersion.Shared_2f_shared_3a_Word.low»,
   «gateVersion.Shared_2f_shared_3a_Word.pad»,
   «gateVersion.String»,
   «gateVersion.String.arms»,
   «gateVersion.U32.lit105»,
   «gateVersion.U32.lit114»,
   «gateVersion.U32.lit32»,
   «gateVersion.U32.lit83»]
