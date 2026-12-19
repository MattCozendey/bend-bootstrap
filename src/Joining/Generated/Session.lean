import Shared.DataForm

-- Made by src/Shared/scripts/Defs.lean from the `bend -o` output of src/main.bend.
-- Do not edit it.

open Quan Term

set_option maxRecDepth 100000

def «sessionVersion.Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.arms» : Def :=
  ⟨"Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.arms",
    (Term.All Quan.Q1 (Term.Enu ["Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.insert", "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.replace",
 "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.delete"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.insert" (Term.Sig Quan.Q1 (Term.Ref "Book_2f_impl_3a_Def") (Term.Enu ["()"])) (Term.Mat "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.replace" (Term.Sig Quan.Q1 (Term.Ref "Book_2f_impl_3a_Def") (Term.Enu ["()"])) (Term.Mat "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.delete" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])) Term.Efq))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_State_2f_impl_3a_Edit» : Def :=
  ⟨"Compiler_2f_Fast_2f_State_2f_impl_3a_Edit",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.insert", "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.replace",
 "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.delete"]) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.arms") (Term.Var 0))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_State_2f_spec_3a_Book.select» : Def :=
  ⟨"Compiler_2f_Fast_2f_State_2f_spec_3a_Book.select",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def"))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 1))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) Term.Efq))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_State_2f_spec_3a_Book.patch» : Def :=
  ⟨"Compiler_2f_Fast_2f_State_2f_spec_3a_Book.patch",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def"))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Book_2f_impl_3a_Def" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_State_2f_spec_3a_Book.select") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Name.is__eq") (Term.Var 6)) (Term.Var 1))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.Var 0)) (Term.Var 2))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Book_2f_impl_3a_Def") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))))) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_State_2f_spec_3a_Book.patch") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))) Term.Efq))))))))) Term.Efq))) Term.Efq))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_State_2f_spec_3a_Book.apply» : Def :=
  ⟨"Compiler_2f_Fast_2f_State_2f_spec_3a_Book.apply",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.insert" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) Term.Efq))) (Term.Mat "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.replace" (Term.Prj (Term.Prj (Term.Mat "Book_2f_impl_3a_Def" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_State_2f_spec_3a_Book.patch") (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Book_2f_impl_3a_Def") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) Term.Efq) Term.Efq))))))))) Term.Efq))) (Term.Mat "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.delete" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_State_2f_spec_3a_Book.patch") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq))) Term.Efq))))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Index_2f_spec_3a_edited» : Def :=
  ⟨"Compiler_2f_Fast_2f_Index_2f_spec_3a_edited",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Index_2f_spec_3a_edited") (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_State_2f_spec_3a_Book.apply") (Term.Var 0)) (Term.Var 2)))) Term.Efq))))) Term.Efq))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch.arms» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch.arms",
    (Term.All Quan.Q1 (Term.Enu ["Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit")) (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch"]) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch.arms") (Term.Var 0))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace.arms» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace.arms",
    (Term.All Quan.Q1 (Term.Enu ["Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch")) (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace"]) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace.arms") (Term.Var 0))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_Context.arms» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_Context.arms",
    (Term.All Quan.Q1 (Term.Enu ["Compiler_2f_Fast_2f_Session_2f_wire_3a_Context"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Compiler_2f_Fast_2f_Session_2f_wire_3a_Context" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch")) (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit")) (Term.Enu ["()"])))) Term.Efq),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_Context» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_Context",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Compiler_2f_Fast_2f_Session_2f_wire_3a_Context"]) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Context.arms") (Term.Var 0))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.arms» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.arms",
    (Term.All Quan.Q1 (Term.Enu ["Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.tag", "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.fuel",
 "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.op", "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.bad"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.tag" (Term.Sig Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Context") (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Item")) (Term.Enu ["()"])))) (Term.Mat "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.fuel" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch")) (Term.Enu ["()"])) (Term.Mat "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.op" (Term.Sig Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Context") (Term.Enu ["()"])) (Term.Mat "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.bad" (Term.Enu ["()"]) Term.Efq)))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.tag", "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.fuel",
 "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.op", "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.bad"]) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.arms") (Term.Var 0))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_edit» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_edit",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Book_2f_impl_3a_Def") (Term.Ref "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.insert") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.replace") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Book_2f_impl_3a_Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.delete") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))) Term.Efq))))))))) Term.Efq)) Term.Efq)))))) Term.Efq))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_finish» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_finish",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Context") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Item")) (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase"))))),
    (Term.Prj (Term.Mat "Compiler_2f_Fast_2f_Session_2f_wire_3a_Context" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Book_2f_impl_3a_Item.defs" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.op") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Context") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_edit") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Lab "()"))))) (Term.Lab "()"))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.bad") (Term.Lab "()")))))) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.bad") (Term.Lab "()"))) Term.Efq)))))) Term.Efq) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.bad") (Term.Lab "()"))) Term.Efq))) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.bad") (Term.Lab "()"))) Term.Efq))) Term.Efq)))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.bad") (Term.Lab "()"))) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.bad") (Term.Lab "()")))))))) Term.Efq))))))) Term.Efq)),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_step» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_step",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Item"))) (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Context") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Item")) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase"))))))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.tag") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()")))))))))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_finish") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.is__eq") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Ref "U32.lit255")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.is__eq") (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Ref "U32.lit0")))))))))) Term.Efq) Term.Efq))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_close» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_close",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Context") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch"))),
    (Term.Prj (Term.Mat "Compiler_2f_Fast_2f_Session_2f_wire_3a_Context" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.reverse") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Fast_2f_State_2f_impl_3a_Edit")) (Term.Var 0)) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) Term.Efq))))))) Term.Efq)),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_command» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_command",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Context") (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.fuel") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_close") (Term.Var 0)) (Term.Lab "()")))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.tag") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))))) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.tag") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))))) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.tag") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Form.nat 2) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.bad") (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq)))))) Term.Efq)))) Term.Efq)))) Term.Efq))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_start» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_start",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def"))) (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Context") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace")))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.reverse") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch")) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_close") (Term.Var 0))) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_choose» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_choose",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace"))) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace"))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) Term.Efq))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_scan» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_scan",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Mat "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.tag" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_scan") (Term.Var 3)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_step") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book_2f_impl_3a_Book.read.step") (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Var 5)) (Term.Var 4))) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Var 5)) (Term.Var 4))) Term.Efq))))))) (Term.Mat "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.fuel" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_scan") (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.op") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Context") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.to__nat") (Form.nat 8)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Lab "()")))) Term.Efq))) (Term.Mat "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.op" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_choose") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.is__eq") (Term.Var 3)) (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Ref "U32.lit4")))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_start") (Term.App Quan.Q1 (Term.Ref "Book_2f_impl_3a_Book.read") (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))))) (Term.Var 1)))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_scan") (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_command") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.to__nat") (Form.nat 8)) (Term.Var 4))) (Term.Var 1))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))) Term.Efq) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Prj (Term.Mat "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.fuel" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_scan") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Var 0))) (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.op") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Context") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.to__nat") (Form.nat 8)) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Lab "()")))))) Term.Efq))) (Term.Mat "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.op" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_choose") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.is__eq") (Term.Var 6)) (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Ref "U32.lit4")))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_start") (Term.App Quan.Q1 (Term.Ref "Book_2f_impl_3a_Book.read") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Var 1)))) (Term.Var 3)))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_scan") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Var 1))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_command") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.to__nat") (Form.nat 8)) (Term.Var 7))) (Term.Var 3))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))))) (Term.Var 0)) (Term.Var 2)) (Term.Var 1))) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_read» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_read",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace"))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_scan") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.fuel") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_frame» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_wire_3a_frame",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Cir_2f_impl_3a_Cir.word.bytes") (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Compiler_2f_Cir_2f_impl_3a_Wasm.encode.len") (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 1))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_proof_3a_full» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_proof_3a_full",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Let Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Index_2f_spec_3a_edited") (Term.Var 2)) (Term.Var 0)) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_frame") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_impl_3a_Compiler.compile.of") (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_proof_3a_full") (Term.Var 2)) (Term.Var 0))))) Term.Efq))) Term.Efq))))) Term.Efq))) Term.Efq))),
    false⟩

def «sessionVersion.Compiler_2f_Fast_2f_Session_2f_proof_3a_fresh» : Def :=
  ⟨"Compiler_2f_Fast_2f_Session_2f_proof_3a_fresh",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Fast_2f_Session_2f_proof_3a_full") (Term.Var 0)) (Term.Var 1)) Term.Efq) Term.Efq))))) Term.Efq))) Term.Efq))),
    false⟩

def sessionVersion : List Def :=
  [«sessionVersion.Compiler_2f_Fast_2f_State_2f_impl_3a_Edit.arms»,
   «sessionVersion.Compiler_2f_Fast_2f_State_2f_impl_3a_Edit»,
   «sessionVersion.Compiler_2f_Fast_2f_State_2f_spec_3a_Book.select»,
   «sessionVersion.Compiler_2f_Fast_2f_State_2f_spec_3a_Book.patch»,
   «sessionVersion.Compiler_2f_Fast_2f_State_2f_spec_3a_Book.apply»,
   «sessionVersion.Compiler_2f_Fast_2f_Index_2f_spec_3a_edited»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch.arms»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_Batch»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace.arms»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_Trace»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_Context.arms»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_Context»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase.arms»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_Phase»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_edit»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_finish»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_step»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_close»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_command»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_start»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_choose»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_scan»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_read»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_wire_3a_frame»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_proof_3a_full»,
   «sessionVersion.Compiler_2f_Fast_2f_Session_2f_proof_3a_fresh»]
