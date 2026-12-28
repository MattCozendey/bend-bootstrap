import Shared.DataForm

-- Made by src/Shared/scripts/Defs.lean from the `bend -o` output of src/main.bend (src/Joining/generate.ts).
-- Do not edit it.

open Quan Term

set_option maxRecDepth 100000

def «sessionVersion.Session_2f_impl_3a_Session.DoPayload» : Def :=
  ⟨"Session_2f_impl_3a_Session.DoPayload",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Session_2f_impl_3a_Session.DoPayload.mk"]) (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.DoPayload.arms") (Term.Var 0))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.DoPayload.arms» : Def :=
  ⟨"Session_2f_impl_3a_Session.DoPayload.arms",
    (Term.All Quan.Q1 (Term.Enu ["Session_2f_impl_3a_Session.DoPayload.mk"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Session_2f_impl_3a_Session.DoPayload.mk" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Book_2f_impl_3a_Term") (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.Step» : Def :=
  ⟨"Session_2f_impl_3a_Session.Step",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Session_2f_impl_3a_Session.Step.halt", "Session_2f_impl_3a_Session.Step.do"]) (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.Step.arms") (Term.Var 0))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.Step.arms» : Def :=
  ⟨"Session_2f_impl_3a_Session.Step.arms",
    (Term.All Quan.Q1 (Term.Enu ["Session_2f_impl_3a_Session.Step.halt", "Session_2f_impl_3a_Session.Step.do"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Session_2f_impl_3a_Session.Step.halt" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])) (Term.Mat "Session_2f_impl_3a_Session.Step.do" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Book_2f_impl_3a_Term") (Term.Enu ["()"]))) Term.Efq)),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.Trace» : Def :=
  ⟨"Session_2f_impl_3a_Session.Trace",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Session_2f_impl_3a_Session.Trace.halt", "Session_2f_impl_3a_Session.Trace.yield"]) (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.Trace.arms") (Term.Var 0))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.Trace.arms» : Def :=
  ⟨"Session_2f_impl_3a_Session.Trace.arms",
    (Term.All Quan.Q1 (Term.Enu ["Session_2f_impl_3a_Session.Trace.halt", "Session_2f_impl_3a_Session.Trace.yield"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Session_2f_impl_3a_Session.Trace.halt" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"]))) (Term.Mat "Session_2f_impl_3a_Session.Trace.yield" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Enu ["()"])) Term.Efq)),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.gives» : Def :=
  ⟨"Session_2f_impl_3a_Session.gives",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.Trace")))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.gives.of") (Term.App Quan.Q1 (Term.Ref "Book_2f_impl_3a_Book.read") (Term.Var 3))) (Term.Var 0)) (Term.Var 2)) (Term.Var 1)))))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.gives.of» : Def :=
  ⟨"Session_2f_impl_3a_Session.gives.of",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def"))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.Trace")))))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Session_2f_impl_3a_Session.gives.turn") (Term.Var 4)) (Term.Var 0)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.step__of") (Term.Var 4)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Eval_2f_impl_3a_Eval.steps") (Term.Var 3)) (Term.Var 4)) (Term.App Quan.Q1 (Term.Ref "Program_2f_impl_3a_Program.start") (Term.Var 1))))) (Term.Var 2)))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.gives.turn» : Def :=
  ⟨"Session_2f_impl_3a_Session.gives.turn",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.Step")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.Trace")))))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Session_2f_impl_3a_Session.Step.halt" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Session_2f_impl_3a_Session.Trace.halt") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq) Term.Efq))) (Term.Mat "Session_2f_impl_3a_Session.Step.do" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Session_2f_impl_3a_Session.Trace.yield") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()"))) (Term.Lab "()")))) Term.Efq) Term.Efq))))) Term.Efq)))) Term.Efq))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Session_2f_impl_3a_Session.Step.halt" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Session_2f_impl_3a_Session.Trace.halt") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq) Term.Efq))) (Term.Mat "Session_2f_impl_3a_Session.Step.do" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.trace.cons") (Term.Var 3)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Session_2f_impl_3a_Session.gives.turn") (Term.Var 6)) (Term.Var 4)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.step__of") (Term.Var 6)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Eval_2f_impl_3a_Eval.steps") (Term.Var 1)) (Term.Var 6)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.resume") (Term.Var 2)) (Term.Var 5))))) (Term.Var 0))) Term.Efq))))) Term.Efq))) Term.Efq) Term.Efq))))) Term.Efq)))) Term.Efq))) Term.Efq))))) Term.Efq)))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.largest» : Def :=
  ⟨"Session_2f_impl_3a_Session.largest",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.Ref "Nat"))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.largest.of") (Term.App Quan.Q1 (Term.Ref "Book_2f_impl_3a_Book.read") (Term.Var 3))) (Term.Var 0)) (Term.Var 2)) (Term.Var 1)))))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.largest.of» : Def :=
  ⟨"Session_2f_impl_3a_Session.largest.of",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def"))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Ref "Nat"))))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Let Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Program_2f_impl_3a_Program.start") (Term.Var 1)) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Nat.max") (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Program_2f_impl_3a_Program.largest.go") (Term.Var 4)) (Term.Var 5)) (Term.Var 0))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Session_2f_impl_3a_Session.largest.turn") (Term.Var 5)) (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.step__of") (Term.Var 5)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Eval_2f_impl_3a_Eval.steps") (Term.Var 4)) (Term.Var 5)) (Term.Var 0)))) (Term.Var 3)))))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))))))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.largest.turn» : Def :=
  ⟨"Session_2f_impl_3a_Session.largest.turn",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.Step")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.Ref "Nat"))))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Session_2f_impl_3a_Session.Step.do" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Let Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.resume") (Term.Var 2)) (Term.Var 5)) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Nat.max") (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Program_2f_impl_3a_Program.largest.go") (Term.Var 2)) (Term.Var 7)) (Term.Var 0))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Session_2f_impl_3a_Session.largest.turn") (Term.Var 7)) (Term.Var 5)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.step__of") (Term.Var 7)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Eval_2f_impl_3a_Eval.steps") (Term.Var 2)) (Term.Var 7)) (Term.Var 0)))) (Term.Var 1)))) Term.Efq))))) Term.Efq))) Term.Efq) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) Term.Efq)))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))))))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.name.do» : Def :=
  ⟨"Session_2f_impl_3a_Session.name.do",
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Ref "U32.lit68")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Ref "U32.lit111")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.need» : Def :=
  ⟨"Session_2f_impl_3a_Session.need",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.Ref "Nat"))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Nat.mul") (Form.nat 64)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q1 (Term.Ref "Program_2f_impl_3a_Program.size") (Term.Var 3))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.largest") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Nat.mul") (Form.nat 4096)) (Form.nat 4096))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")))))))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.resume» : Def :=
  ⟨"Session_2f_impl_3a_Session.resume",
    (Term.All Quan.Q1 (Term.Ref "Book_2f_impl_3a_Term") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Book_2f_impl_3a_Term"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Book_2f_impl_3a_Term.App") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Book_2f_impl_3a_Quan.Q1") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program_2f_impl_3a_Program.bytes") (Term.Var 0)) (Term.Lab "()"))))))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.step__of» : Def :=
  ⟨"Session_2f_impl_3a_Session.step__of",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Book_2f_impl_3a_Term")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.Step")))),
    (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.step__of.if") (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Eval_2f_impl_3a_Eval.vals") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))) (Term.Var 0)) Term.Efq))) Term.Efq)))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.step__of.if» : Def :=
  ⟨"Session_2f_impl_3a_Session.step__of.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Book_2f_impl_3a_Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.Step")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Session_2f_impl_3a_Session.unstep") (Term.Var 0))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.trace.cons» : Def :=
  ⟨"Session_2f_impl_3a_Session.trace.cons",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.Trace")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.Trace")))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Session_2f_impl_3a_Session.Trace.halt" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Session_2f_impl_3a_Session.Trace.halt") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq))))) (Term.Mat "Session_2f_impl_3a_Session.Trace.yield" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Session_2f_impl_3a_Session.Trace.yield") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) (Term.Lab "()"))) Term.Efq) Term.Efq))) Term.Efq)))) Term.Efq)))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.unstep» : Def :=
  ⟨"Session_2f_impl_3a_Session.unstep",
    (Term.All Quan.Q2 (Term.Ref "Book_2f_impl_3a_Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.Step"))),
    (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.unstep.or__do") (Term.App Quan.Q1 (Term.Ref "Program_2f_impl_3a_Program.unbytes") (Term.Var 0))) (Term.Var 0))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.unstep.as__do» : Def :=
  ⟨"Session_2f_impl_3a_Session.unstep.as__do",
    (Term.All Quan.Q1 (Term.Ref "Book_2f_impl_3a_Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.DoPayload"))),
    (Term.Prj (Term.Mat "Book_2f_impl_3a_Term.Tup" (Term.Prj (Term.Prj (Term.Mat "Book_2f_impl_3a_Quan.Q1" (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Book_2f_impl_3a_Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Book_2f_impl_3a_Term.Tup" (Term.Prj (Term.Prj (Term.Mat "Book_2f_impl_3a_Quan.Q1" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Book_2f_impl_3a_Term.Tup" (Term.Prj (Term.Prj (Term.Mat "Book_2f_impl_3a_Quan.Q1" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Book_2f_impl_3a_Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.unstep.do") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Name.is__eq") (Term.Var 3)) (Term.Ref "Session_2f_impl_3a_Session.name.do"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Name.is__eq") (Term.Var 0)) (Term.Ref "Program_2f_impl_3a_Program.name.unit")))) (Term.App Quan.Q1 (Term.Ref "Program_2f_impl_3a_Program.unbytes") (Term.Var 2))) (Term.Var 1)) Term.Efq) Term.Efq) Term.Efq) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.unstep.do» : Def :=
  ⟨"Session_2f_impl_3a_Session.unstep.do",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.Ref "Book_2f_impl_3a_Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.DoPayload"))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Session_2f_impl_3a_Session.DoPayload.mk") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.unstep.from__do» : Def :=
  ⟨"Session_2f_impl_3a_Session.unstep.from__do",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.DoPayload")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.Step"))),
    (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Session_2f_impl_3a_Session.DoPayload.mk" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Session_2f_impl_3a_Session.Step.do") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq))))) Term.Efq))) Term.Efq))),
    false⟩

def «sessionVersion.Session_2f_impl_3a_Session.unstep.or__do» : Def :=
  ⟨"Session_2f_impl_3a_Session.unstep.or__do",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.Ref "Book_2f_impl_3a_Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.Step")))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Session_2f_impl_3a_Session.Step.halt") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Lab "()")))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.unstep.from__do") (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.unstep.as__do") (Term.Var 0)))) Term.Efq) Term.Efq))),
    false⟩

def «sessionVersion.Session_2f_spec_3a_Module.EnoughMemory» : Def :=
  ⟨"Session_2f_spec_3a_Module.EnoughMemory",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.All Quan.Q2 (Term.Ref "Session_2f_impl_3a_Session.Trace") (Term.All Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 64)) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.gives") (Term.Var 5)) (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.Trace"))) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__le") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Session_2f_impl_3a_Session.need") (Term.Var 6)) (Term.Var 5)) (Term.Var 4)) (Term.Var 3))) (Term.App Quan.Q1 (Term.Ref "Program_2f_impl_3a_Program.memory") (Term.Var 1))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Ref "Nat")) (Term.Lam Quan.Q0 (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Wasm_2f_impl_3a_Wasm.holds") (Term.Var 0)) (Term.Ref "Program_2f_impl_3a_Program.frames")) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Wasm_2f_impl_3a_Wasm.run__session") (Term.Var 3)) (Term.Var 12)) (Term.Var 10)) (Term.Var 9)) (Term.Tup Quan.Q1 (Term.Lab "Wasm_2f_impl_3a_Wasm.Engine") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))))) (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Session.outcome__of") (Term.Var 7)) (Term.Ref "Wasm_2f_impl_3a_Wasm.SessionOutcome")))))))))))))))),
    false⟩

def «sessionVersion.Session_2f_spec_3a_Module.InSubset» : Def :=
  ⟨"Session_2f_spec_3a_Module.InSubset",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Typ (Term.Lab "Q1"))),
    (Term.Lam Quan.Q1 (Term.All Quan.Q2 (Term.Ref "Nat") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Module.InSubset.at") (Term.Var 0)) (Term.Var 1)))),
    false⟩

def «sessionVersion.Session_2f_spec_3a_Module.InSubset.at» : Def :=
  ⟨"Session_2f_spec_3a_Module.InSubset.at",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q2 (Term.Ref "Wasm_2f_impl_3a_Wasm.Engine") (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Wasm_2f_impl_3a_Wasm.run__session") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Wasm_2f_impl_3a_Wasm.SessionOutcome.unsupported") (Term.Lab "()")) (Term.Ref "Wasm_2f_impl_3a_Wasm.SessionOutcome")) (Term.Ref "Empty"))))))),
    false⟩

def «sessionVersion.Session_2f_spec_3a_Module.NoOtherFailure» : Def :=
  ⟨"Session_2f_spec_3a_Module.NoOtherFailure",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.All Quan.Q2 (Term.Ref "Session_2f_impl_3a_Session.Trace") (Term.All Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 64)) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.gives") (Term.Var 5)) (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.Trace"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Ref "Nat")) (Term.Lam Quan.Q0 (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.Ref "Bool") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Either") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Wasm_2f_impl_3a_Wasm.run__session") (Term.Var 4)) (Term.Var 12)) (Term.Var 10)) (Term.Var 9)) (Term.Tup Quan.Q1 (Term.Lab "Wasm_2f_impl_3a_Wasm.Engine") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))))) (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Session.outcome__of") (Term.Var 7)) (Term.Ref "Wasm_2f_impl_3a_Wasm.SessionOutcome"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Either") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Wasm_2f_impl_3a_Wasm.run__session") (Term.Var 4)) (Term.Var 12)) (Term.Var 10)) (Term.Var 9)) (Term.Tup Quan.Q1 (Term.Lab "Wasm_2f_impl_3a_Wasm.Engine") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))))) (Term.Tup Quan.Q1 (Term.Lab "Wasm_2f_impl_3a_Wasm.SessionOutcome.out__of__memory") (Term.Lab "()")) (Term.Ref "Wasm_2f_impl_3a_Wasm.SessionOutcome"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Either") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Wasm_2f_impl_3a_Wasm.run__session") (Term.Var 4)) (Term.Var 12)) (Term.Var 10)) (Term.Var 9)) (Term.Tup Quan.Q1 (Term.Lab "Wasm_2f_impl_3a_Wasm.Engine") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))))) (Term.Tup Quan.Q1 (Term.Lab "Wasm_2f_impl_3a_Wasm.SessionOutcome.out__of__stack") (Term.Lab "()")) (Term.Ref "Wasm_2f_impl_3a_Wasm.SessionOutcome"))) (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Wasm_2f_impl_3a_Wasm.run__session") (Term.Var 4)) (Term.Var 12)) (Term.Var 10)) (Term.Var 9)) (Term.Tup Quan.Q1 (Term.Lab "Wasm_2f_impl_3a_Wasm.Engine") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))))) (Term.Tup Quan.Q1 (Term.Lab "Wasm_2f_impl_3a_Wasm.SessionOutcome.refused") (Term.Lab "()")) (Term.Ref "Wasm_2f_impl_3a_Wasm.SessionOutcome"))))))))))))))))))),
    false⟩

def «sessionVersion.Session_2f_spec_3a_Module.NoWrongTrace» : Def :=
  ⟨"Session_2f_spec_3a_Module.NoWrongTrace",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.All Quan.Q2 (Term.Ref "Nat") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Module.NoWrongTrace.at") (Term.Var 0)) (Term.Var 2)) (Term.Var 1))))),
    false⟩

def «sessionVersion.Session_2f_spec_3a_Module.NoWrongTrace.at» : Def :=
  ⟨"Session_2f_spec_3a_Module.NoWrongTrace.at",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q2 (Term.Ref "Wasm_2f_impl_3a_Wasm.Engine") (Term.All Quan.Q2 (Term.Ref "Session_2f_impl_3a_Session.Trace") (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Wasm_2f_impl_3a_Wasm.run__session") (Term.Var 6)) (Term.Var 5)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Session.outcome__of") (Term.Var 0)) (Term.Ref "Wasm_2f_impl_3a_Wasm.SessionOutcome")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat"))) (Term.Lam Quan.Q0 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.gives") (Term.Var 6)) (Term.Var 5)) (Term.Var 4)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Session_2f_impl_3a_Session.Trace"))))))))))))),
    false⟩

def «sessionVersion.Session_2f_spec_3a_Module.Right» : Def :=
  ⟨"Session_2f_spec_3a_Module.Right",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Module.NoWrongTrace") (Term.Var 1)) (Term.Var 0))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Module.NoOtherFailure") (Term.Var 1)) (Term.Var 0))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Module.EnoughMemory") (Term.Var 1)) (Term.Var 0))) (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Module.InSubset") (Term.Var 1))))))),
    false⟩

def «sessionVersion.Session_2f_spec_3a_Session.EnoughMemory» : Def :=
  ⟨"Session_2f_spec_3a_Session.EnoughMemory",
    (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Typ (Term.Lab "Q1"))),
    (Term.Lam Quan.Q1 (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Module.EnoughMemory") (Term.App Quan.Q1 (Term.Var 1) (Term.Var 0))) (Term.Var 0)))),
    false⟩

def «sessionVersion.Session_2f_spec_3a_Session.InSubset» : Def :=
  ⟨"Session_2f_spec_3a_Session.InSubset",
    (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Typ (Term.Lab "Q1"))),
    (Term.Lam Quan.Q1 (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Module.InSubset.at") (Term.Var 1)) (Term.App Quan.Q1 (Term.Var 2) (Term.Var 0)))))),
    false⟩

def «sessionVersion.Session_2f_spec_3a_Session.NoOtherFailure» : Def :=
  ⟨"Session_2f_spec_3a_Session.NoOtherFailure",
    (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Typ (Term.Lab "Q1"))),
    (Term.Lam Quan.Q1 (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Module.NoOtherFailure") (Term.App Quan.Q1 (Term.Var 1) (Term.Var 0))) (Term.Var 0)))),
    false⟩

def «sessionVersion.Session_2f_spec_3a_Session.NoWrongTrace» : Def :=
  ⟨"Session_2f_spec_3a_Session.NoWrongTrace",
    (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Typ (Term.Lab "Q1"))),
    (Term.Lam Quan.Q1 (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Module.NoWrongTrace.at") (Term.Var 1)) (Term.App Quan.Q1 (Term.Var 2) (Term.Var 0))) (Term.Var 0))))),
    false⟩

def «sessionVersion.Session_2f_spec_3a_Session.outcome__of» : Def :=
  ⟨"Session_2f_spec_3a_Session.outcome__of",
    (Term.All Quan.Q1 (Term.Ref "Session_2f_impl_3a_Session.Trace") (Term.Ref "Wasm_2f_impl_3a_Wasm.SessionOutcome")),
    (Term.Prj (Term.Mat "Session_2f_impl_3a_Session.Trace.halt" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Wasm_2f_impl_3a_Wasm.SessionOutcome.halt") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) Term.Efq))))) (Term.Mat "Session_2f_impl_3a_Session.Trace.yield" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Wasm_2f_impl_3a_Wasm.SessionOutcome.yield") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) Term.Efq))) Term.Efq))),
    false⟩

def «sessionVersion.Compiler_2f_Wasm_2f_spec_3a_no__wrong__trace» : String × Term :=
  ("Compiler_2f_Wasm_2f_spec_3a_no__wrong__trace",
    (Term.All Quan.Q2 (Term.Ref "Nat") (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Session.NoWrongTrace") (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Bytes.build") (Term.Var 1)) (Term.Var 0))))))

def «sessionVersion.Compiler_2f_Wasm_2f_spec_3a_no__other__failure__in__sessions» : String × Term :=
  ("Compiler_2f_Wasm_2f_spec_3a_no__other__failure__in__sessions",
    (Term.All Quan.Q2 (Term.Ref "Nat") (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Session.NoOtherFailure") (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Bytes.build") (Term.Var 1)) (Term.Var 0))))))

def «sessionVersion.Compiler_2f_Wasm_2f_spec_3a_enough__memory__in__sessions» : String × Term :=
  ("Compiler_2f_Wasm_2f_spec_3a_enough__memory__in__sessions",
    (Term.All Quan.Q2 (Term.Ref "Nat") (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Session.EnoughMemory") (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Bytes.build") (Term.Var 1)) (Term.Var 0))))))

def «sessionVersion.Compiler_2f_Wasm_2f_spec_3a_in__subset__in__sessions» : String × Term :=
  ("Compiler_2f_Wasm_2f_spec_3a_in__subset__in__sessions",
    (Term.All Quan.Q2 (Term.Ref "Nat") (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Session.InSubset") (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Bytes.build") (Term.Var 1)) (Term.Var 0))))))

def «sessionVersion.Compiler_2f_Wasm_2f_spec_3a_incremental__is__right» : String × Term :=
  ("Compiler_2f_Wasm_2f_spec_3a_incremental__is__right",
    (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Own") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Incremental_2f_Engine_2f_spec_3a_Step")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.All Quan.Q2 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Book_2f_impl_3a_Book.read") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")))) (Term.All Quan.Q2 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Bytes.are__few") (Term.Var 2)) (Term.Ref "U32.lit0")) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Incremental_2f_Engine_2f_spec_3a_Books.same") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Incremental_2f_Engine_2f_spec_3a_Book.steps") (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Module.Right") (Term.App Quan.Q1 (Term.Ref "Incremental_2f_Engine_2f_spec_3a_Session.module") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Incremental_2f_Engine_2f_spec_3a_Session.steps") (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Incremental_2f_Engine_2f_spec_3a_Session") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Incremental_2f_Engine_2f_impl_3a_Engine.open") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Own.runtime") (Term.Var 7))) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))))) (Term.Var 4)))))))))))

def «sessionVersion.Compiler_2f_Wasm_2f_spec_3a_a__client__has__a__right__module» : String × Term :=
  ("Compiler_2f_Wasm_2f_spec_3a_a__client__has__a__right__module",
    (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Own") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes") (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Book") (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.have__compile") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Replies.are__done") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Server.replies") (Term.Var 5)) (Term.Var 7)) (Term.Var 6)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Compile") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Replies.are__small") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Server.replies") (Term.Var 6)) (Term.Var 8)) (Term.Var 7)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Compile") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Book_2f_impl_3a_Book.read") (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Session_2f_Server_2f_spec_3a_Book"))) (Term.All Quan.Q2 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Bytes.are__few") (Term.Var 5)) (Term.Ref "U32.lit0")) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Incremental_2f_Engine_2f_spec_3a_Books.same") (Term.Var 5)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.book") (Term.Var 8)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_spec_3a_Module.Right") (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Client.module") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Server.replies") (Term.Var 10)) (Term.Var 12)) (Term.Var 11)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Var 9)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Compile") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Lab "()")))))))) (Term.Var 7))))))))))))))))

def sessionVersion : List Def :=
  [«sessionVersion.Session_2f_impl_3a_Session.DoPayload»,
   «sessionVersion.Session_2f_impl_3a_Session.DoPayload.arms»,
   «sessionVersion.Session_2f_impl_3a_Session.Step»,
   «sessionVersion.Session_2f_impl_3a_Session.Step.arms»,
   «sessionVersion.Session_2f_impl_3a_Session.Trace»,
   «sessionVersion.Session_2f_impl_3a_Session.Trace.arms»,
   «sessionVersion.Session_2f_impl_3a_Session.gives»,
   «sessionVersion.Session_2f_impl_3a_Session.gives.of»,
   «sessionVersion.Session_2f_impl_3a_Session.gives.turn»,
   «sessionVersion.Session_2f_impl_3a_Session.largest»,
   «sessionVersion.Session_2f_impl_3a_Session.largest.of»,
   «sessionVersion.Session_2f_impl_3a_Session.largest.turn»,
   «sessionVersion.Session_2f_impl_3a_Session.name.do»,
   «sessionVersion.Session_2f_impl_3a_Session.need»,
   «sessionVersion.Session_2f_impl_3a_Session.resume»,
   «sessionVersion.Session_2f_impl_3a_Session.step__of»,
   «sessionVersion.Session_2f_impl_3a_Session.step__of.if»,
   «sessionVersion.Session_2f_impl_3a_Session.trace.cons»,
   «sessionVersion.Session_2f_impl_3a_Session.unstep»,
   «sessionVersion.Session_2f_impl_3a_Session.unstep.as__do»,
   «sessionVersion.Session_2f_impl_3a_Session.unstep.do»,
   «sessionVersion.Session_2f_impl_3a_Session.unstep.from__do»,
   «sessionVersion.Session_2f_impl_3a_Session.unstep.or__do»,
   «sessionVersion.Session_2f_spec_3a_Module.EnoughMemory»,
   «sessionVersion.Session_2f_spec_3a_Module.InSubset»,
   «sessionVersion.Session_2f_spec_3a_Module.InSubset.at»,
   «sessionVersion.Session_2f_spec_3a_Module.NoOtherFailure»,
   «sessionVersion.Session_2f_spec_3a_Module.NoWrongTrace»,
   «sessionVersion.Session_2f_spec_3a_Module.NoWrongTrace.at»,
   «sessionVersion.Session_2f_spec_3a_Module.Right»,
   «sessionVersion.Session_2f_spec_3a_Session.EnoughMemory»,
   «sessionVersion.Session_2f_spec_3a_Session.InSubset»,
   «sessionVersion.Session_2f_spec_3a_Session.NoOtherFailure»,
   «sessionVersion.Session_2f_spec_3a_Session.NoWrongTrace»,
   «sessionVersion.Session_2f_spec_3a_Session.outcome__of»]
