import Shared.DataForm

-- Made by src/Shared/scripts/Defs.lean from the `bend -o` output of src/Solver/Program/spec.bend (src/Solver/generate.ts).
-- Do not edit it.

open Quan Term

set_option maxRecDepth 100000

def «wholeVersion.Asks» : Def :=
  ⟨"Asks",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Question")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Typ (Term.Lab "Q1")))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Ref "Question")) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "question__at") (Term.Var 3)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Question")))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "tag") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Position") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Claim.Proven") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Lab "Obey") (Term.Lab "()")) (Term.Ref "Tag"))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Either") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Question.Names") (Term.Var 2)) (Term.Var 3))) (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__lt") (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.count") (Term.Var 6)) (Term.Var 3))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool"))))))))))))),
    false⟩

def «wholeVersion.Bool» : Def :=
  ⟨"Bool",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["False", "True"]) (Term.App Quan.Q1 (Term.Ref "Bool.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Bool.and» : Def :=
  ⟨"Bool.and",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Bool.arms» : Def :=
  ⟨"Bool.arms",
    (Term.All Quan.Q1 (Term.Enu ["False", "True"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "False" (Term.Enu ["()"]) (Term.Mat "True" (Term.Enu ["()"]) Term.Efq)),
    false⟩

def «wholeVersion.Bool.cmp» : Def :=
  ⟨"Bool.cmp",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Cmp"))),
    (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()")) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "LT") (Term.Lab "()")) Term.Efq) Term.Efq))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()")) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Bool.not» : Def :=
  ⟨"Bool.not",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Bool.or» : Def :=
  ⟨"Bool.or",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Bool.pick» : Def :=
  ⟨"Bool.pick",
    (Term.All Quan.Q0 (Term.Typ (Term.Lab "Q1")) (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Var 1) (Term.All Quan.Q1 (Term.Var 2) (Term.Var 3))))),
    (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 1))) Term.Efq) Term.Efq)))),
    false⟩

def «wholeVersion.Cmp» : Def :=
  ⟨"Cmp",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["LT", "EQ", "GT"]) (Term.App Quan.Q1 (Term.Ref "Cmp.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Cmp.arms» : Def :=
  ⟨"Cmp.arms",
    (Term.All Quan.Q1 (Term.Enu ["LT", "EQ", "GT"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "LT" (Term.Enu ["()"]) (Term.Mat "EQ" (Term.Enu ["()"]) (Term.Mat "GT" (Term.Enu ["()"]) Term.Efq))),
    false⟩

def «wholeVersion.Cmp.is__eq» : Def :=
  ⟨"Cmp.is__eq",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "EQ" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Cmp.is__gt» : Def :=
  ⟨"Cmp.is__gt",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "GT" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Cmp.is__le» : Def :=
  ⟨"Cmp.is__le",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "GT" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Cmp.is__lt» : Def :=
  ⟨"Cmp.is__lt",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "LT" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Defs.Found» : Def :=
  ⟨"Defs.Found",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Ref "Unit") Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Found.Def") (Term.Var 2)) (Term.Var 1))) (Term.Lam Quan.Q0 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Defs.Found") (Term.Var 3)) (Term.Var 1)))) Term.Efq))))) Term.Efq)))),
    false⟩

def «wholeVersion.Either» : Def :=
  ⟨"Either",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.Typ (Term.Min (Term.Var 3) (Term.Var 2))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Inl", "Inr"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Either.arms") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))))),
    false⟩

def «wholeVersion.Either.arms» : Def :=
  ⟨"Either.arms",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q1 (Term.Enu ["Inl", "Inr"]) (Term.Typ (Term.Min (Term.Var 4) (Term.Var 3)))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Inl" (Term.Sig Quan.Q1 (Term.Var 1) (Term.Enu ["()"])) (Term.Mat "Inr" (Term.Sig Quan.Q1 (Term.Var 0) (Term.Enu ["()"])) Term.Efq)))))),
    false⟩

def «wholeVersion.Empty» : Def :=
  ⟨"Empty",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu []) (Term.App Quan.Q1 (Term.Ref "Empty.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Empty.arms» : Def :=
  ⟨"Empty.arms",
    (Term.All Quan.Q1 (Term.Enu []) (Term.Typ (Term.Lab "Q2"))),
    Term.Efq,
    false⟩

def «wholeVersion.Found.Def» : Def :=
  ⟨"Found.Def",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Proven") (Term.Var 1)) (Term.Var 0))) (Term.Lam Quan.Q0 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.count") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))) (Term.Ref "Nat")))))),
    false⟩

def «wholeVersion.Law.Found» : Def :=
  ⟨"Law.Found",
    (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bytes")) (Term.All Quan.Q1 (Term.Ref "Bytes") (Term.Ref "Bytes")))) (Term.Typ (Term.Lab "Q1"))),
    (Term.Lam Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bytes")) (Term.All Quan.Q1 (Term.Ref "Bytes") (Term.All Quan.Q1 (Term.Ref "Instance") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Question")) (Term.All Quan.Q1 (Term.Ref "ImpliedVerdict") (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Sent.after") (Term.App Quan.Q1 (Term.Ref "Cmds.read") (Term.Var 4))) (Term.Tup Quan.Q1 (Term.Lab "Sent.bytes") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Sent.asked") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) (Term.Ref "Sent")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Page.Found") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Reply.read") (Term.Var 5)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Var 9) (Term.Var 8)) (Term.Var 7)) (Term.Var 6)))) (Term.Var 1)) (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Asks") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Instance.fill") (Term.Var 7)) (Term.Var 2))) (Term.Var 6)) (Term.Var 3)) (Term.Var 0)) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Found.Def") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Instance.fill") (Term.Var 8)) (Term.Var 3))) (Term.Var 1))))))))))))))),
    false⟩

def «wholeVersion.Law.Whole» : Def :=
  ⟨"Law.Whole",
    (Term.Typ (Term.Lab "Q1")),
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Defs.Found") (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Defs.names") (Term.Var 0))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.Good") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Var 1))) (Term.Lam Quan.Q0 (Term.App Quan.Q1 (Term.Ref "Defs.Distinct") (Term.Var 2)))))),
    false⟩

def «wholeVersion.List» : Def :=
  ⟨"List",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.Typ (Term.Var 1)))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Nil", "Con"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.arms") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «wholeVersion.List.append» : Def :=
  ⟨"List.append",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 1)) (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 2)) (Term.Var 1)) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 3)) (Term.Var 2)))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Var 4)) (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))))) Term.Efq))))),
    false⟩

def «wholeVersion.List.arms» : Def :=
  ⟨"List.arms",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.Enu ["Nil", "Con"]) (Term.Typ (Term.Var 2))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Nil" (Term.Enu ["()"]) (Term.Mat "Con" (Term.Sig Quan.Q1 (Term.Var 0) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 2)) (Term.Var 1)) (Term.Enu ["()"]))) Term.Efq)))),
    false⟩

def «wholeVersion.List.get» : Def :=
  ⟨"List.get",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 1)) (Term.Var 0)) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Var 3)) (Term.Var 2)))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.get") (Term.Var 4)) (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))))) Term.Efq))))),
    false⟩

def «wholeVersion.List.length» : Def :=
  ⟨"List.length",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 1)) (Term.Var 0)) (Term.Ref "Nat")))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.length") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))))) Term.Efq))))),
    false⟩

def «wholeVersion.Maybe» : Def :=
  ⟨"Maybe",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.Typ (Term.Var 1)))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["None", "Some"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.arms") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «wholeVersion.Maybe.arms» : Def :=
  ⟨"Maybe.arms",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.Enu ["None", "Some"]) (Term.Typ (Term.Var 2))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "None" (Term.Enu ["()"]) (Term.Mat "Some" (Term.Sig Quan.Q1 (Term.Var 0) (Term.Enu ["()"])) Term.Efq)))),
    false⟩

def «wholeVersion.Maybe.map» : Def :=
  ⟨"Maybe.map",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Var 1) (Term.Var 1)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Var 3)) (Term.Var 2)) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Var 4)) (Term.Var 2))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Var 1) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) Term.Efq))))))),
    false⟩

def «wholeVersion.Names.Def» : Def :=
  ⟨"Names.Def",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Asked")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Ref "Empty")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Asked" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Either") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Eql (Term.Var 3) (Term.Tup Quan.Q1 (Term.Lab "Position") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Claim.Proven") (Term.Lab "()")) (Term.Lab "()")))) (Term.Ref "Position"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Names.Def") (Term.Var 1)) (Term.Var 0)))) Term.Efq))) Term.Efq))))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Nat» : Def :=
  ⟨"Nat",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Zero", "Succ"]) (Term.App Quan.Q1 (Term.Ref "Nat.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Nat.add» : Def :=
  ⟨"Nat.add",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Nat.arms» : Def :=
  ⟨"Nat.arms",
    (Term.All Quan.Q1 (Term.Enu ["Zero", "Succ"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Zero" (Term.Enu ["()"]) (Term.Mat "Succ" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Enu ["()"])) Term.Efq)),
    false⟩

def «wholeVersion.Nat.cmp» : Def :=
  ⟨"Nat.cmp",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Cmp"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()")) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "LT") (Term.Lab "()")) Term.Efq))) Term.Efq))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.cmp") (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Nat.double» : Def :=
  ⟨"Nat.double",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Nat")),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.double") (Term.Var 0)) (Term.Lab "()"))) (Term.Lab "()"))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Nat.is__eq» : Def :=
  ⟨"Nat.is__eq",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__eq") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «wholeVersion.Nat.is__gt» : Def :=
  ⟨"Nat.is__gt",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__gt") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «wholeVersion.Nat.is__le» : Def :=
  ⟨"Nat.is__le",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__le") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «wholeVersion.Nat.is__lt» : Def :=
  ⟨"Nat.is__lt",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__lt") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «wholeVersion.Nat.sub» : Def :=
  ⟨"Nat.sub",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.sub") (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Page.Found» : Def :=
  ⟨"Page.Found",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Reply")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.Typ (Term.Lab "Q1"))))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Reply" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q1 (Term.Ref "Rows.Say") (Term.Var 4)) (Term.Lam Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Row.gives") (Term.Var 0)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Verdict.Found") (Term.Lab "()")))) (Term.Lam Quan.Q0 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Row.world") (Term.Var 1)) (Term.Var 3)) (Term.Var 2)))))))) Term.Efq) Term.Efq))))))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Ref "Empty"))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Question.Names» : Def :=
  ⟨"Question.Names",
    (Term.All Quan.Q1 (Term.Ref "Question") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Prj (Term.Mat "Question" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Names.Def") (Term.Var 2)) (Term.Var 0))) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.Sigma» : Def :=
  ⟨"Sigma",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q0 (Term.All Quan.Q0 (Term.Var 0) (Term.Typ (Term.Var 2))) (Term.Typ (Term.Min (Term.Var 3) (Term.Var 2))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Tuple"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma.arms") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))))),
    false⟩

def «wholeVersion.Sigma.arms» : Def :=
  ⟨"Sigma.arms",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q0 (Term.All Quan.Q0 (Term.Var 0) (Term.Typ (Term.Var 2))) (Term.All Quan.Q1 (Term.Enu ["Tuple"]) (Term.Typ (Term.Min (Term.Var 4) (Term.Var 3)))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Tuple" (Term.Sig Quan.Q1 (Term.Var 1) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.Var 1) (Term.Var 0)) (Term.Enu ["()"]))) Term.Efq))))),
    false⟩

def «wholeVersion.U32» : Def :=
  ⟨"U32",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["U32"]) (Term.App Quan.Q1 (Term.Ref "U32.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.U32.arms» : Def :=
  ⟨"U32.arms",
    (Term.All Quan.Q1 (Term.Enu ["U32"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "U32" (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 32)) (Term.Enu ["()"])) Term.Efq),
    false⟩

def «wholeVersion.U32.cmp» : Def :=
  ⟨"U32.cmp",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Cmp"))),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.cmp") (Form.nat 32)) (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq)) Term.Efq))) Term.Efq)),
    false⟩

def «wholeVersion.U32.from__nat» : Def :=
  ⟨"U32.from__nat",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "U32")),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Ref "U32.lit0") Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "U32.inc") (Term.App Quan.Q1 (Term.Ref "U32.from__nat") (Term.Var 0))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.U32.inc» : Def :=
  ⟨"U32.inc",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "U32")),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.inc") (Form.nat 32)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) Term.Efq)),
    false⟩

def «wholeVersion.U32.is__eq» : Def :=
  ⟨"U32.is__eq",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__eq") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «wholeVersion.U32.is__lt» : Def :=
  ⟨"U32.is__lt",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__lt") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «wholeVersion.U32.is__zero» : Def :=
  ⟨"U32.is__zero",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Bool")),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit0"))),
    false⟩

def «wholeVersion.U32.lit0» : Def :=
  ⟨"U32.lit0",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 0) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit1» : Def :=
  ⟨"U32.lit1",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 1) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit103» : Def :=
  ⟨"U32.lit103",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 103) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit104» : Def :=
  ⟨"U32.lit104",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 104) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit108» : Def :=
  ⟨"U32.lit108",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 108) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit109» : Def :=
  ⟨"U32.lit109",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 109) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit111» : Def :=
  ⟨"U32.lit111",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 111) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit112» : Def :=
  ⟨"U32.lit112",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 112) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit114» : Def :=
  ⟨"U32.lit114",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 114) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit116» : Def :=
  ⟨"U32.lit116",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 116) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit117» : Def :=
  ⟨"U32.lit117",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 117) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit120» : Def :=
  ⟨"U32.lit120",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 120) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit253» : Def :=
  ⟨"U32.lit253",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 253) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit254» : Def :=
  ⟨"U32.lit254",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 254) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit255» : Def :=
  ⟨"U32.lit255",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 255) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit48» : Def :=
  ⟨"U32.lit48",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 48) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit49» : Def :=
  ⟨"U32.lit49",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 49) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit50» : Def :=
  ⟨"U32.lit50",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 50) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit63» : Def :=
  ⟨"U32.lit63",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 63) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit66» : Def :=
  ⟨"U32.lit66",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 66) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit69» : Def :=
  ⟨"U32.lit69",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 69) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit73» : Def :=
  ⟨"U32.lit73",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 73) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit79» : Def :=
  ⟨"U32.lit79",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 79) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit80» : Def :=
  ⟨"U32.lit80",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 80) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit81» : Def :=
  ⟨"U32.lit81",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 81) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit8388608» : Def :=
  ⟨"U32.lit8388608",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 8388608) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit98» : Def :=
  ⟨"U32.lit98",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 98) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.lit99» : Def :=
  ⟨"U32.lit99",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 99) (Term.Lab "()"))),
    false⟩

def «wholeVersion.U32.or» : Def :=
  ⟨"U32.or",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "U32"))),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.or") (Form.nat 32)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) Term.Efq)) Term.Efq))) Term.Efq)),
    false⟩

def «wholeVersion.U32.shl» : Def :=
  ⟨"U32.shl",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "U32")),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.shl") (Form.nat 32)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) Term.Efq)),
    false⟩

def «wholeVersion.U32.shln» : Def :=
  ⟨"U32.shln",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "U32"))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Var 0) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "U32.shl") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.shln") (Term.Var 1)) (Term.Var 0))) Term.Efq))) Term.Efq)))),
    false⟩

def «wholeVersion.U32.to__nat» : Def :=
  ⟨"U32.to__nat",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Nat")),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.to__nat") (Form.nat 32)) (Term.Var 0)) Term.Efq))) Term.Efq)),
    false⟩

def «wholeVersion.Unit» : Def :=
  ⟨"Unit",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Unit"]) (Term.App Quan.Q1 (Term.Ref "Unit.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Unit.arms» : Def :=
  ⟨"Unit.arms",
    (Term.All Quan.Q1 (Term.Enu ["Unit"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Unit" (Term.Enu ["()"]) Term.Efq),
    false⟩

def «wholeVersion.Word» : Def :=
  ⟨"Word",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Typ (Term.Lab "Q2"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Ref "Word.Nil") Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q0 (Term.Ref "Word.Con") (Term.Var 0)) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Word.Con» : Def :=
  ⟨"Word.Con",
    (Term.All Quan.Q0 (Term.Ref "Nat") (Term.Typ (Term.Lab "Q2"))),
    (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["WCon"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Word.Con.arms") (Term.Var 1)) (Term.Var 0)))),
    false⟩

def «wholeVersion.Word.Con.arms» : Def :=
  ⟨"Word.Con.arms",
    (Term.All Quan.Q0 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Enu ["WCon"]) (Term.Typ (Term.Lab "Q2")))),
    (Term.Lam Quan.Q0 (Term.Mat "WCon" (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.Enu ["()"]))) Term.Efq)),
    false⟩

def «wholeVersion.Word.Nil» : Def :=
  ⟨"Word.Nil",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["WNil"]) (Term.App Quan.Q1 (Term.Ref "Word.Nil.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Word.Nil.arms» : Def :=
  ⟨"Word.Nil.arms",
    (Term.All Quan.Q1 (Term.Enu ["WNil"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "WNil" (Term.Enu ["()"]) Term.Efq),
    false⟩

def «wholeVersion.Word.cmp» : Def :=
  ⟨"Word.cmp",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.Ref "Cmp")))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()")))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.cmp.fin") (Term.Var 3)) (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.cmp") (Term.Var 4)) (Term.Var 2)) (Term.Var 0))) Term.Efq))))) Term.Efq)) Term.Efq))))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Word.cmp.fin» : Def :=
  ⟨"Word.cmp.fin",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Cmp")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "LT" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "LT") (Term.Lab "()")) Term.Efq) (Term.Mat "EQ" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.cmp") (Term.Var 1)) (Term.Var 0)) Term.Efq) (Term.Mat "GT" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) Term.Efq) Term.Efq)))))),
    false⟩

def «wholeVersion.Word.inc» : Def :=
  ⟨"Word.inc",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) Term.Efq))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.inc") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))) Term.Efq) Term.Efq)))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Word.or» : Def :=
  ⟨"Word.or",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 2))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()")))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or") (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.or") (Term.Var 4)) (Term.Var 2)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq)) Term.Efq))))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Word.shl» : Def :=
  ⟨"Word.shl",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.shl.put") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Word.shl.put» : Def :=
  ⟨"Word.shl.put",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 2))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()")))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.shl.put") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Word.to__nat» : Def :=
  ⟨"Word.to__nat",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Nat.double") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.to__nat") (Term.Var 1)) (Term.Var 0))) Term.Efq))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.double") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.to__nat") (Term.Var 1)) (Term.Var 0))) (Term.Lab "()"))) Term.Efq))) Term.Efq) Term.Efq)))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Word.zero» : Def :=
  ⟨"Word.zero",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()")) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.zero") (Term.Var 0)) (Term.Lab "()")))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Book.read» : Def :=
  ⟨"Book.read",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.go") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))),
    false⟩

def «wholeVersion.Book.read.all» : Def :=
  ⟨"Book.read.all",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.quan" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.ann» : Def :=
  ⟨"Book.read.ann",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Ann") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.app» : Def :=
  ⟨"Book.read.app",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.quan" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.byte» : Def :=
  ⟨"Book.read.byte",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item"))))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.name" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.name") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))),
    false⟩

def «wholeVersion.Book.read.def» : Def :=
  ⟨"Book.read.def",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.bool" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.name" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.def") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()")))))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.defs» : Def :=
  ⟨"Book.read.defs",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.def" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.defs" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.defs") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.done» : Def :=
  ⟨"Book.read.done",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.defs" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.enu» : Def :=
  ⟨"Book.read.enu",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.names" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.eql» : Def :=
  ⟨"Book.read.eql",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.go» : Def :=
  ⟨"Book.read.go",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.done") (Term.Var 0))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.go") (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.step") (Term.Var 0)) (Term.Var 3)) (Term.Var 2)))) Term.Efq) Term.Efq))))) Term.Efq)))))) Term.Efq))),
    false⟩

def «wholeVersion.Book.read.lab» : Def :=
  ⟨"Book.read.lab",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.name" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.lam» : Def :=
  ⟨"Book.read.lam",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.quan" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Lam") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.let» : Def :=
  ⟨"Book.read.let",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.quan" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Let") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.mat» : Def :=
  ⟨"Book.read.mat",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.name" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Mat") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.min» : Def :=
  ⟨"Book.read.min",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Min") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.names» : Def :=
  ⟨"Book.read.names",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.name" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.names" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.names") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.prj» : Def :=
  ⟨"Book.read.prj",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Prj") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.ref» : Def :=
  ⟨"Book.read.ref",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.name" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Ref") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.rwt» : Def :=
  ⟨"Book.read.rwt",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Rwt") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.sig» : Def :=
  ⟨"Book.read.sig",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.quan" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Sig") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.step» : Def :=
  ⟨"Book.read.step",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item"))) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))))),
    (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.token") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.to__nat") (Form.nat 8)) (Term.Var 1))) (Term.Var 2)) (Term.Var 0)))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Book.read.succ» : Def :=
  ⟨"Book.read.succ",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.nat" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.nat") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.token» : Def :=
  ⟨"Book.read.token",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.quan") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Quan.Q0") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()"))))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.quan") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Quan.Q1") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()"))))) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.quan") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Quan.Q2") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()"))))) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.nat") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()"))))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.succ") (Term.Var 1)))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.name") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()"))))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.byte") (Term.Var 1)) (Term.Var 0)))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.names") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()"))))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.token8") (Term.Var 2)) (Term.Var 1)))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq))),
    false⟩

def «wholeVersion.Book.read.token16» : Def :=
  ⟨"Book.read.token16",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item"))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.ann") (Term.Var 0))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.let") (Term.Var 0))) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.typ") (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.min") (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.all") (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.lam") (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.app") (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.sig") (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.token24") (Term.Var 1)) (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq))),
    false⟩

def «wholeVersion.Book.read.token24» : Def :=
  ⟨"Book.read.token24",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item"))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.tup") (Term.Var 0))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.prj") (Term.Var 0))) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.enu") (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.lab") (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.mat") (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Efq") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.eql") (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Rfl") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.token32") (Term.Var 1)) (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq))),
    false⟩

def «wholeVersion.Book.read.token32» : Def :=
  ⟨"Book.read.token32",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item"))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.rwt") (Term.Var 0))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Book.read.token8» : Def :=
  ⟨"Book.read.token8",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item"))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.names") (Term.Var 0))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.bool") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.bool") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.defs") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.defs") (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.def") (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.var") (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.ref") (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.token16") (Term.Var 1)) (Term.Var 0))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq)))) Term.Efq))),
    false⟩

def «wholeVersion.Book.read.tup» : Def :=
  ⟨"Book.read.tup",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.quan" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.typ» : Def :=
  ⟨"Book.read.typ",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.term" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Book.read.var» : Def :=
  ⟨"Book.read.var",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Item.nat" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Item.term") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Def» : Def :=
  ⟨"Def",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Def"]) (Term.App Quan.Q1 (Term.Ref "Def.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Def.arms» : Def :=
  ⟨"Def.arms",
    (Term.All Quan.Q1 (Term.Enu ["Def"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Def" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Enu ["()"]))))) Term.Efq),
    false⟩

def «wholeVersion.Item» : Def :=
  ⟨"Item",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Item.quan", "Item.nat", "Item.name", "Item.names", "Item.bool", "Item.term", "Item.def", "Item.defs"]) (Term.App Quan.Q1 (Term.Ref "Item.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Item.arms» : Def :=
  ⟨"Item.arms",
    (Term.All Quan.Q1 (Term.Enu ["Item.quan", "Item.nat", "Item.name", "Item.names", "Item.bool", "Item.term", "Item.def", "Item.defs"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Item.quan" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Enu ["()"])) (Term.Mat "Item.nat" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Enu ["()"])) (Term.Mat "Item.name" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])) (Term.Mat "Item.names" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Enu ["()"])) (Term.Mat "Item.bool" (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Enu ["()"])) (Term.Mat "Item.term" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])) (Term.Mat "Item.def" (Term.Sig Quan.Q1 (Term.Ref "Def") (Term.Enu ["()"])) (Term.Mat "Item.defs" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.Enu ["()"])) Term.Efq)))))))),
    false⟩

def «wholeVersion.Quan» : Def :=
  ⟨"Quan",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Quan.Q0", "Quan.Q1", "Quan.Q2"]) (Term.App Quan.Q1 (Term.Ref "Quan.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Quan.arms» : Def :=
  ⟨"Quan.arms",
    (Term.All Quan.Q1 (Term.Enu ["Quan.Q0", "Quan.Q1", "Quan.Q2"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Quan.Q0" (Term.Enu ["()"]) (Term.Mat "Quan.Q1" (Term.Enu ["()"]) (Term.Mat "Quan.Q2" (Term.Enu ["()"]) Term.Efq))),
    false⟩

def «wholeVersion.Term» : Def :=
  ⟨"Term",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Term.Var", "Term.Ref", "Term.Ann", "Term.Let", "Term.Typ", "Term.Min", "Term.All", "Term.Lam", "Term.App", "Term.Sig",
 "Term.Tup", "Term.Prj", "Term.Enu", "Term.Lab", "Term.Mat", "Term.Efq", "Term.Eql", "Term.Rfl", "Term.Rwt"]) (Term.App Quan.Q1 (Term.Ref "Term.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Term.arms» : Def :=
  ⟨"Term.arms",
    (Term.All Quan.Q1 (Term.Enu ["Term.Var", "Term.Ref", "Term.Ann", "Term.Let", "Term.Typ", "Term.Min", "Term.All", "Term.Lam", "Term.App", "Term.Sig",
 "Term.Tup", "Term.Prj", "Term.Enu", "Term.Lab", "Term.Mat", "Term.Efq", "Term.Eql", "Term.Rfl", "Term.Rwt"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Term.Var" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Enu ["()"])) (Term.Mat "Term.Ref" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])) (Term.Mat "Term.Ann" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"]))) (Term.Mat "Term.Let" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])))) (Term.Mat "Term.Typ" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])) (Term.Mat "Term.Min" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"]))) (Term.Mat "Term.All" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])))) (Term.Mat "Term.Lam" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"]))) (Term.Mat "Term.App" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])))) (Term.Mat "Term.Sig" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])))) (Term.Mat "Term.Tup" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])))) (Term.Mat "Term.Prj" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])) (Term.Mat "Term.Enu" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Enu ["()"])) (Term.Mat "Term.Lab" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])) (Term.Mat "Term.Mat" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])))) (Term.Mat "Term.Efq" (Term.Enu ["()"]) (Term.Mat "Term.Eql" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])))) (Term.Mat "Term.Rfl" (Term.Enu ["()"]) (Term.Mat "Term.Rwt" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])))) Term.Efq))))))))))))))))))),
    false⟩

def «wholeVersion.Arg» : Def :=
  ⟨"Arg",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Arg"]) (Term.App Quan.Q1 (Term.Ref "Arg.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Arg.arms» : Def :=
  ⟨"Arg.arms",
    (Term.All Quan.Q1 (Term.Enu ["Arg"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Arg" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «wholeVersion.Book.get» : Def :=
  ⟨"Book.get",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Def")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.get.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 5)) (Term.Var 0))) (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Book.get") (Term.Var 1)) (Term.Var 0)))) Term.Efq))) Term.Efq))))))))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Book.get.if» : Def :=
  ⟨"Book.get.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Def") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Def"))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Env.sub» : Def :=
  ⟨"Env.sub",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Term"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Var 1) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Env.sub") (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Quan.fld» : Def :=
  ⟨"Quan.fld",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.All Quan.Q1 (Term.Ref "Quan") (Term.Ref "Quan"))),
    (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Quan.Q0") (Term.Lab "()"))) Term.Efq) (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Quan.Q2") (Term.Lab "()"))) Term.Efq) Term.Efq)))),
    false⟩

def «wholeVersion.Quan.live» : Def :=
  ⟨"Quan.live",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) Term.Efq)))),
    false⟩

def «wholeVersion.Quan.lives__as» : Def :=
  ⟨"Quan.lives__as",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.All Quan.Q1 (Term.Ref "Quan") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))))))),
    false⟩

def «wholeVersion.Quan.name» : Def :=
  ⟨"Quan.name",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit81")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit48")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq) (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit81")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit49")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq) (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit81")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit50")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq) Term.Efq)))),
    false⟩

def «wholeVersion.Term.args» : Def :=
  ⟨"Term.args",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Arg")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Arg")))),
    (Term.Prj (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.args") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Arg") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0)))))),
    false⟩

def «wholeVersion.Term.head» : Def :=
  ⟨"Term.head",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term")),
    (Term.Prj (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Term.head") (Term.Var 1)) Term.Efq))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Var 1) (Term.Var 0)))))),
    false⟩

def «wholeVersion.Term.inst» : Def :=
  ⟨"Term.inst",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))),
    false⟩

def «wholeVersion.Term.lift» : Def :=
  ⟨"Term.lift",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Term")))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Env.sub") (Term.Var 1)) (Term.Var 0))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.lift.at") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__lt") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) (Term.Var 0)) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Env.sub") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.sub") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))) Term.Efq))) Term.Efq)))),
    false⟩

def «wholeVersion.Term.lift.at» : Def :=
  ⟨"Term.lift.at",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Term.shift» : Def :=
  ⟨"Term.shift",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Term")))),
    (Term.Prj (Term.Mat "Term.Var" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.shift.at") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__lt") (Term.Var 2)) (Term.Var 0))) (Term.Var 2)) (Term.Var 1)) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Ref" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Ref") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Ann" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Ann") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))))) Term.Efq))))) (Term.Mat "Term.Let" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Let") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Typ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Min") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))))) Term.Efq))))) (Term.Mat "Term.All" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Lam" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Lam") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))))) Term.Efq))))) (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Sig" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Sig") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Tup" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Prj" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Prj") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Enu" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Mat") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Efq") (Term.Lab "()")))) Term.Efq) (Term.Mat "Term.Eql" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 4)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Rfl" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Rfl") (Term.Lab "()")))) Term.Efq) (Term.Mat "Term.Rwt" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Rwt") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 4)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) Term.Efq)))))))))))))))))))),
    false⟩

def «wholeVersion.Term.shift.at» : Def :=
  ⟨"Term.shift.at",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Nat")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 1))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.Var 1)) (Term.Var 0)))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Term.subst» : Def :=
  ⟨"Term.subst",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Term")))),
    (Term.Prj (Term.Mat "Term.Var" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Term.lift") (Term.Var 1)) (Term.Var 0)) (Term.Var 2)))) Term.Efq))) (Term.Mat "Term.Ref" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Ref") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Ann" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Ann") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))))) Term.Efq))))) (Term.Mat "Term.Let" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Let") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Typ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Min") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))))) Term.Efq))))) (Term.Mat "Term.All" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Lam" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Lam") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))))) Term.Efq))))) (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Sig" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Sig") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Tup" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Prj" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Prj") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Enu" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Mat") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Efq") (Term.Lab "()")))) Term.Efq) (Term.Mat "Term.Eql" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 4)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Rfl" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Rfl") (Term.Lab "()")))) Term.Efq) (Term.Mat "Term.Rwt" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Rwt") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 4)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) Term.Efq)))))))))))))))))))),
    false⟩

def «wholeVersion.Term.takes» : Def :=
  ⟨"Term.takes",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Term.Lam" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq))))) (Term.Mat "Term.Prj" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq))) (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq))))))) (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))))))))),
    false⟩

def «wholeVersion.Byte.from__u32» : Def :=
  ⟨"Byte.from__u32",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.low") (Form.nat 8)) (Form.nat 24)) (Term.Var 0)) Term.Efq))) Term.Efq)),
    false⟩

def «wholeVersion.Byte.is__eq» : Def :=
  ⟨"Byte.is__eq",
    (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__eq") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.cmp") (Form.nat 8)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «wholeVersion.Byte.to__u32» : Def :=
  ⟨"Byte.to__u32",
    (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.Ref "U32")),
    (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.pad") (Form.nat 8)) (Form.nat 24)) (Term.Var 0)) (Term.Lab "()")))),
    false⟩

def «wholeVersion.Name.is__eq» : Def :=
  ⟨"Name.is__eq",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.is__eq") (Term.Var 3)) (Term.Var 1))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 2)) (Term.Var 0))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Word.low» : Def :=
  ⟨"Word.low",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.Var 1)) (Term.Var 0))) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 2))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()")))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.low") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Word.pad» : Def :=
  ⟨"Word.pad",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.Var 2)) (Term.Var 1)))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.zero") (Term.Var 1)))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.pad") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Conv» : Def :=
  ⟨"Conv",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Conv"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Conv.arms") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))),
    false⟩

def «wholeVersion.Conv.arms» : Def :=
  ⟨"Conv.arms",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Enu ["Conv"]) (Term.Typ (Term.Lab "Q1")))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Conv" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pars") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pars") (Term.Var 4)) (Term.Var 2)) (Term.Var 1)) (Term.Enu ["()"])))) Term.Efq)))),
    false⟩

def «wholeVersion.Ctx.get» : Def :=
  ⟨"Ctx.get",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Term")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Ctx.get") (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Def.Typed» : Def :=
  ⟨"Def.Typed",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Def") (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Def.Typed"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Def.Typed.arms") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «wholeVersion.Def.Typed.arms» : Def :=
  ⟨"Def.Typed.arms",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Def") (Term.All Quan.Q1 (Term.Enu ["Def.Typed"]) (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Def.Typed" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) (Term.Var 2)) (Term.Ref "Term.T1")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) (Term.Var 2)) (Term.Var 3)) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))))) (Term.Ref "Def")) (Term.Enu ["()"]))))))))) Term.Efq))),
    false⟩

def «wholeVersion.Fits» : Def :=
  ⟨"Fits",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Fits.conv", "Fits.typ", "Fits.enu", "Fits.all", "Fits.trans"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Fits.arms") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))),
    false⟩

def «wholeVersion.Fits.arms» : Def :=
  ⟨"Fits.arms",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Enu ["Fits.conv", "Fits.typ", "Fits.enu", "Fits.all", "Fits.trans"]) (Term.Typ (Term.Lab "Q1")))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Fits.conv" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Conv") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Enu ["()"])) (Term.Mat "Fits.typ" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Conv") (Term.Var 5)) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.Ref "Term.quan") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q2") (Term.Lab "()")))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Conv") (Term.Var 6)) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.Ref "Term.quan") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q2") (Term.Lab "()")))))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))))) (Term.Mat "Fits.enu" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.within") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))))) (Term.Mat "Fits.all" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Fits") (Term.Var 7)) (Term.Var 1)) (Term.Var 3)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Fits") (Term.Var 8)) (Term.Var 3)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Fits.trans" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Fits") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Fits") (Term.Var 4)) (Term.Var 1)) (Term.Var 2)) (Term.Enu ["()"])))) Term.Efq)))))))),
    false⟩

def «wholeVersion.Names.erase» : Def :=
  ⟨"Names.erase",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Names.erase.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 2)) (Term.Var 0))) (Term.Var 2)) (Term.Var 1)) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.erase") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Names.erase.if» : Def :=
  ⟨"Names.erase.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 1)))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Names.has» : Def :=
  ⟨"Names.has",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.has") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Names.quans» : Def :=
  ⟨"Names.quans",
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.name") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q0") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.name") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q1") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.name") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q2") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))),
    false⟩

def «wholeVersion.Names.within» : Def :=
  ⟨"Names.within",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.has") (Term.Var 0)) (Term.Var 2))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.within") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Par» : Def :=
  ⟨"Par",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Par.var", "Par.ref", "Par.ann", "Par.lett", "Par.typ", "Par.min", "Par.all", "Par.lam", "Par.app", "Par.sig",
 "Par.tup", "Par.prj", "Par.enu", "Par.lab", "Par.mat", "Par.efq", "Par.eql", "Par.rfl", "Par.rwt", "Par.delta",
 "Par.unann", "Par.unlet", "Par.beta", "Par.split", "Par.hit", "Par.miss", "Par.cast", "Par.meet"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par.arms") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))),
    false⟩

def «wholeVersion.Par.arms» : Def :=
  ⟨"Par.arms",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Enu ["Par.var", "Par.ref", "Par.ann", "Par.lett", "Par.typ", "Par.min", "Par.all", "Par.lam", "Par.app", "Par.sig",
 "Par.tup", "Par.prj", "Par.enu", "Par.lab", "Par.mat", "Par.efq", "Par.eql", "Par.rfl", "Par.rwt", "Par.delta",
 "Par.unann", "Par.unlet", "Par.beta", "Par.split", "Par.hit", "Par.miss", "Par.cast", "Par.meet"]) (Term.Typ (Term.Lab "Q1")))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Par.var" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))) (Term.Mat "Par.ref" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Ref") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Ref") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))) (Term.Mat "Par.ann" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 6)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Ann") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Ann") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))) (Term.Mat "Par.lett" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Let") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Let") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Par.typ" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 4)) (Term.Var 1)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))))) (Term.Mat "Par.min" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 6)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Min") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Min") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))) (Term.Mat "Par.all" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Par.lam" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 6)) (Term.Var 1)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Quan.lams__as") (Term.Var 3)) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Lam") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Lam") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))) (Term.Mat "Par.app" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Par.sig" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Sig") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Sig") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Par.tup" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Par.prj" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 4)) (Term.Var 1)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Prj") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Prj") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))))) (Term.Mat "Par.enu" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))) (Term.Mat "Par.lab" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))) (Term.Mat "Par.mat" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Mat") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Mat") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Par.efq" (Term.Sig Quan.Q1 (Term.Eql (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Term.Efq") (Term.Lab "()")) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Term.Efq") (Term.Lab "()")) (Term.Ref "Term")) (Term.Enu ["()"]))) (Term.Mat "Par.eql" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 5)) (Term.Var 4)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 9)) (Term.Var 4)) (Term.Var 3)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 10)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 10) (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 10) (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))))) (Term.Mat "Par.rfl" (Term.Sig Quan.Q1 (Term.Eql (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Term.Rfl") (Term.Lab "()")) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Term.Rfl") (Term.Lab "()")) (Term.Ref "Term")) (Term.Enu ["()"]))) (Term.Mat "Par.rwt" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 5)) (Term.Var 4)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 9)) (Term.Var 4)) (Term.Var 3)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 10)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 10) (Term.Tup Quan.Q1 (Term.Lab "Term.Rwt") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 10) (Term.Tup Quan.Q1 (Term.Lab "Term.Rwt") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))))) (Term.Mat "Par.delta" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Book.get") (Term.Var 6)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Def"))) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Ref") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))))))) (Term.Mat "Par.unann" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 4)) (Term.Var 1)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Ann") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Enu ["()"]))))) (Term.Mat "Par.unlet" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Let") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.Var 3)) (Term.Var 5)) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Par.beta" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 9)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 9) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Lam") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 9) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.Var 5)) (Term.Var 3)) (Term.Ref "Term")) (Term.Enu ["()"]))))))))))) (Term.Mat "Par.split" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 10)) (Term.Var 5)) (Term.Var 4)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 11)) (Term.Var 4)) (Term.Var 3)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 12)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 12) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 10) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Prj") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 9) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 12) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 11) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.fld") (Term.Var 10)) (Term.Var 11)) (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))))))) (Term.Mat "Par.hit" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 6)) (Term.Var 1)) (Term.Var 4)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 6) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Mat") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"]))))))) (Term.Mat "Par.miss" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 1)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 5)) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 9) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Mat") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Lab "()"))) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 9) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Lab "()"))) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))))) (Term.Mat "Par.cast" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 4)) (Term.Var 0)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Rwt") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Rfl") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"]))))) (Term.Mat "Par.meet" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 6)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Min") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Term.qmin") (Term.Var 5)) (Term.Var 3)) (Term.Ref "Term")) (Term.Enu ["()"]))))))))) Term.Efq))))))))))))))))))))))))))))))),
    false⟩

def «wholeVersion.Pars» : Def :=
  ⟨"Pars",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Pars.refl", "Pars.step"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pars.arms") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))),
    false⟩

def «wholeVersion.Pars.arms» : Def :=
  ⟨"Pars.arms",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Enu ["Pars.refl", "Pars.step"]) (Term.Typ (Term.Lab "Q1")))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Pars.refl" (Term.Sig Quan.Q1 (Term.Eql (Term.Var 1) (Term.Var 0) (Term.Ref "Term")) (Term.Enu ["()"])) (Term.Mat "Pars.step" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pars") (Term.Var 4)) (Term.Var 1)) (Term.Var 2)) (Term.Enu ["()"])))) Term.Efq))))),
    false⟩

def «wholeVersion.Quan.is__eq» : Def :=
  ⟨"Quan.is__eq",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.All Quan.Q1 (Term.Ref "Quan") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq) (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Prj (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq) (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Prj (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq) Term.Efq)))),
    false⟩

def «wholeVersion.Quan.lams__as» : Def :=
  ⟨"Quan.lams__as",
    (Term.All Quan.Q2 (Term.Ref "Quan") (Term.All Quan.Q2 (Term.Ref "Quan") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.is__eq") (Term.Var 1)) (Term.Var 0))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.is__eq") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Quan.lin") (Term.Var 0)))))),
    false⟩

def «wholeVersion.Quan.lin» : Def :=
  ⟨"Quan.lin",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.Ref "Quan")),
    (Term.Prj (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Quan.Q1") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Var 1) (Term.Var 0)))))),
    false⟩

def «wholeVersion.Term.T1» : Def :=
  ⟨"Term.T1",
    (Term.Ref "Term"),
    (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.quan") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q1") (Term.Lab "()"))) (Term.Lab "()"))),
    false⟩

def «wholeVersion.Term.T2» : Def :=
  ⟨"Term.T2",
    (Term.Ref "Term"),
    (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.quan") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q2") (Term.Lab "()"))) (Term.Lab "()"))),
    false⟩

def «wholeVersion.Term.at__pair» : Def :=
  ⟨"Term.at__pair",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 0)) (Form.nat 2)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))),
    false⟩

def «wholeVersion.Term.is__closed» : Def :=
  ⟨"Term.is__closed",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Term.Var" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__lt") (Term.Var 1)) (Term.Var 0))) Term.Efq))) (Term.Mat "Term.Ref" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq))) (Term.Mat "Term.Ann" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) (Term.Mat "Term.Let" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq))))))) (Term.Mat "Term.Typ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0))) Term.Efq))) (Term.Mat "Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) (Term.Mat "Term.All" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq))))))) (Term.Mat "Term.Lam" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) Term.Efq))))) (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Term.Sig" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq))))))) (Term.Mat "Term.Tup" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Term.Prj" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0))) Term.Efq))) (Term.Mat "Term.Enu" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq))) (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq))) (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) (Term.Mat "Term.Eql" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 3)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0)))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Term.Rfl" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) (Term.Mat "Term.Rwt" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 3)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Lab "()")))))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) Term.Efq)))))))))))))))))))),
    false⟩

def «wholeVersion.Term.is__quan» : Def :=
  ⟨"Term.is__quan",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Ref "Quan") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Quan.name") (Term.Var 0)))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))))))),
    false⟩

def «wholeVersion.Term.kindof» : Def :=
  ⟨"Term.kindof",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term"))),
    (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Ref "Term.T1")) Term.Efq) (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Ref "Term.T2")) Term.Efq) Term.Efq)))),
    false⟩

def «wholeVersion.Term.qmin» : Def :=
  ⟨"Term.qmin",
    (Term.All Quan.Q2 (Term.Ref "Term") (Term.All Quan.Q2 (Term.Ref "Term") (Term.Ref "Term"))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.qmin.pick") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.is__quan") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Quan.Q2") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.is__quan") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Quan.Q2") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.is__quan") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Quan.Q0") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.is__quan") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Quan.Q0") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.is__quan") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Quan.Q1") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.is__quan") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Quan.Q1") (Term.Lab "()"))))) (Term.Var 1)) (Term.Var 0)))),
    false⟩

def «wholeVersion.Term.qmin.pick» : Def :=
  ⟨"Term.qmin.pick",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term")))))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 1)))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.quan") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q0") (Term.Lab "()"))))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.quan") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q0") (Term.Lab "()")))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.quan") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q1") (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Min") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Term.quan» : Def :=
  ⟨"Term.quan",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.Ref "Term")),
    (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.name") (Term.Var 0)) (Term.Lab "()")))),
    false⟩

def «wholeVersion.Term.up» : Def :=
  ⟨"Term.up",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term")),
    (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")))),
    false⟩

def «wholeVersion.Typed» : Def :=
  ⟨"Typed",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.Typ (Term.Lab "Q1")))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Typed.var", "Typed.ref", "Typed.ann", "Typed.lett", "Typed.typ", "Typed.min", "Typed.all", "Typed.lam", "Typed.app",
 "Typed.sig", "Typed.tup", "Typed.prj", "Typed.enu", "Typed.lab", "Typed.mat", "Typed.efq", "Typed.eql", "Typed.rfl",
 "Typed.rwt", "Typed.conv"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed.arms") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))))),
    false⟩

def «wholeVersion.Typed.arms» : Def :=
  ⟨"Typed.arms",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Enu ["Typed.var", "Typed.ref", "Typed.ann", "Typed.lett", "Typed.typ", "Typed.min", "Typed.all", "Typed.lam", "Typed.app",
 "Typed.sig", "Typed.tup", "Typed.prj", "Typed.enu", "Typed.lab", "Typed.mat", "Typed.efq", "Typed.eql", "Typed.rfl",
 "Typed.rwt", "Typed.conv"]) (Term.Typ (Term.Lab "Q1"))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Typed.var" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Ctx.get") (Term.Var 4)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Term"))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))))) (Term.Mat "Typed.ref" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Book.get") (Term.Var 9)) (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Def"))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Ref") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 5)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Typed.ann" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 4)) (Term.Var 3)) (Term.Var 1)) (Term.Ref "Term.T1")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 5)) (Term.Var 4)) (Term.Var 1)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Ann") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Enu ["()"]))))) (Term.Mat "Typed.lett" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 7)) (Term.Var 6)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Typed.data") (Term.Var 8)) (Term.Var 7)) (Term.Var 4)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 9)) (Term.Var 8)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.Var 2)) (Term.Var 4))) (Term.Var 6)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Let") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))) (Term.Mat "Typed.typ" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 4)) (Term.Var 3)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Ref "Names.quans") (Term.Lab "()")))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 3) (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 3) (Term.Ref "Term.T1") (Term.Ref "Term")) (Term.Enu ["()"]))))) (Term.Mat "Typed.min" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 5)) (Term.Var 4)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Ref "Names.quans") (Term.Lab "()")))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 6)) (Term.Var 5)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Ref "Names.quans") (Term.Lab "()")))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 5) (Term.Tup Quan.Q1 (Term.Lab "Term.Min") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 5) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Ref "Names.quans") (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"]))))))) (Term.Mat "Typed.all" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 6)) (Term.Var 5)) (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.kindof") (Term.Var 2)) (Term.Ref "Term.T1"))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 7)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Lab "()"))))) (Term.Var 1)) (Term.Ref "Term.T1")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 6) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 6) (Term.Ref "Term.T1") (Term.Ref "Term")) (Term.Enu ["()"])))))))) (Term.Mat "Typed.lam" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.lives__as") (Term.Var 3)) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Typed.data") (Term.Var 9)) (Term.Var 8)) (Term.Var 5)) (Term.Var 3)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 10)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 9) (Term.Lab "()"))))) (Term.Var 2)) (Term.Var 3)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 9) (Term.Tup Quan.Q1 (Term.Lab "Term.Lam") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 9) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))))) (Term.Mat "Typed.app" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 8)) (Term.Var 7)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 9)) (Term.Var 8)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.Var 3)) (Term.Var 5)) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Typed.sig" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 7)) (Term.Var 6)) (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.kindof") (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 8)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 7) (Term.Lab "()"))))) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.up") (Term.Var 1)) (Term.Lab "()")))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Sig") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))) (Term.Mat "Typed.tup" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 8)) (Term.Var 7)) (Term.Var 3)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 9)) (Term.Var 8)) (Term.Var 3)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.Var 1)) (Term.Var 4))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Sig") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Typed.prj" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 10)) (Term.Var 9)) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.fld") (Term.Var 5)) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.at__pair") (Term.Var 5)) (Term.Var 1)) (Term.Lab "()"))))) (Term.Lab "()")))))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 9) (Term.Tup Quan.Q1 (Term.Lab "Term.Prj") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 9) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Sig") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))))) (Term.Mat "Typed.enu" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Ref "Term.T2") (Term.Ref "Term")) (Term.Enu ["()"])))) (Term.Mat "Typed.lab" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.has") (Term.Var 0)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))))) (Term.Mat "Typed.mat" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.has") (Term.Var 4)) (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 11)) (Term.Var 10)) (Term.Var 4)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Lab "()"))))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 12)) (Term.Var 11)) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.erase") (Term.Var 6)) (Term.Var 7)) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 11) (Term.Tup Quan.Q1 (Term.Lab "Term.Mat") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 11) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 10) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))))))) (Term.Mat "Typed.efq" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Efq") (Term.Lab "()")) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))) (Term.Mat "Typed.eql" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 6)) (Term.Var 5)) (Term.Var 0)) (Term.Ref "Term.T1")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 7)) (Term.Var 6)) (Term.Var 3)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 8)) (Term.Var 7)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Ref "Term.T2") (Term.Ref "Term")) (Term.Enu ["()"]))))))))) (Term.Mat "Typed.rfl" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Conv") (Term.Var 6)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 5) (Term.Tup Quan.Q1 (Term.Lab "Term.Rfl") (Term.Lab "()")) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 5) (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"]))))))) (Term.Mat "Typed.rwt" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 9)) (Term.Var 8)) (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 10)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.up") (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.up") (Term.Var 1)) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 9) (Term.Lab "()")))) (Term.Lab "()"))))) (Term.Var 5)) (Term.Ref "Term.T1")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Fits") (Term.Var 11)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.Var 6)) (Term.App Quan.Q1 (Term.Ref "Term.up") (Term.Var 7)))) (Term.Var 3))) (Term.Var 8)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 12)) (Term.Var 11)) (Term.Var 6)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.Var 7)) (Term.Tup Quan.Q1 (Term.Lab "Term.Rfl") (Term.Lab "()")))) (Term.Var 5))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 11) (Term.Tup Quan.Q1 (Term.Lab "Term.Rwt") (Term.Tup Quan.Q1 (Term.Var 9) (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 7) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))))) (Term.Mat "Typed.conv" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Fits") (Term.Var 5)) (Term.Var 1)) (Term.Var 2)) (Term.Enu ["()"])))) Term.Efq)))))))))))))))))))))))),
    false⟩

def «wholeVersion.Typed.data» : Def :=
  ⟨"Typed.data",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q1 (Term.Ref "Quan") (Term.All Quan.Q1 (Term.Ref "Term") (Term.Typ (Term.Lab "Q1")))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Ref "Term.T2"))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Ref "Unit")))))))),
    false⟩

def «wholeVersion.Arg.cmp» : Def :=
  ⟨"Arg.cmp",
    (Term.All Quan.Q2 (Term.Ref "Guard") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Arg") (Term.Ref "Cmp")))),
    (Term.Prj (Term.Mat "Guard" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Arg" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Arg.cmp.of") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cols.at") (Term.Var 5)) (Term.Var 2))) (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 1))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.cmp") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Guard.pat") (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()")))))))) (Term.Var 3))) (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()")))))))) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) (Term.Var 1)))) Term.Efq))))) Term.Efq))) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «wholeVersion.Arg.cmp.of» : Def :=
  ⟨"Arg.cmp.of",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Cmp")) (Term.Ref "Cmp")))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()")))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()"))))))) Term.Efq) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()"))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()"))))))) Term.Efq) Term.Efq) Term.Efq)))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")))))))),
    false⟩

def «wholeVersion.Arg.descend» : Def :=
  ⟨"Arg.descend",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Arg")) (Term.All Quan.Q2 (Term.Ref "Guard") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Cmp")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()")))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Arg.descend.pick") (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Arg.cmp") (Term.Var 1)) (Term.Var 0)) (Term.Var 3))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Arg.descend") (Term.Var 3)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Arg.descend.pick» : Def :=
  ⟨"Arg.descend.pick",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Cmp")) (Term.Ref "Cmp"))),
    (Term.Prj (Term.Mat "EQ" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()")))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Var 2) (Term.Var 1))))))),
    false⟩

def «wholeVersion.Book.index» : Def :=
  ⟨"Book.index",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.index.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 5)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Book.index") (Term.Var 1)) (Term.Var 0)))) Term.Efq))) Term.Efq))))))))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Book.index.if» : Def :=
  ⟨"Book.index.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Lab "()"))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Bool.or__else» : Def :=
  ⟨"Bool.or__else",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Bool")) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()")))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Cmp.then» : Def :=
  ⟨"Cmp.then",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Cmp"))),
    (Term.Prj (Term.Mat "LT" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "LT") (Term.Lab "()"))) Term.Efq) (Term.Mat "EQ" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "GT" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()"))) Term.Efq) Term.Efq)))),
    false⟩

def «wholeVersion.Cols.add» : Def :=
  ⟨"Cols.add",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Ref "Bool") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cols.add") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Cols.at» : Def :=
  ⟨"Cols.at",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cols.at") (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Def.is__live» : Def :=
  ⟨"Def.is__live",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Bool")))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.tree") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))))))) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Guard» : Def :=
  ⟨"Guard",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Guard"]) (Term.App Quan.Q1 (Term.Ref "Guard.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Guard.arms» : Def :=
  ⟨"Guard.arms",
    (Term.All Quan.Q1 (Term.Enu ["Guard"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Guard" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece"))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Hit")) (Term.Enu ["()"])))))) Term.Efq),
    false⟩

def «wholeVersion.Guard.at» : Def :=
  ⟨"Guard.at",
    (Term.All Quan.Q1 (Term.Ref "Guard") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Bool"))))),
    (Term.Prj (Term.Mat "Guard" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Term.Var" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Piece.is") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Tags.at") (Term.Var 4)) (Term.Var 0))) (Term.Var 2)) (Term.Var 1)) Term.Efq))) (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Hits.has") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))))))))) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «wholeVersion.Guard.bind» : Def :=
  ⟨"Guard.bind",
    (Term.All Quan.Q1 (Term.Ref "Guard") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")) (Term.Ref "Guard"))),
    (Term.Prj (Term.Mat "Guard" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))))) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «wholeVersion.Guard.hit» : Def :=
  ⟨"Guard.hit",
    (Term.All Quan.Q1 (Term.Ref "Guard") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Guard")))),
    (Term.Prj (Term.Mat "Guard" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))))) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Piece" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Hit") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Lab "()")))))))) Term.Efq) Term.Efq))))) Term.Efq))) Term.Efq))) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «wholeVersion.Guard.next» : Def :=
  ⟨"Guard.next",
    (Term.All Quan.Q1 (Term.Ref "Guard") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece"))) (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Next")))),
    (Term.Prj (Term.Mat "Guard" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Next") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))))) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))) Term.Efq))))) (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Next") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Piece") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.length") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cols.add") (Term.Var 3)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))))) Term.Efq) Term.Efq))) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «wholeVersion.Guard.pat» : Def :=
  ⟨"Guard.pat",
    (Term.All Quan.Q1 (Term.Ref "Guard") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Pat"))),
    (Term.Prj (Term.Mat "Guard" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Pat.of__hits") (Term.Var 1)) (Term.Var 0)) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Pat.of__tags") (Term.Var 2)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Pat.hole") (Term.Lab "()"))))) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «wholeVersion.Guard.tags» : Def :=
  ⟨"Guard.tags",
    (Term.All Quan.Q1 (Term.Ref "Guard") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")))),
    (Term.Prj (Term.Mat "Guard" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 1) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «wholeVersion.Hit» : Def :=
  ⟨"Hit",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Hit"]) (Term.App Quan.Q1 (Term.Ref "Hit.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Hit.arms» : Def :=
  ⟨"Hit.arms",
    (Term.All Quan.Q1 (Term.Enu ["Hit"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Hit" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])))) Term.Efq),
    false⟩

def «wholeVersion.Hits.has» : Def :=
  ⟨"Hits.has",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Hit")) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Bool"))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Hit" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__eq") (Term.Var 6)) (Term.Var 2))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Path.is__eq") (Term.Var 5)) (Term.Var 1)))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 4)) (Term.Var 0)))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Hits.has") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))) Term.Efq))) Term.Efq))))))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Nat.when» : Def :=
  ⟨"Nat.when",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Nat")) (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()")))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Next» : Def :=
  ⟨"Next",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Next"]) (Term.App Quan.Q1 (Term.Ref "Next.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Next.arms» : Def :=
  ⟨"Next.arms",
    (Term.All Quan.Q1 (Term.Enu ["Next"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Next" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")) (Term.Sig Quan.Q1 (Term.Ref "Guard") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece"))) (Term.Enu ["()"])))) Term.Efq),
    false⟩

def «wholeVersion.Next.guard» : Def :=
  ⟨"Next.guard",
    (Term.All Quan.Q1 (Term.Ref "Next") (Term.Ref "Guard")),
    (Term.Prj (Term.Mat "Next" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 1) Term.Efq))))))) Term.Efq)),
    false⟩

def «wholeVersion.Next.rest» : Def :=
  ⟨"Next.rest",
    (Term.All Quan.Q1 (Term.Ref "Next") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")))),
    (Term.Prj (Term.Mat "Next" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 0) Term.Efq))))))) Term.Efq)),
    false⟩

def «wholeVersion.Next.tag» : Def :=
  ⟨"Next.tag",
    (Term.All Quan.Q1 (Term.Ref "Next") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece"))),
    (Term.Prj (Term.Mat "Next" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 2) Term.Efq))))))) Term.Efq)),
    false⟩

def «wholeVersion.Pat» : Def :=
  ⟨"Pat",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Pat.hole", "Pat.pair"]) (Term.App Quan.Q1 (Term.Ref "Pat.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Pat.arms» : Def :=
  ⟨"Pat.arms",
    (Term.All Quan.Q1 (Term.Enu ["Pat.hole", "Pat.pair"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Pat.hole" (Term.Enu ["()"]) (Term.Mat "Pat.pair" (Term.Sig Quan.Q1 (Term.Ref "Pat") (Term.Sig Quan.Q1 (Term.Ref "Pat") (Term.Enu ["()"]))) Term.Efq)),
    false⟩

def «wholeVersion.Pat.cmp» : Def :=
  ⟨"Pat.cmp",
    (Term.All Quan.Q1 (Term.Ref "Pat") (Term.All Quan.Q1 (Term.Ref "Guard") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Cmp")))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Walked.cmp") (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Walk.cmp") (Term.Lab "()"))) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))))),
    false⟩

def «wholeVersion.Pat.ins» : Def :=
  ⟨"Pat.ins",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.Ref "Pat") (Term.Ref "Pat"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Pat.pair") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.left") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Pat.ins") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Pat.right") (Term.Var 0))) (Term.Lab "()"))))) Term.Efq))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Pat.pair") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Pat.ins") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Pat.left") (Term.Var 0))) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.right") (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))) Term.Efq) Term.Efq)))) Term.Efq))),
    false⟩

def «wholeVersion.Pat.ins.if» : Def :=
  ⟨"Pat.ins.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Ref "Pat") (Term.Ref "Pat")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Pat.ins") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Path.reverse") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) (Term.Var 0)))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Pat.left» : Def :=
  ⟨"Pat.left",
    (Term.All Quan.Q1 (Term.Ref "Pat") (Term.Ref "Pat")),
    (Term.Prj (Term.Mat "Pat.hole" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Pat.hole") (Term.Lab "()")) Term.Efq) (Term.Mat "Pat.pair" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 1) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Pat.of__hits» : Def :=
  ⟨"Pat.of__hits",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Hit")) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Pat") (Term.Ref "Pat")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Hit" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Pat.of__hits") (Term.Var 2)) (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.ins.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__eq") (Term.Var 5)) (Term.Var 1))) (Term.Var 4)) (Term.Var 0))))) Term.Efq))) Term.Efq))))))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Pat.of__tags» : Def :=
  ⟨"Pat.of__tags",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece"))) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Pat") (Term.Ref "Pat")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Pat.of__tags") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))) Term.Efq))) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Piece" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Pat.of__tags") (Term.Var 2)) (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.ins.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__eq") (Term.Var 4)) (Term.Var 1))) (Term.Var 3)) (Term.Var 0))))) Term.Efq))) Term.Efq) Term.Efq))))) Term.Efq))) Term.Efq)))) Term.Efq))),
    false⟩

def «wholeVersion.Pat.right» : Def :=
  ⟨"Pat.right",
    (Term.All Quan.Q1 (Term.Ref "Pat") (Term.Ref "Pat")),
    (Term.Prj (Term.Mat "Pat.hole" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Pat.hole") (Term.Lab "()")) Term.Efq) (Term.Mat "Pat.pair" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 0) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Pat.walk» : Def :=
  ⟨"Pat.walk",
    (Term.All Quan.Q2 (Term.Ref "Pat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Walk") (Term.All Quan.Q2 (Term.Ref "Guard") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.Ref "Term") (Term.Ref "Walked")))))))),
    (Term.Prj (Term.Mat "Pat.hole" (Term.Mat "()" (Term.Prj (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Walk.cmp" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.cmp") (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Tup Quan.Q1 (Term.Lab "Pat.hole") (Term.Lab "()"))) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Walk.fields") (Term.Lab "()"))) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bool") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Lab "()"))))))))) Term.Efq) (Term.Mat "Walk.fields" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.fields") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.at") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bad") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))))))) Term.Efq) (Term.Mat "Walk.visit" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Walked.bool") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Lab "()"))))))) Term.Efq))) Term.Efq)))) Term.Efq))) (Term.Mat "Zero" (Term.Mat "()" (Term.Prj (Term.Mat "Walk.fields" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.fields") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.at") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bad") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))))))) Term.Efq) (Term.Mat "Walk.visit" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Walked.bool") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Lab "()"))))))) Term.Efq))) (Term.Mat "Walk.cmp" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) (Term.Lab "()"))))))) Term.Efq) Term.Efq)))) Term.Efq) Term.Efq))) Term.Efq) (Term.Mat "Pat.pair" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Walk.cmp" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.cmp") (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Tup Quan.Q1 (Term.Lab "Pat.pair") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Walk.fields") (Term.Lab "()"))) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Walk.visit") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Var 1)))))))) Term.Efq) (Term.Mat "Walk.fields" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Term.Tup" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.fields") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.at") (Term.Var 5)) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.pair") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.first") (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 3))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 10)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Walk.cmp") (Term.Lab "()"))) (Term.Var 7)) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Var 3)))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.at") (Term.Var 7)) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Var 3))))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.then") (Term.Var 0)) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 9)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Walk.fields") (Term.Lab "()"))) (Term.Var 7)) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Var 2))))))) Term.Efq))))))) (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.fields") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.at") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Var 0)))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bad") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))))))))))) Term.Efq) (Term.Mat "Walk.visit" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.visit") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Path.is__eq") (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 8)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Walk.cmp") (Term.Lab "()"))) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Var 1)))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 7)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Walk.visit") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()")))) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Var 1)))))))) Term.Efq))) Term.Efq)))) Term.Efq))) (Term.Mat "Zero" (Term.Mat "()" (Term.Prj (Term.Mat "Walk.fields" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Term.Tup" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.fields") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.at") (Term.Var 5)) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.pair") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.first") (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 3))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 9)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Walk.cmp") (Term.Lab "()"))) (Term.Var 7)) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Var 3)))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.at") (Term.Var 7)) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Var 3))))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.then") (Term.Var 0)) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 8)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Walk.fields") (Term.Lab "()"))) (Term.Var 7)) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Var 2))))))) Term.Efq))))))) (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.fields") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.at") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Var 0)))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bad") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))))))))))) Term.Efq) (Term.Mat "Walk.visit" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.visit") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Path.is__eq") (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 7)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Walk.cmp") (Term.Lab "()"))) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Var 1)))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Walk.visit") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()")))) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Var 1)))))))) Term.Efq))) (Term.Mat "Walk.cmp" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) (Term.Lab "()"))))))) Term.Efq) Term.Efq)))) Term.Efq) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Pat.walk.cmp» : Def :=
  ⟨"Pat.walk.cmp",
    (Term.All Quan.Q1 (Term.Ref "Walked") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Ref "Walked")) (Term.Ref "Walked"))),
    (Term.Prj (Term.Mat "Walked.cmp" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) Term.Efq))) (Term.Mat "Walked.bad" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.visited") (Term.App Quan.Q1 (Term.Var 0) (Term.Var 1)))) Term.Efq))) (Term.Mat "Walked.bool" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq))) Term.Efq)))),
    false⟩

def «wholeVersion.Pat.walk.fields» : Def :=
  ⟨"Pat.walk.fields",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Walked")) (Term.Ref "Walked"))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()")))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Pat.walk.first» : Def :=
  ⟨"Pat.walk.first",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Walked")) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Bool")) (Term.Ref "Walked")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bool") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))) (Term.Lab "()"))))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Pat.walk.found» : Def :=
  ⟨"Pat.walk.found",
    (Term.All Quan.Q1 (Term.Ref "Walked") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Walked")) (Term.Ref "Walked"))),
    (Term.Prj (Term.Mat "Walked.cmp" (Term.Prj (Term.Prj (Term.Mat "GT" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()")))) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bool") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq)))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()")))))))),
    false⟩

def «wholeVersion.Pat.walk.pair» : Def :=
  ⟨"Pat.walk.pair",
    (Term.All Quan.Q1 (Term.Ref "Walked") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Walked")) (Term.Ref "Walked")))),
    (Term.Prj (Term.Mat "Walked.cmp" (Term.Prj (Term.Prj (Term.Mat "GT" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bad") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Var 2))))) Term.Efq)))))) (Term.Mat "Walked.bool" (Term.Prj (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()"))))) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bad") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) Term.Efq)))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bad") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))))))),
    false⟩

def «wholeVersion.Pat.walk.then» : Def :=
  ⟨"Pat.walk.then",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.All Quan.Q1 (Term.Ref "Walked") (Term.Ref "Walked"))),
    (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Walked.cmp" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.then") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Var 1) (Term.Var 0))))))),
    false⟩

def «wholeVersion.Pat.walk.visit» : Def :=
  ⟨"Pat.walk.visit",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Walked")) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Walked")) (Term.Ref "Walked")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.found") (Term.App Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()")))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 1) (Term.Var 0)))))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Pat.walk.visited» : Def :=
  ⟨"Pat.walk.visited",
    (Term.All Quan.Q1 (Term.Ref "Walked") (Term.Ref "Walked")),
    (Term.Prj (Term.Mat "Walked.bool" (Term.Prj (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "LT") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq)))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) (Term.Lab "()"))))))),
    false⟩

def «wholeVersion.Path.is__eq» : Def :=
  ⟨"Path.is__eq",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Path.is__eq.if") (Term.Var 3)) (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Path.is__eq") (Term.Var 2)) (Term.Var 0))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Path.is__eq.if» : Def :=
  ⟨"Path.is__eq.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))))))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Path.reverse» : Def :=
  ⟨"Path.reverse",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Path.reverse") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Piece» : Def :=
  ⟨"Piece",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Piece"]) (Term.App Quan.Q1 (Term.Ref "Piece.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Piece.arms» : Def :=
  ⟨"Piece.arms",
    (Term.All Quan.Q1 (Term.Enu ["Piece"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Piece" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «wholeVersion.Piece.field» : Def :=
  ⟨"Piece.field",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")) (Term.All Quan.Q1 (Term.Ref "Bool") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")))),
    (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Piece" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Piece") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq) Term.Efq))))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Piece.is» : Def :=
  ⟨"Piece.is",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Piece" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__eq") (Term.Var 3)) (Term.Var 1))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Path.is__eq") (Term.Var 2)) (Term.Var 0))))) Term.Efq) Term.Efq))))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Quan.allows» : Def :=
  ⟨"Quan.allows",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__eq") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")))) Term.Efq) (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__le") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))))) Term.Efq) (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) Term.Efq)))),
    false⟩

def «wholeVersion.Tags.at» : Def :=
  ⟨"Tags.at",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece"))) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Var 1) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Tags.at") (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Term.called» : Def :=
  ⟨"Term.called",
    (Term.All Quan.Q1 (Term.Ref "Guard") (Term.All Quan.Q2 (Term.Ref "Term") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.called.head") (Term.App Quan.Q1 (Term.Ref "Term.head") (Term.Var 0))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.args") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) (Term.Var 1)))),
    false⟩

def «wholeVersion.Term.called.at» : Def :=
  ⟨"Term.called.at",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Cmp")) (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or__else") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__lt") (Term.Var 2)) (Term.Var 1))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.called.own") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__eq") (Term.Var 3)) (Term.Var 2))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 2) (Term.Var 0)))))))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Term.called.head» : Def :=
  ⟨"Term.called.head",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Arg")) (Term.All Quan.Q2 (Term.Ref "Guard") (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "Term.Ref" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Guard" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.called.at") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Book.index") (Term.Var 4)) (Term.Var 6))) (Term.Var 3)) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Arg.descend") (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))) Term.Efq))))))))))) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))))),
    false⟩

def «wholeVersion.Term.called.own» : Def :=
  ⟨"Term.called.own",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Cmp")) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__lt") (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Term.live» : Def :=
  ⟨"Term.live",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q2 (Term.Ref "Guard") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or__else") (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.Var 0))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.called") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))))))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or__else") (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 4)))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 3)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))))) Term.Efq))))))) (Term.Mat "Term.Ref" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or__else") (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.Var 0))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.called") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Term.Ref") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))))))) Term.Efq))) (Term.Mat "Term.Ann" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))))) Term.Efq))))) (Term.Mat "Term.Let" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.allows") (Term.Var 4)) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or__else") (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 4)))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 4)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))))))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.bind") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))) Term.Efq))))))) (Term.Mat "Term.Lam" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.allows") (Term.Var 3)) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.bind") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))) Term.Efq))))) (Term.Mat "Term.Tup" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or__else") (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 4)))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 4)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))) Term.Efq))))))) (Term.Mat "Term.Prj" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))) Term.Efq))))))) (Term.Mat "Term.Rwt" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 4)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))) Term.Efq))))))) (Term.Mat "Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))))))))))))))))),
    false⟩

def «wholeVersion.Term.node» : Def :=
  ⟨"Term.node",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Prj (Term.Mat "Term.Var" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Term.takes") (Term.App Quan.Q1 (Term.Ref "Term.head") (Term.Var 1))) Term.Efq) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Term.takes") (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Var 1) (Term.Var 0)) (Term.Lab "()")))))) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.takes") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Var 0))))))),
    false⟩

def «wholeVersion.Term.tree» : Def :=
  ⟨"Term.tree",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q2 (Term.Ref "Guard") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece"))) (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "Term.Lam" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Let Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.next") (Term.Var 1)) (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 3))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.allows") (Term.Var 4)) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.tree") (Term.Var 3)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.bind") (Term.App Quan.Q1 (Term.Ref "Next.guard") (Term.Var 0))) (Term.App Quan.Q1 (Term.Ref "Next.tag") (Term.Var 0)))) (Term.App Quan.Q1 (Term.Ref "Next.rest") (Term.Var 0))))))) Term.Efq))))) (Term.Mat "Term.Prj" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Let Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.next") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.tree") (Term.Var 3)) (Term.App Quan.Q1 (Term.Ref "Next.guard") (Term.Var 0))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Piece.field") (Term.App Quan.Q1 (Term.Ref "Next.tag") (Term.Var 0))) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Piece.field") (Term.App Quan.Q1 (Term.Ref "Next.tag") (Term.Var 0))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Next.rest") (Term.Var 0)) (Term.Lab "()")))) (Term.Lab "()")))))))) Term.Efq))) (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Let Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.next") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.tree") (Term.Var 4)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.hit") (Term.App Quan.Q1 (Term.Ref "Next.guard") (Term.Var 0))) (Term.App Quan.Q1 (Term.Ref "Next.tag") (Term.Var 0))) (Term.Var 5))) (Term.App Quan.Q1 (Term.Ref "Next.rest") (Term.Var 0)))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.tree") (Term.Var 3)) (Term.App Quan.Q1 (Term.Ref "Next.guard") (Term.Var 0))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Next.tag") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Next.rest") (Term.Var 0)) (Term.Lab "()"))))))))) Term.Efq))))))) (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))) Term.Efq) (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Prj (Term.Mat "Term.Var" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.tree.app") (Term.App Quan.Q1 (Term.Ref "Term.node") (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Lab "()"))))))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.tree") (Term.Var 4)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Tags.at") (Term.App Quan.Q1 (Term.Ref "Guard.tags") (Term.Var 2))) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))) (Term.Lab "()")))))) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))))))) Term.Efq) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Var 3) (Term.Var 2)) (Term.Lab "()")))))) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))))) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Var 2))) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))))))))))))),
    false⟩

def «wholeVersion.Term.tree.app» : Def :=
  ⟨"Term.tree.app",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Bool")) (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Term.uses» : Def :=
  ⟨"Term.uses",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "Term.Var" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses.var") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__eq") (Term.Var 0)) (Term.Var 1)))) Term.Efq))) (Term.Mat "Term.Ann" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 2)) (Term.Var 0))) Term.Efq))))) (Term.Mat "Term.Let" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.when") (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 3))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 3)) (Term.Var 1))))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq))))))) (Term.Mat "Term.Lam" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) Term.Efq))))) (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.when") (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 3))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 2)) (Term.Var 1)))))) Term.Efq))))))) (Term.Mat "Term.Tup" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.when") (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 3))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 3)) (Term.Var 1))))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Term.Prj" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 1)) (Term.Var 0))) Term.Efq))) (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Term.Rwt" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 3)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")))))))))))))))),
    false⟩

def «wholeVersion.Term.uses.var» : Def :=
  ⟨"Term.uses.var",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Nat")),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Walk» : Def :=
  ⟨"Walk",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Walk.cmp", "Walk.fields", "Walk.visit"]) (Term.App Quan.Q1 (Term.Ref "Walk.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Walk.arms» : Def :=
  ⟨"Walk.arms",
    (Term.All Quan.Q1 (Term.Enu ["Walk.cmp", "Walk.fields", "Walk.visit"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Walk.cmp" (Term.Enu ["()"]) (Term.Mat "Walk.fields" (Term.Enu ["()"]) (Term.Mat "Walk.visit" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Enu ["()"])) Term.Efq))),
    false⟩

def «wholeVersion.Walked» : Def :=
  ⟨"Walked",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Walked.cmp", "Walked.bad", "Walked.bool"]) (Term.App Quan.Q1 (Term.Ref "Walked.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Walked.arms» : Def :=
  ⟨"Walked.arms",
    (Term.All Quan.Q1 (Term.Enu ["Walked.cmp", "Walked.bad", "Walked.bool"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Walked.cmp" (Term.Sig Quan.Q1 (Term.Ref "Cmp") (Term.Enu ["()"])) (Term.Mat "Walked.bad" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Enu ["()"])) (Term.Mat "Walked.bool" (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Enu ["()"])) Term.Efq))),
    false⟩

def «wholeVersion.Walked.cmp» : Def :=
  ⟨"Walked.cmp",
    (Term.All Quan.Q1 (Term.Ref "Walked") (Term.Ref "Cmp")),
    (Term.Prj (Term.Mat "Walked.cmp" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 0) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.ImpliedVerdict» : Def :=
  ⟨"ImpliedVerdict",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["ImpliedVerdict.Found", "ImpliedVerdict.None", "ImpliedVerdict.Nothing"]) (Term.App Quan.Q1 (Term.Ref "ImpliedVerdict.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.ImpliedVerdict.arms» : Def :=
  ⟨"ImpliedVerdict.arms",
    (Term.All Quan.Q1 (Term.Enu ["ImpliedVerdict.Found", "ImpliedVerdict.None", "ImpliedVerdict.Nothing"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "ImpliedVerdict.Found" (Term.Enu ["()"]) (Term.Mat "ImpliedVerdict.None" (Term.Enu ["()"]) (Term.Mat "ImpliedVerdict.Nothing" (Term.Enu ["()"]) Term.Efq))),
    false⟩

def «wholeVersion.Limits» : Def :=
  ⟨"Limits",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Limits"]) (Term.App Quan.Q1 (Term.Ref "Limits.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Limits.arms» : Def :=
  ⟨"Limits.arms",
    (Term.All Quan.Q1 (Term.Enu ["Limits"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Limits" (Term.Sig Quan.Q1 (Term.Ref "U32") (Term.Sig Quan.Q1 (Term.Ref "U32") (Term.Sig Quan.Q1 (Term.Ref "U32") (Term.Sig Quan.Q1 (Term.Ref "U32") (Term.Enu ["()"]))))) Term.Efq),
    false⟩

def «wholeVersion.Tag» : Def :=
  ⟨"Tag",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Obey", "Break", "Ignore"]) (Term.App Quan.Q1 (Term.Ref "Tag.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Tag.arms» : Def :=
  ⟨"Tag.arms",
    (Term.All Quan.Q1 (Term.Enu ["Obey", "Break", "Ignore"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Obey" (Term.Enu ["()"]) (Term.Mat "Break" (Term.Enu ["()"]) (Term.Mat "Ignore" (Term.Enu ["()"]) Term.Efq))),
    false⟩

def «wholeVersion.Verdict» : Def :=
  ⟨"Verdict",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Verdict.Found", "Verdict.None", "Verdict.Unknown"]) (Term.App Quan.Q1 (Term.Ref "Verdict.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Verdict.arms» : Def :=
  ⟨"Verdict.arms",
    (Term.All Quan.Q1 (Term.Enu ["Verdict.Found", "Verdict.None", "Verdict.Unknown"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Verdict.Found" (Term.Enu ["()"]) (Term.Mat "Verdict.None" (Term.Enu ["()"]) (Term.Mat "Verdict.Unknown" (Term.Enu ["()"]) Term.Efq))),
    false⟩

def «wholeVersion.Num» : Def :=
  ⟨"Num",
    (Term.Typ (Term.Lab "Q1")),
    (Term.Sig Quan.Q1 (Term.Enu ["Num"]) (Term.App Quan.Q1 (Term.Ref "Num.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Num.arms» : Def :=
  ⟨"Num.arms",
    (Term.All Quan.Q1 (Term.Enu ["Num"]) (Term.Typ (Term.Lab "Q1"))),
    (Term.Mat "Num" (Term.Sig Quan.Q1 (Term.Ref "U32") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «wholeVersion.Num.next» : Def :=
  ⟨"Num.next",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Num")),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Num") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.or") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.or") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.shln") (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 4))) (Form.nat 24))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.shln") (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 3))) (Form.nat 16)))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.or") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.shln") (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 2))) (Form.nat 8))) (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 1)))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) Term.Efq) Term.Efq) Term.Efq) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Num") (Term.Tup Quan.Q1 (Term.Ref "U32.lit0") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Num") (Term.Tup Quan.Q1 (Term.Ref "U32.lit0") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Num") (Term.Tup Quan.Q1 (Term.Ref "U32.lit0") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Num") (Term.Tup Quan.Q1 (Term.Ref "U32.lit0") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))))))),
    false⟩

def «wholeVersion.Def.name» : Def :=
  ⟨"Def.name",
    (Term.All Quan.Q1 (Term.Ref "Def") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 3) Term.Efq))))))))) Term.Efq)),
    false⟩

def «wholeVersion.Defs.Distinct» : Def :=
  ⟨"Defs.Distinct",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.Typ (Term.Lab "Q1"))),
    (Term.Lam Quan.Q1 (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Def") (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.get") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Def"))) (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Book.index") (Term.Var 3)) (Term.App Quan.Q1 (Term.Ref "Def.name") (Term.Var 1))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat"))))))),
    false⟩

def «wholeVersion.Change» : Def :=
  ⟨"Change",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Change.put", "Change.before", "Change.drop"]) (Term.App Quan.Q1 (Term.Ref "Change.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Change.arms» : Def :=
  ⟨"Change.arms",
    (Term.All Quan.Q1 (Term.Enu ["Change.put", "Change.before", "Change.drop"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Change.put" (Term.Sig Quan.Q1 (Term.Ref "Def") (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Enu ["()"]))) (Term.Mat "Change.before" (Term.Sig Quan.Q1 (Term.Ref "Def") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Enu ["()"])))) (Term.Mat "Change.drop" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])) Term.Efq))),
    false⟩

def «wholeVersion.Choice» : Def :=
  ⟨"Choice",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Choice"]) (Term.App Quan.Q1 (Term.Ref "Choice.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Choice.arms» : Def :=
  ⟨"Choice.arms",
    (Term.All Quan.Q1 (Term.Enu ["Choice"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Choice" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «wholeVersion.name» : Def :=
  ⟨"name",
    (Term.All Quan.Q1 (Term.Ref "Def") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 3) Term.Efq))))))))) Term.Efq)),
    false⟩

def «wholeVersion.Defs.add» : Def :=
  ⟨"Defs.add",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.Ref "Def") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.add") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Defs.before» : Def :=
  ⟨"Defs.before",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q2 (Term.Ref "Def") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.before.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.App Quan.Q1 (Term.Ref "Def.name") (Term.Var 3))) (Term.Var 0))) (Term.Var 1)) (Term.Var 3)) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.before") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)))) (Term.Var 2)))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Defs.before.if» : Def :=
  ⟨"Defs.before.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Def") (Term.All Quan.Q2 (Term.Ref "Def") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))) (Term.Lab "()")))))))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Defs.count» : Def :=
  ⟨"Defs.count",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.count.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.App Quan.Q1 (Term.Ref "name") (Term.Var 2))) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.count") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Defs.count.if» : Def :=
  ⟨"Defs.count.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Defs.drop» : Def :=
  ⟨"Defs.drop",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.drop.if") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.has") (Term.Var 0)) (Term.Var 5))) (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.drop") (Term.Var 1)) (Term.Var 0)))) Term.Efq))) Term.Efq))))))))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Defs.drop.if» : Def :=
  ⟨"Defs.drop.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Def") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Defs.insert» : Def :=
  ⟨"Defs.insert",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.Ref "Def") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.before") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Defs.put") (Term.Var 2)) (Term.Var 1))))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Defs.names» : Def :=
  ⟨"Defs.names",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Def.name") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.names") (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Defs.put» : Def :=
  ⟨"Defs.put",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q2 (Term.Ref "Def") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.put.at") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__gt") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.count") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "name") (Term.Var 0)))) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Var 1)) (Term.Var 0)))),
    false⟩

def «wholeVersion.Defs.put.at» : Def :=
  ⟨"Defs.put.at",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.Ref "Def") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.add") (Term.Var 1)) (Term.Var 0)))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.swap") (Term.Var 1)) (Term.Var 0)))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Defs.put.if» : Def :=
  ⟨"Defs.put.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Def") (Term.All Quan.Q1 (Term.Ref "Def") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))) (Term.Lab "()")))))))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Defs.swap» : Def :=
  ⟨"Defs.swap",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q2 (Term.Ref "Def") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.put.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.App Quan.Q1 (Term.Ref "name") (Term.Var 2))) (Term.App Quan.Q1 (Term.Ref "name") (Term.Var 0)))) (Term.Var 0)) (Term.Var 2)) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.swap") (Term.Var 2)) (Term.Var 1)))) (Term.Var 1))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Hint» : Def :=
  ⟨"Hint",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Hint.partial", "Hint.fix", "Hint.cut", "Hint.refused", "Hint.missing", "Hint.twice", "Hint.gave__up", "Hint.headed",
 "Hint.fuel", "Hint.open", "Hint.guess"]) (Term.App Quan.Q1 (Term.Ref "Hint.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Hint.arms» : Def :=
  ⟨"Hint.arms",
    (Term.All Quan.Q1 (Term.Enu ["Hint.partial", "Hint.fix", "Hint.cut", "Hint.refused", "Hint.missing", "Hint.twice", "Hint.gave__up", "Hint.headed",
 "Hint.fuel", "Hint.open", "Hint.guess"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Hint.partial" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.Ref "Instance") (Term.Enu ["()"]))) (Term.Mat "Hint.fix" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.Ref "Instance") (Term.Enu ["()"]))) (Term.Mat "Hint.cut" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Choice")) (Term.Enu ["()"])) (Term.Mat "Hint.refused" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Choice")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.Enu ["()"])))) (Term.Mat "Hint.missing" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"]))) (Term.Mat "Hint.twice" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"]))) (Term.Mat "Hint.gave__up" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Choice")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.Enu ["()"])))) (Term.Mat "Hint.headed" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Choice")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.Enu ["()"]))))) (Term.Mat "Hint.fuel" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "U32") (Term.Enu ["()"]))) (Term.Mat "Hint.open" (Term.Sig Quan.Q1 (Term.Ref "Position") (Term.Sig Quan.Q1 (Term.Ref "Tag") (Term.Enu ["()"]))) (Term.Mat "Hint.guess" (Term.Sig Quan.Q1 (Term.Ref "U32") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Change")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Enu ["()"])))) Term.Efq))))))))))),
    false⟩

def «wholeVersion.Instance.change» : Def :=
  ⟨"Instance.change",
    (Term.All Quan.Q1 (Term.Ref "Instance") (Term.All Quan.Q1 (Term.Ref "Change") (Term.Ref "Instance"))),
    (Term.Prj (Term.Mat "Instance" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Change.put" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Instance") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Defs.put") (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.put") (Term.Var 2)) (Term.App Quan.Q1 (Term.Ref "Def.name") (Term.Var 1))) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) (Term.Mat "Change.before" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Instance") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.insert") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.count") (Term.Var 4)) (Term.App Quan.Q1 (Term.Ref "Def.name") (Term.Var 2)))) (Term.Var 4)) (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.put") (Term.Var 3)) (Term.App Quan.Q1 (Term.Ref "Def.name") (Term.Var 2))) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))))) (Term.Mat "Change.drop" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Instance") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.drop") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.drop") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))) Term.Efq)))) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.Lists» : Def :=
  ⟨"Lists",
    (Term.All Quan.Q0 (Term.Typ (Term.Lab "Q2")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Var 0)) (Term.All Quan.Q1 (Term.Var 1) (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Ref "Empty")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Either") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Eql (Term.Var 2) (Term.Var 0) (Term.Var 3))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Lists") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) Term.Efq)))),
    false⟩

def «wholeVersion.Names.drop» : Def :=
  ⟨"Names.drop",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Names.drop.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 2)) (Term.Var 0))) (Term.Var 2)) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.drop") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Names.drop.if» : Def :=
  ⟨"Names.drop.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Names.put» : Def :=
  ⟨"Names.put",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Ref "Bool") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.drop") (Term.Var 1)) (Term.Var 0))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.drop") (Term.Var 1)) (Term.Var 0)) Term.Efq) Term.Efq))))),
    false⟩

def «wholeVersion.Row» : Def :=
  ⟨"Row",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Row"]) (Term.App Quan.Q1 (Term.Ref "Row.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Row.arms» : Def :=
  ⟨"Row.arms",
    (Term.All Quan.Q1 (Term.Enu ["Row"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Row" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.Ref "Verdict") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term"))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Hint")) (Term.Enu ["()"]))))) Term.Efq),
    false⟩

def «wholeVersion.Row.gives» : Def :=
  ⟨"Row.gives",
    (Term.All Quan.Q1 (Term.Ref "Row") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Verdict") (Term.Typ (Term.Lab "Q1"))))),
    (Term.Prj (Term.Mat "Row" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Eql (Term.Var 5) (Term.Var 1) (Term.Ref "Nat"))) (Term.Lam Quan.Q0 (Term.Eql (Term.Var 5) (Term.Var 1) (Term.Ref "Verdict")))))) Term.Efq))))))))) Term.Efq)),
    false⟩

def «wholeVersion.Row.world» : Def :=
  ⟨"Row.world",
    (Term.All Quan.Q1 (Term.Ref "Row") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.Typ (Term.Lab "Q1"))))),
    (Term.Prj (Term.Mat "Row" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Eql (Term.Var 5) (Term.Var 1) (Term.Ref "Nat"))) (Term.Lam Quan.Q0 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Lists") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term"))) (Term.Var 4)) (Term.Var 1)))))) Term.Efq))))))))) Term.Efq)),
    false⟩

def «wholeVersion.Rows.Say» : Def :=
  ⟨"Rows.Say",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Row")) (Term.All Quan.Q0 (Term.All Quan.Q1 (Term.Ref "Row") (Term.Typ (Term.Lab "Q1"))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Ref "Row")) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Lists") (Term.Ref "Row")) (Term.Var 2)) (Term.Var 0))) (Term.Lam Quan.Q0 (Term.App Quan.Q1 (Term.Var 2) (Term.Var 1)))))))),
    false⟩

def «wholeVersion.Asked» : Def :=
  ⟨"Asked",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Asked"]) (Term.App Quan.Q1 (Term.Ref "Asked.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Asked.arms» : Def :=
  ⟨"Asked.arms",
    (Term.All Quan.Q1 (Term.Enu ["Asked"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Asked" (Term.Sig Quan.Q1 (Term.Ref "Position") (Term.Sig Quan.Q1 (Term.Ref "Tag") (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «wholeVersion.Asked.tag» : Def :=
  ⟨"Asked.tag",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Asked")) (Term.All Quan.Q2 (Term.Ref "Position") (Term.All Quan.Q1 (Term.Ref "Tag") (Term.Ref "Tag")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Asked" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Asked.tag.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Position.is__eq") (Term.Var 4)) (Term.Var 1))) (Term.Var 3)) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Asked.tag") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))) Term.Efq))) Term.Efq))))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Asked.tag.if» : Def :=
  ⟨"Asked.tag.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Tag") (Term.All Quan.Q1 (Term.Ref "Tag") (Term.Ref "Tag")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 1))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Claim» : Def :=
  ⟨"Claim",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Claim.Proven", "Claim.True"]) (Term.App Quan.Q1 (Term.Ref "Claim.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Claim.arms» : Def :=
  ⟨"Claim.arms",
    (Term.All Quan.Q1 (Term.Enu ["Claim.Proven", "Claim.True"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Claim.Proven" (Term.Enu ["()"]) (Term.Mat "Claim.True" (Term.Enu ["()"]) Term.Efq)),
    false⟩

def «wholeVersion.Claim.is__eq» : Def :=
  ⟨"Claim.is__eq",
    (Term.All Quan.Q1 (Term.Ref "Claim") (Term.All Quan.Q1 (Term.Ref "Claim") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Claim.Proven" (Term.Mat "()" (Term.Prj (Term.Mat "Claim.Proven" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq) (Term.Mat "Claim.True" (Term.Mat "()" (Term.Prj (Term.Mat "Claim.True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Def.Good» : Def :=
  ⟨"Def.Good",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Def") (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Def.Typed") (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))))) (Term.Lam Quan.Q0 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Def.is__live") (Term.Var 6)) (Term.Var 5)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")))) Term.Efq))))))))) Term.Efq)))),
    false⟩

def «wholeVersion.Defs.Good» : Def :=
  ⟨"Defs.Good",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Ref "Unit") Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Def.Good") (Term.Var 3)) (Term.Var 2)) (Term.Var 1))) (Term.Lam Quan.Q0 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.Good") (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Var 1)))) Term.Efq))))) Term.Efq))))),
    false⟩

def «wholeVersion.Defs.fill» : Def :=
  ⟨"Defs.fill",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "World.body") (Term.Var 1)) (Term.Var 0)) (Term.Var 6)) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))))) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.fill") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))))) Term.Efq))) Term.Efq))))))))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Defs.keep» : Def :=
  ⟨"Defs.keep",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.keep.if") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.has") (Term.Var 0)) (Term.Var 5))) (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.keep") (Term.Var 1)) (Term.Var 0)))) Term.Efq))) Term.Efq))))))))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Defs.keep.if» : Def :=
  ⟨"Defs.keep.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Def") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Instance» : Def :=
  ⟨"Instance",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Instance"]) (Term.App Quan.Q1 (Term.Ref "Instance.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Instance.arms» : Def :=
  ⟨"Instance.arms",
    (Term.All Quan.Q1 (Term.Enu ["Instance"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Instance" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «wholeVersion.Instance.fill» : Def :=
  ⟨"Instance.fill",
    (Term.All Quan.Q1 (Term.Ref "Instance") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")))),
    (Term.Prj (Term.Mat "Instance" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.fill") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.Position» : Def :=
  ⟨"Position",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Position"]) (Term.App Quan.Q1 (Term.Ref "Position.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Position.arms» : Def :=
  ⟨"Position.arms",
    (Term.All Quan.Q1 (Term.Enu ["Position"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Position" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Claim") (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «wholeVersion.Position.is__eq» : Def :=
  ⟨"Position.is__eq",
    (Term.All Quan.Q1 (Term.Ref "Position") (Term.All Quan.Q1 (Term.Ref "Position") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Position" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Position" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 3)) (Term.Var 1))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Claim.is__eq") (Term.Var 2)) (Term.Var 0))) Term.Efq))))) Term.Efq)) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.Proven» : Def :=
  ⟨"Proven",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Proven"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Proven.arms") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «wholeVersion.Proven.arms» : Def :=
  ⟨"Proven.arms",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Enu ["Proven"]) (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Proven" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.Ref "Def") (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Book.get") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.keep") (Term.Var 3)) (Term.Var 1))) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Def"))) (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.Good") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.keep") (Term.Var 4)) (Term.Var 2))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.keep") (Term.Var 4)) (Term.Var 2))) (Term.Enu ["()"]))))) Term.Efq))),
    false⟩

def «wholeVersion.Question» : Def :=
  ⟨"Question",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Question"]) (Term.App Quan.Q1 (Term.Ref "Question.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Question.arms» : Def :=
  ⟨"Question.arms",
    (Term.All Quan.Q1 (Term.Enu ["Question"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Question" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Asked")) (Term.Sig Quan.Q1 (Term.Ref "Tag") (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «wholeVersion.World.body» : Def :=
  ⟨"World.body",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term"))))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "World.body.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 5)) (Term.Var 1))) (Term.Var 3)) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "World.body") (Term.Var 4)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Var 0))))))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Var 0)))))))),
    false⟩

def «wholeVersion.World.body.if» : Def :=
  ⟨"World.body.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 1))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.question__at» : Def :=
  ⟨"question__at",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Question")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Question")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "question__at") (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.tag» : Def :=
  ⟨"tag",
    (Term.All Quan.Q1 (Term.Ref "Question") (Term.All Quan.Q1 (Term.Ref "Position") (Term.Ref "Tag"))),
    (Term.Prj (Term.Mat "Question" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Asked.tag") (Term.Var 2)) (Term.Var 0)) (Term.Var 1))) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.compact_3a_Bytes» : Def :=
  ⟨"compact_3a_Bytes",
    (Term.Typ (Term.Lab "Q2")),
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    false⟩

def «wholeVersion.compact_3a_Mode» : Def :=
  ⟨"compact_3a_Mode",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["compact_3a_Mode.idle", "compact_3a_Mode.tag", "compact_3a_Mode.ref"]) (Term.App Quan.Q1 (Term.Ref "compact_3a_Mode.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.compact_3a_Mode.arms» : Def :=
  ⟨"compact_3a_Mode.arms",
    (Term.All Quan.Q1 (Term.Enu ["compact_3a_Mode.idle", "compact_3a_Mode.tag", "compact_3a_Mode.ref"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "compact_3a_Mode.idle" (Term.Enu ["()"]) (Term.Mat "compact_3a_Mode.tag" (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.Enu ["()"])) (Term.Mat "compact_3a_Mode.ref" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])) Term.Efq))),
    false⟩

def «wholeVersion.compact_3a_Run» : Def :=
  ⟨"compact_3a_Run",
    (Term.Typ (Term.Lab "Q1")),
    (Term.Sig Quan.Q1 (Term.Enu ["compact_3a_Run"]) (Term.App Quan.Q1 (Term.Ref "compact_3a_Run.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.compact_3a_Run.arms» : Def :=
  ⟨"compact_3a_Run.arms",
    (Term.All Quan.Q1 (Term.Enu ["compact_3a_Run"]) (Term.Typ (Term.Lab "Q1"))),
    (Term.Mat "compact_3a_Run" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Item"))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «wholeVersion.compact_3a_Unpack» : Def :=
  ⟨"compact_3a_Unpack",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["compact_3a_Unpack"]) (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.compact_3a_Unpack.ROOM» : Def :=
  ⟨"compact_3a_Unpack.ROOM",
    (Term.Ref "U32"),
    (Term.Ref "U32.lit8388608"),
    false⟩

def «wholeVersion.compact_3a_Unpack.add» : Def :=
  ⟨"compact_3a_Unpack.add",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")) (Term.All Quan.Q2 (Term.Ref "compact_3a_Bytes") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 2)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.add") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.compact_3a_Unpack.arms» : Def :=
  ⟨"compact_3a_Unpack.arms",
    (Term.All Quan.Q1 (Term.Enu ["compact_3a_Unpack"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "compact_3a_Unpack" (Term.Sig Quan.Q1 (Term.Ref "compact_3a_Bytes") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")) (Term.Sig Quan.Q1 (Term.Ref "compact_3a_Mode") (Term.Enu ["()"]))))) Term.Efq),
    false⟩

def «wholeVersion.compact_3a_Unpack.at» : Def :=
  ⟨"compact_3a_Unpack.at",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "compact_3a_Bytes") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes"))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.compact_3a_Unpack.book» : Def :=
  ⟨"compact_3a_Unpack.book",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Book.read") (Term.Var 0)) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.compact_3a_Unpack.copy» : Def :=
  ⟨"compact_3a_Unpack.copy",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")) (Term.All Quan.Q1 (Term.Ref "compact_3a_Bytes") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "compact_3a_Unpack")))))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Unpack") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 2)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.add") (Term.Var 0)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Mode.idle") (Term.Lab "()")) (Term.Lab "()")))))) (Term.Lab "()")))))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.compact_3a_Unpack.empty» : Def :=
  ⟨"compact_3a_Unpack.empty",
    (Term.Ref "compact_3a_Run"),
    (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Run") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) (Term.Lab "()")))),
    false⟩

def «wholeVersion.compact_3a_Unpack.end» : Def :=
  ⟨"compact_3a_Unpack.end",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")) (Term.All Quan.Q1 (Term.Ref "compact_3a_Bytes") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "compact_3a_Unpack"))))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.ended") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.one") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.run") (Term.Var 3)) (Term.Ref "compact_3a_Unpack.empty")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__lt") (Term.App Quan.Q1 (Term.Ref "U32.from__nat") (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.length") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")) (Term.Var 0)))) (Term.Ref "compact_3a_Unpack.ROOM")))) (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Unpack") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Mode.idle") (Term.Lab "()")) (Term.Lab "()"))))))))) Term.Efq))))) (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.compact_3a_Unpack.ended» : Def :=
  ⟨"compact_3a_Unpack.ended",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "compact_3a_Unpack") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "compact_3a_Unpack")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.compact_3a_Unpack.go» : Def :=
  ⟨"compact_3a_Unpack.go",
    (Term.All Quan.Q1 (Term.Ref "compact_3a_Bytes") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "compact_3a_Unpack")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "compact_3a_Unpack")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.go") (Term.Var 1)) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.next") (Term.Var 0)) (Term.Var 2))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.compact_3a_Unpack.idle» : Def :=
  ⟨"compact_3a_Unpack.idle",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.All Quan.Q1 (Term.Ref "compact_3a_Bytes") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "compact_3a_Unpack"))))))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Unpack") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Mode.idle") (Term.Lab "()")) (Term.Lab "()")))))) (Term.Lab "()"))))))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.end") (Term.Var 0)) (Term.Var 2)) (Term.Var 1))))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Unpack") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Mode.ref") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))) (Term.Lab "()")))))) (Term.Lab "()"))))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Unpack") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Mode.tag") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))) (Term.Lab "()")))))) (Term.Lab "()"))))))) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.compact_3a_Unpack.index» : Def :=
  ⟨"compact_3a_Unpack.index",
    (Term.All Quan.Q1 (Term.Ref "Num") (Term.Ref "U32")),
    (Term.Prj (Term.Mat "Num" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 1) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.compact_3a_Unpack.next» : Def :=
  ⟨"compact_3a_Unpack.next",
    (Term.All Quan.Q1 (Term.Ref "compact_3a_Unpack") (Term.All Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "compact_3a_Unpack")))),
    (Term.Prj (Term.Mat "compact_3a_Unpack" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Prj (Term.Mat "compact_3a_Mode.idle" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.idle") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 0))) (Term.Ref "U32.lit253"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 0))) (Term.Ref "U32.lit254"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 0))) (Term.Ref "U32.lit255"))) (Term.Var 0)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1))) Term.Efq) Term.Efq) (Term.Mat "compact_3a_Mode.tag" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Unpack") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.add") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Mode.idle") (Term.Lab "()")) (Term.Lab "()")))))) (Term.Lab "()")))) Term.Efq) Term.Efq))) (Term.Mat "compact_3a_Mode.ref" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.copy") (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "compact_3a_Unpack.part") (Term.App Quan.Q1 (Term.Ref "U32.to__nat") (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.index") (Term.App Quan.Q1 (Term.Ref "Num.next") (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))))))) (Term.Var 5))) (Term.Var 6)) (Term.Var 5)) (Term.Var 4))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Unpack") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Mode.ref") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Var 2) (Term.Var 1)) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Lab "()"))) (Term.Lab "()")))))) (Term.Lab "()")))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Unpack") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Mode.ref") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Var 2) (Term.Var 1)) (Term.Lab "()")))) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Lab "()"))) (Term.Lab "()")))))) (Term.Lab "()")))) Term.Efq) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Unpack") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Mode.ref") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Var 2) (Term.Var 1)) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Lab "()"))) (Term.Lab "()")))))) (Term.Lab "()")))) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Unpack") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Mode.ref") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Var 1))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Lab "()"))) (Term.Lab "()")))))) (Term.Lab "()")))) Term.Efq) Term.Efq)))))) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «wholeVersion.compact_3a_Unpack.of» : Def :=
  ⟨"compact_3a_Unpack.of",
    (Term.All Quan.Q1 (Term.Ref "compact_3a_Bytes") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes"))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.text") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.go") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Ref "compact_3a_Unpack.start") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.compact_3a_Unpack.one» : Def :=
  ⟨"compact_3a_Unpack.one",
    (Term.All Quan.Q1 (Term.Ref "compact_3a_Run") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "compact_3a_Run" (Term.Prj (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq)))))) Term.Efq) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq))) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq))) Term.Efq)))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq)))))))) Term.Efq)),
    false⟩

def «wholeVersion.compact_3a_Unpack.part» : Def :=
  ⟨"compact_3a_Unpack.part",
    (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.at") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__eq") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.length") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes")) (Term.Var 0)))) (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "compact_3a_Unpack.part") (Term.Var 2)) (Term.Var 0))) Term.Efq))))) Term.Efq)))),
    false⟩

def «wholeVersion.compact_3a_Unpack.read» : Def :=
  ⟨"compact_3a_Unpack.read",
    (Term.All Quan.Q1 (Term.Ref "compact_3a_Bytes") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.book") (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.of") (Term.Var 0)))),
    false⟩

def «wholeVersion.compact_3a_Unpack.run» : Def :=
  ⟨"compact_3a_Unpack.run",
    (Term.All Quan.Q1 (Term.Ref "compact_3a_Bytes") (Term.All Quan.Q1 (Term.Ref "compact_3a_Run") (Term.Ref "compact_3a_Run"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "compact_3a_Run" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.run") (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Run") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))) (Term.Lab "()"))))) Term.Efq)) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.run") (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Run") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read.step") (Term.Var 0)) (Term.Var 1)) (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) (Term.Lab "()"))))) Term.Efq)) Term.Efq))) Term.Efq))) (Term.Var 0)) (Term.Var 1)))))) Term.Efq)) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.compact_3a_Unpack.start» : Def :=
  ⟨"compact_3a_Unpack.start",
    (Term.Ref "compact_3a_Unpack"),
    (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Unpack") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "compact_3a_Mode.idle") (Term.Lab "()")) (Term.Lab "()")))))),
    false⟩

def «wholeVersion.compact_3a_Unpack.text» : Def :=
  ⟨"compact_3a_Unpack.text",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "compact_3a_Unpack")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "compact_3a_Bytes"))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "compact_3a_Unpack" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "compact_3a_Mode.idle" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Ask.read» : Def :=
  ⟨"Ask.read",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "ImpliedVerdict")) (Term.Ref "Cmd"))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Batch.cmd") (Term.App Quan.Q1 (Term.Ref "Batch.read") (Term.Var 1))) (Term.Var 0))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Batch» : Def :=
  ⟨"Batch",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Batch"]) (Term.App Quan.Q1 (Term.Ref "Batch.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Batch.arms» : Def :=
  ⟨"Batch.arms",
    (Term.All Quan.Q1 (Term.Enu ["Batch"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Batch" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Asked")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Question")) (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «wholeVersion.Batch.ask» : Def :=
  ⟨"Batch.ask",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Claim")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Tag")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Batch")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Batch")))))),
    (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Batch" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Batch") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Asked") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Position") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))))),
    false⟩

def «wholeVersion.Batch.close» : Def :=
  ⟨"Batch.close",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Tag")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Batch")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Batch")))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Batch" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Batch") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Question") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))),
    false⟩

def «wholeVersion.Batch.cmd» : Def :=
  ⟨"Batch.cmd",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Batch")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "ImpliedVerdict")) (Term.Ref "Cmd"))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Batch" (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Cmd.ask") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()")))))) Term.Efq) Term.Efq))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()"))) Term.Efq) Term.Efq)))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()"))))))),
    false⟩

def «wholeVersion.Batch.read» : Def :=
  ⟨"Batch.read",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Batch"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Batch") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Term.Enu" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Batch.close") (Term.App Quan.Q1 (Term.Ref "Tag.read") (Term.App Quan.Q1 (Term.Ref "Name.byte") (Term.Var 3)))) (Term.App Quan.Q1 (Term.Ref "Batch.read") (Term.Var 0))) Term.Efq))) Term.Efq))))) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Batch.ask") (Term.Var 5)) (Term.App Quan.Q1 (Term.Ref "Claim.read") (Term.App Quan.Q1 (Term.Ref "Name.byte") (Term.Var 4)))) (Term.App Quan.Q1 (Term.Ref "Tag.read") (Term.App Quan.Q1 (Term.Ref "Name.byte") (Term.Var 3)))) (Term.App Quan.Q1 (Term.Ref "Batch.read") (Term.Var 0))) Term.Efq))) Term.Efq))))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq))) Term.Efq))))) Term.Efq) Term.Efq) Term.Efq)))))))) Term.Efq)))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq))) Term.Efq))))) Term.Efq)))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq))) Term.Efq)))))))))))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.Byte.num» : Def :=
  ⟨"Byte.num",
    (Term.All Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.Ref "Nat")),
    (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.Ref "U32.to__nat") (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 0)))),
    false⟩

def «wholeVersion.Bytes» : Def :=
  ⟨"Bytes",
    (Term.Typ (Term.Lab "Q2")),
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    false⟩

def «wholeVersion.Claim.read» : Def :=
  ⟨"Claim.read",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Claim"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Claim.Proven") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Claim.True") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))),
    false⟩

def «wholeVersion.Cmd» : Def :=
  ⟨"Cmd",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Cmd.begin", "Cmd.more", "Cmd.open", "Cmd.edit", "Cmd.ask", "Cmd.page", "Cmd.bad"]) (Term.App Quan.Q1 (Term.Ref "Cmd.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Cmd.arms» : Def :=
  ⟨"Cmd.arms",
    (Term.All Quan.Q1 (Term.Enu ["Cmd.begin", "Cmd.more", "Cmd.open", "Cmd.edit", "Cmd.ask", "Cmd.page", "Cmd.bad"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Cmd.begin" (Term.Enu ["()"]) (Term.Mat "Cmd.more" (Term.Sig Quan.Q1 (Term.Ref "Bytes") (Term.Enu ["()"])) (Term.Mat "Cmd.open" (Term.Sig Quan.Q1 (Term.Ref "U32") (Term.Sig Quan.Q1 (Term.Ref "Names") (Term.Enu ["()"]))) (Term.Mat "Cmd.edit" (Term.Sig Quan.Q1 (Term.Ref "Change") (Term.Enu ["()"])) (Term.Mat "Cmd.ask" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Question")) (Term.Sig Quan.Q1 (Term.Ref "ImpliedVerdict") (Term.Enu ["()"]))) (Term.Mat "Cmd.page" (Term.Sig Quan.Q1 (Term.Ref "U32") (Term.Sig Quan.Q1 (Term.Ref "Limits") (Term.Enu ["()"]))) (Term.Mat "Cmd.bad" (Term.Enu ["()"]) Term.Efq))))))),
    false⟩

def «wholeVersion.Cmd.of» : Def :=
  ⟨"Cmd.of",
    (Term.All Quan.Q1 (Term.Ref "Letter") (Term.All Quan.Q1 (Term.Ref "Bytes") (Term.Ref "Cmd"))),
    (Term.Prj (Term.Mat "Letter.i" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Cmd.begin") (Term.Lab "()"))) Term.Efq) (Term.Mat "Letter.b" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Cmd.more") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) Term.Efq) (Term.Mat "Letter.o" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Open.num") (Term.App Quan.Q1 (Term.Ref "Num.next") (Term.Var 0)))) Term.Efq) (Term.Mat "Letter.e" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Edit.read") (Term.App Quan.Q1 (Term.Ref "Book.read") (Term.Var 0)))) Term.Efq) (Term.Mat "Letter.q" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Implied.cmd") (Term.Var 0))) Term.Efq) (Term.Mat "Letter.p" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Page.num") (Term.App Quan.Q1 (Term.Ref "Num.next") (Term.Var 0)))) Term.Efq) (Term.Mat "Letter.no" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()"))) Term.Efq) Term.Efq)))))))),
    false⟩

def «wholeVersion.Cmd.read» : Def :=
  ⟨"Cmd.read",
    (Term.All Quan.Q1 (Term.Ref "Bytes") (Term.Ref "Cmd")),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmd.of") (Term.App Quan.Q2 (Term.Ref "Letter.of") (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 1)))) (Term.Var 0)) Term.Efq))))) (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Cmds.read» : Def :=
  ⟨"Cmds.read",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bytes")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Cmd"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmd.read") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmds.read") (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Edit.read» : Def :=
  ⟨"Edit.read",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))) (Term.Ref "Cmd")),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Term.Enu" (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Cmd.edit") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Change.put") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()")) Term.Efq) Term.Efq)))))) Term.Efq))))) Term.Efq) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Cmd.edit") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Change.before") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Mat "Nil" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Cmd.edit") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Change.drop") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq) Term.Efq)))) Term.Efq))))) Term.Efq) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()")) Term.Efq) Term.Efq))) Term.Efq))))) Term.Efq) Term.Efq)))))))) Term.Efq)))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()")) Term.Efq) Term.Efq))) Term.Efq)))))))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()")) Term.Efq)))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.Implied.cmd» : Def :=
  ⟨"Implied.cmd",
    (Term.All Quan.Q1 (Term.Ref "Bytes") (Term.Ref "Cmd")),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Ask.read") (Term.App Quan.Q1 (Term.Ref "Book.read") (Term.Var 0))) (Term.App Quan.Q1 (Term.Ref "Implied.read") (Term.App Quan.Q2 (Term.Ref "Byte.num") (Term.Var 1)))) Term.Efq))))) (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Implied.read» : Def :=
  ⟨"Implied.read",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "ImpliedVerdict"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "ImpliedVerdict.Nothing") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "ImpliedVerdict.Found") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "ImpliedVerdict.None") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))) Term.Efq)))) Term.Efq))),
    false⟩

def «wholeVersion.Letter» : Def :=
  ⟨"Letter",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Letter.i", "Letter.b", "Letter.o", "Letter.e", "Letter.q", "Letter.p", "Letter.no"]) (Term.App Quan.Q1 (Term.Ref "Letter.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Letter.arms» : Def :=
  ⟨"Letter.arms",
    (Term.All Quan.Q1 (Term.Enu ["Letter.i", "Letter.b", "Letter.o", "Letter.e", "Letter.q", "Letter.p", "Letter.no"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Letter.i" (Term.Enu ["()"]) (Term.Mat "Letter.b" (Term.Enu ["()"]) (Term.Mat "Letter.o" (Term.Enu ["()"]) (Term.Mat "Letter.e" (Term.Enu ["()"]) (Term.Mat "Letter.q" (Term.Enu ["()"]) (Term.Mat "Letter.p" (Term.Enu ["()"]) (Term.Mat "Letter.no" (Term.Enu ["()"]) Term.Efq))))))),
    false⟩

def «wholeVersion.Letter.of» : Def :=
  ⟨"Letter.of",
    (Term.All Quan.Q2 (Term.Ref "U32") (Term.Ref "Letter")),
    (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "Letter")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit73"))) (Term.Tup Quan.Q1 (Term.Lab "Letter.i") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "Letter")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit66"))) (Term.Tup Quan.Q1 (Term.Lab "Letter.b") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "Letter")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit79"))) (Term.Tup Quan.Q1 (Term.Lab "Letter.o") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "Letter")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit69"))) (Term.Tup Quan.Q1 (Term.Lab "Letter.e") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "Letter")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit81"))) (Term.Tup Quan.Q1 (Term.Lab "Letter.q") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "Letter")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit80"))) (Term.Tup Quan.Q1 (Term.Lab "Letter.p") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Letter.no") (Term.Lab "()"))))))))),
    false⟩

def «wholeVersion.Name.byte» : Def :=
  ⟨"Name.byte",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Nat")),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Mat "()" (Term.App Quan.Q2 (Term.Ref "Byte.num") (Term.Var 0)) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Form.nat 255) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Form.nat 255))))),
    false⟩

def «wholeVersion.Names» : Def :=
  ⟨"Names",
    (Term.Typ (Term.Lab "Q2")),
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    false⟩

def «wholeVersion.Open.num» : Def :=
  ⟨"Open.num",
    (Term.All Quan.Q1 (Term.Ref "Num") (Term.Ref "Cmd")),
    (Term.Prj (Term.Mat "Num" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Open.read") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Book.read") (Term.Var 0))) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.Open.read» : Def :=
  ⟨"Open.read",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))) (Term.Ref "Cmd"))),
    (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Term.Enu" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Cmd.open") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) Term.Efq) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()")) Term.Efq) Term.Efq)))))) Term.Efq))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()")) Term.Efq) Term.Efq))) Term.Efq)))))))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()")) Term.Efq)))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Cmd.bad") (Term.Lab "()"))))))),
    false⟩

def «wholeVersion.Page.four» : Def :=
  ⟨"Page.four",
    (Term.All Quan.Q1 (Term.Ref "Num") (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Cmd")))))),
    (Term.Prj (Term.Mat "Num" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Cmd.page") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Limits") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()")))))) (Term.Lab "()")))))))) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.Page.num» : Def :=
  ⟨"Page.num",
    (Term.All Quan.Q1 (Term.Ref "Num") (Term.Ref "Cmd")),
    (Term.Prj (Term.Mat "Num" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Page.one") (Term.App Quan.Q1 (Term.Ref "Num.next") (Term.Var 0))) (Term.Var 1)) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.Page.one» : Def :=
  ⟨"Page.one",
    (Term.All Quan.Q1 (Term.Ref "Num") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Cmd"))),
    (Term.Prj (Term.Mat "Num" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Page.two") (Term.App Quan.Q1 (Term.Ref "Num.next") (Term.Var 1))) (Term.Var 0)) (Term.Var 2))) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.Page.three» : Def :=
  ⟨"Page.three",
    (Term.All Quan.Q1 (Term.Ref "Num") (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Cmd"))))),
    (Term.Prj (Term.Mat "Num" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Page.four") (Term.App Quan.Q1 (Term.Ref "Num.next") (Term.Var 3))) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Var 4))))) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.Page.two» : Def :=
  ⟨"Page.two",
    (Term.All Quan.Q1 (Term.Ref "Num") (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Cmd")))),
    (Term.Prj (Term.Mat "Num" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Page.three") (Term.App Quan.Q1 (Term.Ref "Num.next") (Term.Var 2))) (Term.Var 1)) (Term.Var 0)) (Term.Var 3)))) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.Reply» : Def :=
  ⟨"Reply",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Reply"]) (Term.App Quan.Q1 (Term.Ref "Reply.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Reply.arms» : Def :=
  ⟨"Reply.arms",
    (Term.All Quan.Q1 (Term.Enu ["Reply"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Reply" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Row")) (Term.Sig Quan.Q1 (Term.Ref "U32") (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Enu ["()"])))) Term.Efq),
    false⟩

def «wholeVersion.Sent» : Def :=
  ⟨"Sent",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Sent.bytes", "Sent.book", "Sent.asked"]) (Term.App Quan.Q1 (Term.Ref "Sent.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.Sent.after» : Def :=
  ⟨"Sent.after",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Cmd")) (Term.All Quan.Q1 (Term.Ref "Sent") (Term.Ref "Sent"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Sent.after") (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Sent.next") (Term.Var 0)) (Term.Var 2)))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.Sent.arms» : Def :=
  ⟨"Sent.arms",
    (Term.All Quan.Q1 (Term.Enu ["Sent.bytes", "Sent.book", "Sent.asked"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Sent.bytes" (Term.Sig Quan.Q1 (Term.Ref "Bytes") (Term.Enu ["()"])) (Term.Mat "Sent.book" (Term.Sig Quan.Q1 (Term.Ref "Instance") (Term.Enu ["()"])) (Term.Mat "Sent.asked" (Term.Sig Quan.Q1 (Term.Ref "Instance") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Question")) (Term.Sig Quan.Q1 (Term.Ref "ImpliedVerdict") (Term.Enu ["()"])))) Term.Efq))),
    false⟩

def «wholeVersion.Sent.next» : Def :=
  ⟨"Sent.next",
    (Term.All Quan.Q1 (Term.Ref "Sent") (Term.All Quan.Q1 (Term.Ref "Cmd") (Term.Ref "Sent"))),
    (Term.Prj (Term.Mat "Sent.bytes" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Cmd.begin" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Sent.bytes") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) (Term.Mat "Cmd.more" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Sent.bytes") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) (Term.Mat "Cmd.open" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Sent.read") (Term.App Quan.Q1 (Term.Ref "compact_3a_Unpack.read") (Term.Var 2))) (Term.Var 0)) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Sent.bytes") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))))))) Term.Efq))) (Term.Mat "Sent.book" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Cmd.begin" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Sent.bytes") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) (Term.Mat "Cmd.edit" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Sent.book") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Instance.change") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) (Term.Mat "Cmd.ask" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Sent.asked") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Sent.book") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))))))) Term.Efq))) (Term.Mat "Sent.asked" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Cmd.begin" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Sent.bytes") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) (Term.Mat "Cmd.edit" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Sent.book") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Instance.change") (Term.Var 3)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) (Term.Mat "Cmd.ask" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Sent.asked") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Sent.asked") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))))))))) Term.Efq))))))) Term.Efq)))),
    false⟩

def «wholeVersion.Sent.read» : Def :=
  ⟨"Sent.read",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))) (Term.All Quan.Q1 (Term.Ref "Names") (Term.Ref "Sent"))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Sent.book") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Instance") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Sent.bytes") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.Tag.read» : Def :=
  ⟨"Tag.read",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Tag"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Ignore") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Obey") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Break") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))) Term.Efq)))) Term.Efq))),
    false⟩

def «wholeVersion.reply_3a_By.read» : Def :=
  ⟨"reply_3a_By.read",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "reply_3a_Name"))),
    (Term.Prj (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.reply_3a_Changes.read» : Def :=
  ⟨"reply_3a_Changes.read",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "reply_3a_Piece")))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Items.read.qvv_3") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))),
    false⟩

def «wholeVersion.reply_3a_Choice.read» : Def :=
  ⟨"reply_3a_Choice.read",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Choice"))),
    (Term.Prj (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Choice") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.reply_3a_Choices.read» : Def :=
  ⟨"reply_3a_Choices.read",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Choice")))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Items.read.qvv_4") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))),
    false⟩

def «wholeVersion.reply_3a_Def.read» : Def :=
  ⟨"reply_3a_Def.read",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Def"))),
    (Term.Prj (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Lab "()")))))) (Term.Lab "()"))) Term.Efq))))))) (Term.Mat "Term.Prj" (Term.Prj (Term.Prj (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Lab "()")))))) (Term.Lab "()"))) Term.Efq) Term.Efq))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))),
    false⟩

def «wholeVersion.reply_3a_Defs.skip» : Def :=
  ⟨"reply_3a_Defs.skip",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Var 1)))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Defs.skip") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.reply_3a_Defs.tail» : Def :=
  ⟨"reply_3a_Defs.tail",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 0) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.reply_3a_Edit.of» : Def :=
  ⟨"reply_3a_Edit.of",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "reply_3a_Name") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Change")))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Change.before") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Lab "()"))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Change.put") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq))))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.reply_3a_Edit.read» : Def :=
  ⟨"reply_3a_Edit.read",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Change"))),
    (Term.Prj (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Change.drop") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Lab "()"))) Term.Efq))) (Term.Mat "Term.Mat" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Edit.of") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 4))) (Term.Ref "U32.lit98"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 3))) (Term.Ref "U32.lit1"))) (Term.Var 2)) (Term.App Quan.Q1 (Term.Ref "reply_3a_Def.read") (Term.Var 1))) Term.Efq))))) Term.Efq) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq))))) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))),
    false⟩

def «wholeVersion.reply_3a_Edits.read» : Def :=
  ⟨"reply_3a_Edits.read",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Change")))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Items.read.qvv_5") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))),
    false⟩

def «wholeVersion.reply_3a_Flag.read» : Def :=
  ⟨"reply_3a_Flag.read",
    (Term.All Quan.Q2 (Term.Ref "U32") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Bool"))),
    (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Bool"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit49"))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Bool"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit48"))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))),
    false⟩

def «wholeVersion.reply_3a_Head» : Def :=
  ⟨"reply_3a_Head",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["reply_3a_Head"]) (Term.App Quan.Q1 (Term.Ref "reply_3a_Head.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.reply_3a_Head.arms» : Def :=
  ⟨"reply_3a_Head.arms",
    (Term.All Quan.Q1 (Term.Enu ["reply_3a_Head"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "reply_3a_Head" (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.Sig Quan.Q1 (Term.Ref "U32") (Term.Enu ["()"])))) Term.Efq),
    false⟩

def «wholeVersion.reply_3a_Head.take» : Def :=
  ⟨"reply_3a_Head.take",
    (Term.All Quan.Q1 (Term.Ref "reply_3a_Was") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "reply_3a_Taken"))))))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Taken.of") (Term.App Quan.Q1 (Term.Ref "U32.to__nat") (Term.Var 2))) (Term.App Quan.Q1 (Term.Ref "reply_3a_Verdict.read") (Term.Var 1))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Var 0))))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Taken.of") (Term.App Quan.Q1 (Term.Ref "U32.to__nat") (Term.Var 2))) (Term.App Quan.Q1 (Term.Ref "reply_3a_Verdict.read") (Term.Var 1))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Var 0))))) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Taken.of") (Term.App Quan.Q1 (Term.Ref "U32.to__nat") (Term.Var 6))) (Term.App Quan.Q1 (Term.Ref "reply_3a_Verdict.read") (Term.Var 5))) (Term.App Quan.Q1 (Term.Ref "reply_3a_Worlds.read") (Term.Var 3))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Hints.read") (Term.Var 7)) (Term.Var 2))) (Term.Var 0)) Term.Efq))) Term.Efq))))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))) Term.Efq) Term.Efq) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Term.Ann" (Term.Prj (Term.Prj (Term.Mat "Term.Var" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Taken.of") (Term.Var 4)) (Term.App Quan.Q1 (Term.Ref "reply_3a_Verdict.read") (Term.Var 6))) (Term.App Quan.Q1 (Term.Ref "reply_3a_Worlds.read") (Term.Var 3))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Hints.read") (Term.Var 9)) (Term.Var 2))) (Term.Var 0)) Term.Efq))) Term.Efq))))) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq))) Term.Efq))))) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq))) Term.Efq)))))))))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq))) Term.Efq)))))))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))) Term.Efq) Term.Efq) Term.Efq)))))) Term.Efq)))) Term.Efq)))) Term.Efq)))),
    false⟩

def «wholeVersion.reply_3a_Hint.fuel» : Def :=
  ⟨"reply_3a_Hint.fuel",
    (Term.All Quan.Q1 (Term.Ref "Num") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Hint"))),
    (Term.Prj (Term.Mat "Num" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Hint.fuel") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.reply_3a_Hint.guess» : Def :=
  ⟨"reply_3a_Hint.guess",
    (Term.All Quan.Q1 (Term.Ref "Num") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Change"))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "reply_3a_Name")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Hint"))))),
    (Term.Prj (Term.Mat "Num" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Hint.guess") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) (Term.Lab "()")))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) Term.Efq))) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.reply_3a_Hint.made» : Def :=
  ⟨"reply_3a_Hint.made",
    (Term.All Quan.Q1 (Term.Ref "reply_3a_Was") (Term.All Quan.Q1 (Term.Ref "reply_3a_Mark") (Term.All Quan.Q1 (Term.Ref "reply_3a_Name") (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Hint"))))))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "reply_3a_Mark.partial" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Term.Enu" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.map") (Term.Lab "Q2")) (Term.Ref "Instance")) (Term.Ref "Hint")) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Hint.partial") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Instance.read") (Term.Var 3)) (Term.Var 0)))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))) Term.Efq) (Term.Mat "reply_3a_Mark.fix" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Term.Enu" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.map") (Term.Lab "Q2")) (Term.Ref "Instance")) (Term.Ref "Hint")) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Hint.fix") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Instance.read") (Term.Var 3)) (Term.Var 0)))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))) Term.Efq) (Term.Mat "reply_3a_Mark.cut" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.map") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Choice"))) (Term.Ref "Hint")) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Hint.cut") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) (Term.App Quan.Q1 (Term.Ref "reply_3a_Choices.read") (Term.Var 1)))))) Term.Efq) (Term.Mat "reply_3a_Mark.refused" (Term.Mat "()" (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.map") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Choice"))) (Term.Ref "Hint")) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Hint.refused") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))))) (Term.App Quan.Q1 (Term.Ref "reply_3a_Choices.read") (Term.Var 1))))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))) Term.Efq) (Term.Mat "reply_3a_Mark.missing" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Hint.missing") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_By.read") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Lab "()")))))) Term.Efq) (Term.Mat "reply_3a_Mark.twice" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Hint.twice") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_By.read") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Lab "()")))))) Term.Efq) (Term.Mat "reply_3a_Mark.gave__up" (Term.Mat "()" (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.map") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Choice"))) (Term.Ref "Hint")) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Hint.gave__up") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))))) (Term.App Quan.Q1 (Term.Ref "reply_3a_Choices.read") (Term.Var 1))))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))) Term.Efq) (Term.Mat "reply_3a_Mark.headed" (Term.Mat "()" (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Term.Enu" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.map") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Choice"))) (Term.Ref "Hint")) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Hint.headed") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()")))))))) (Term.App Quan.Q1 (Term.Ref "reply_3a_Choices.read") (Term.Var 1))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))) Term.Efq) (Term.Mat "reply_3a_Mark.fuel" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Hint.fuel") (Term.App Quan.Q1 (Term.Ref "Num.next") (Term.Var 2)))))) Term.Efq) (Term.Mat "reply_3a_Mark.open" (Term.Mat "()" (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Hint.open") (Term.Var 2)) (Term.App Quan.Q1 (Term.Ref "Claim.read") (Term.App Quan.Q2 (Term.Ref "Byte.num") (Term.Var 4)))) (Term.App Quan.Q1 (Term.Ref "Tag.read") (Term.App Quan.Q2 (Term.Ref "Byte.num") (Term.Var 3)))))) Term.Efq) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))) Term.Efq) (Term.Mat "reply_3a_Mark.guess" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Term.Enu" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Hint.guess") (Term.App Quan.Q1 (Term.Ref "Num.next") (Term.Var 2))) (Term.App Quan.Q1 (Term.Ref "reply_3a_Edits.read") (Term.Var 1))) (Term.Var 0)) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))))))))))))))),
    false⟩

def «wholeVersion.reply_3a_Hint.open» : Def :=
  ⟨"reply_3a_Hint.open",
    (Term.All Quan.Q1 (Term.Ref "reply_3a_Name") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Claim")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Tag")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Hint"))))),
    (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Hint.open") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Position") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))),
    false⟩

def «wholeVersion.reply_3a_Hint.read» : Def :=
  ⟨"reply_3a_Hint.read",
    (Term.All Quan.Q1 (Term.Ref "reply_3a_Was") (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Hint")))),
    (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Term.Mat" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Hint.made") (Term.Var 4)) (Term.App Quan.Q2 (Term.Ref "reply_3a_Mark.of") (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 3)))) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) Term.Efq))))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))),
    false⟩

def «wholeVersion.reply_3a_Hints.go» : Def :=
  ⟨"reply_3a_Hints.go",
    (Term.All Quan.Q2 (Term.Ref "reply_3a_Was") (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Hint"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Hint")))))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "reply_3a_Hints.go") (Term.Var 3)) (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "reply_3a_Items.put") (Term.Ref "Hint")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Hint.read") (Term.Var 3)) (Term.Var 1))) (Term.Var 0)))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))))),
    false⟩

def «wholeVersion.reply_3a_Hints.read» : Def :=
  ⟨"reply_3a_Hints.read",
    (Term.All Quan.Q1 (Term.Ref "reply_3a_Was") (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Hint"))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "reply_3a_Hints.go") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))))),
    false⟩

def «wholeVersion.reply_3a_Instance.of» : Def :=
  ⟨"reply_3a_Instance.of",
    (Term.All Quan.Q1 (Term.Ref "reply_3a_Was") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "reply_3a_Piece"))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "reply_3a_Piece"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Instance"))))),
    (Term.Prj (Term.Mat "reply_3a_Was" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Instance") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Pieces.fill") (Term.Var 0)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Opens.names") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Pieces.fill") (Term.Var 1)) (Term.Var 2))) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.reply_3a_Instance.read» : Def :=
  ⟨"reply_3a_Instance.read",
    (Term.All Quan.Q1 (Term.Ref "reply_3a_Was") (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Instance")))),
    (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Term.Ann" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Instance.of") (Term.Var 2)) (Term.App Quan.Q1 (Term.Ref "reply_3a_Changes.read") (Term.Var 1))) (Term.App Quan.Q1 (Term.Ref "reply_3a_Changes.read") (Term.Var 0))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))),
    false⟩

def «wholeVersion.reply_3a_Items.put» : Def :=
  ⟨"reply_3a_Items.put",
    (Term.All Quan.Q0 (Term.Typ (Term.Lab "Q2")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Var 1))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Var 2)))))),
    (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))),
    false⟩

def «wholeVersion.reply_3a_Items.read.qvv_1» : Def :=
  ⟨"reply_3a_Items.read.qvv_1",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term"))))),
    (Term.Prj (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Items.read.qvv_1") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "reply_3a_Items.put") (Term.Ref "Term")) (Term.App Quan.Q1 (Term.Ann (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Term")))) (Term.Var 1))) (Term.Var 0)))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))),
    false⟩

def «wholeVersion.reply_3a_Items.read.qvv_2» : Def :=
  ⟨"reply_3a_Items.read.qvv_2",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")))))),
    (Term.Prj (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Items.read.qvv_2") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "reply_3a_Items.put") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term"))) (Term.App Quan.Q1 (Term.Ref "reply_3a_World.read") (Term.Var 1))) (Term.Var 0)))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))),
    false⟩

def «wholeVersion.reply_3a_Items.read.qvv_3» : Def :=
  ⟨"reply_3a_Items.read.qvv_3",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "reply_3a_Piece"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "reply_3a_Piece"))))),
    (Term.Prj (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Items.read.qvv_3") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "reply_3a_Items.put") (Term.Ref "reply_3a_Piece")) (Term.App Quan.Q1 (Term.Ref "reply_3a_Piece.read") (Term.Var 1))) (Term.Var 0)))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))),
    false⟩

def «wholeVersion.reply_3a_Items.read.qvv_4» : Def :=
  ⟨"reply_3a_Items.read.qvv_4",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Choice"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Choice"))))),
    (Term.Prj (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Items.read.qvv_4") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "reply_3a_Items.put") (Term.Ref "Choice")) (Term.App Quan.Q1 (Term.Ref "reply_3a_Choice.read") (Term.Var 1))) (Term.Var 0)))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))),
    false⟩

def «wholeVersion.reply_3a_Items.read.qvv_5» : Def :=
  ⟨"reply_3a_Items.read.qvv_5",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Change"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Change"))))),
    (Term.Prj (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Items.read.qvv_5") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "reply_3a_Items.put") (Term.Ref "Change")) (Term.App Quan.Q1 (Term.Ref "reply_3a_Edit.read") (Term.Var 1))) (Term.Var 0)))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))),
    false⟩

def «wholeVersion.reply_3a_Mark» : Def :=
  ⟨"reply_3a_Mark",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["reply_3a_Mark.partial", "reply_3a_Mark.fix", "reply_3a_Mark.cut", "reply_3a_Mark.refused", "reply_3a_Mark.missing",
 "reply_3a_Mark.twice", "reply_3a_Mark.gave__up", "reply_3a_Mark.headed", "reply_3a_Mark.fuel", "reply_3a_Mark.open",
 "reply_3a_Mark.guess", "reply_3a_Mark.no"]) (Term.App Quan.Q1 (Term.Ref "reply_3a_Mark.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.reply_3a_Mark.arms» : Def :=
  ⟨"reply_3a_Mark.arms",
    (Term.All Quan.Q1 (Term.Enu ["reply_3a_Mark.partial", "reply_3a_Mark.fix", "reply_3a_Mark.cut", "reply_3a_Mark.refused", "reply_3a_Mark.missing",
 "reply_3a_Mark.twice", "reply_3a_Mark.gave__up", "reply_3a_Mark.headed", "reply_3a_Mark.fuel", "reply_3a_Mark.open",
 "reply_3a_Mark.guess", "reply_3a_Mark.no"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "reply_3a_Mark.partial" (Term.Enu ["()"]) (Term.Mat "reply_3a_Mark.fix" (Term.Enu ["()"]) (Term.Mat "reply_3a_Mark.cut" (Term.Enu ["()"]) (Term.Mat "reply_3a_Mark.refused" (Term.Enu ["()"]) (Term.Mat "reply_3a_Mark.missing" (Term.Enu ["()"]) (Term.Mat "reply_3a_Mark.twice" (Term.Enu ["()"]) (Term.Mat "reply_3a_Mark.gave__up" (Term.Enu ["()"]) (Term.Mat "reply_3a_Mark.headed" (Term.Enu ["()"]) (Term.Mat "reply_3a_Mark.fuel" (Term.Enu ["()"]) (Term.Mat "reply_3a_Mark.open" (Term.Enu ["()"]) (Term.Mat "reply_3a_Mark.guess" (Term.Enu ["()"]) (Term.Mat "reply_3a_Mark.no" (Term.Enu ["()"]) Term.Efq)))))))))))),
    false⟩

def «wholeVersion.reply_3a_Mark.of» : Def :=
  ⟨"reply_3a_Mark.of",
    (Term.All Quan.Q2 (Term.Ref "U32") (Term.Ref "reply_3a_Mark")),
    (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "reply_3a_Mark")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit112"))) (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Mark.partial") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "reply_3a_Mark")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit120"))) (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Mark.fix") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "reply_3a_Mark")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit99"))) (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Mark.cut") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "reply_3a_Mark")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit114"))) (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Mark.refused") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "reply_3a_Mark")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit109"))) (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Mark.missing") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "reply_3a_Mark")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit116"))) (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Mark.twice") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "reply_3a_Mark")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit117"))) (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Mark.gave__up") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "reply_3a_Mark")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit104"))) (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Mark.headed") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "reply_3a_Mark")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit108"))) (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Mark.fuel") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "reply_3a_Mark")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit111"))) (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Mark.open") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "reply_3a_Mark")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit103"))) (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Mark.guess") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Mark.no") (Term.Lab "()")))))))))))))),
    false⟩

def «wholeVersion.reply_3a_Name» : Def :=
  ⟨"reply_3a_Name",
    (Term.Typ (Term.Lab "Q2")),
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    false⟩

def «wholeVersion.reply_3a_Num.x» : Def :=
  ⟨"reply_3a_Num.x",
    (Term.All Quan.Q1 (Term.Ref "Num") (Term.Ref "U32")),
    (Term.Prj (Term.Mat "Num" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 1) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.reply_3a_Opens.names» : Def :=
  ⟨"reply_3a_Opens.names",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "reply_3a_Name"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Opens.names") (Term.Var 0)) (Term.Lab "()")))) Term.Efq))) Term.Efq))))))))) Term.Efq))) Term.Efq))),
    false⟩

def «wholeVersion.reply_3a_Opens.of» : Def :=
  ⟨"reply_3a_Opens.of",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "reply_3a_Name")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Efq") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Efq") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Lab "()")))))) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Opens.of") (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.reply_3a_Piece» : Def :=
  ⟨"reply_3a_Piece",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["reply_3a_Piece.def", "reply_3a_Piece.run", "reply_3a_Piece.gone"]) (Term.App Quan.Q1 (Term.Ref "reply_3a_Piece.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.reply_3a_Piece.arms» : Def :=
  ⟨"reply_3a_Piece.arms",
    (Term.All Quan.Q1 (Term.Enu ["reply_3a_Piece.def", "reply_3a_Piece.run", "reply_3a_Piece.gone"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "reply_3a_Piece.def" (Term.Sig Quan.Q1 (Term.Ref "Def") (Term.Enu ["()"])) (Term.Mat "reply_3a_Piece.run" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Enu ["()"])) (Term.Mat "reply_3a_Piece.gone" (Term.Enu ["()"]) Term.Efq))),
    false⟩

def «wholeVersion.reply_3a_Piece.of» : Def :=
  ⟨"reply_3a_Piece.of",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "reply_3a_Piece"))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Piece.def") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Lab "()"))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.reply_3a_Piece.read» : Def :=
  ⟨"reply_3a_Piece.read",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "reply_3a_Piece"))),
    (Term.Prj (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Piece.gone") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Piece.run") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.to__nat") (Term.App Quan.Q1 (Term.Ref "reply_3a_Num.x") (Term.App Quan.Q1 (Term.Ref "Num.next") (Term.Var 0)))) (Term.Lab "()"))) (Term.Lab "()"))) Term.Efq))) (Term.Mat "Term.Var" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Piece.run") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Lab "()"))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Piece.of") (Term.App Quan.Q1 (Term.Ref "reply_3a_Def.read") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Var 0)))))))))),
    false⟩

def «wholeVersion.reply_3a_Pieces.fill» : Def :=
  ⟨"reply_3a_Pieces.fill",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "reply_3a_Piece")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "reply_3a_Piece.def" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Pieces.fill") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))) Term.Efq))) (Term.Mat "reply_3a_Piece.run" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Defs.skip") (Term.Var 2)) (Term.Var 0)) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Pieces.fill") (Term.Var 2)) (Term.Var 0))))) Term.Efq))) Term.Efq))) (Term.Mat "reply_3a_Piece.gone" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Pieces.fill") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "reply_3a_Defs.tail") (Term.Var 0)))) Term.Efq))) Term.Efq) Term.Efq))))) Term.Efq))),
    false⟩

def «wholeVersion.reply_3a_Reply.book» : Def :=
  ⟨"reply_3a_Reply.book",
    (Term.All Quan.Q2 (Term.Ref "reply_3a_Was") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "reply_3a_Head")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Reply"))))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Reply.of") (Term.Var 3)) (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "reply_3a_Rows.read") (Term.Var 4)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq))))))),
    false⟩

def «wholeVersion.reply_3a_Reply.left» : Def :=
  ⟨"reply_3a_Reply.left",
    (Term.All Quan.Q2 (Term.Ref "reply_3a_Was") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Ref "Num") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Reply"))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Num" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "reply_3a_Reply.table") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Table.read") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) Term.Efq))))) Term.Efq)))),
    false⟩

def «wholeVersion.reply_3a_Reply.of» : Def :=
  ⟨"reply_3a_Reply.of",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Row"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Reply"))))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Reply") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Lab "()"))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))),
    false⟩

def «wholeVersion.reply_3a_Reply.read» : Def :=
  ⟨"reply_3a_Reply.read",
    (Term.All Quan.Q1 (Term.Ref "Instance") (Term.All Quan.Q1 (Term.Ref "Bytes") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Reply")))),
    (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "reply_3a_Reply.left") (Term.App Quan.Q1 (Term.Ref "reply_3a_Was.of") (Term.Var 2))) (Term.App Quan.Q2 (Term.Ref "reply_3a_Flag.read") (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 1)))) (Term.App Quan.Q1 (Term.Ref "Num.next") (Term.Var 0))) Term.Efq))))) Term.Efq)))),
    false⟩

def «wholeVersion.reply_3a_Reply.table» : Def :=
  ⟨"reply_3a_Reply.table",
    (Term.All Quan.Q2 (Term.Ref "reply_3a_Was") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "reply_3a_Table") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Reply")))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "reply_3a_Table" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "reply_3a_Reply.book") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Book.read") (Term.Var 0))) Term.Efq))))) Term.Efq))))),
    false⟩

def «wholeVersion.reply_3a_Rows.read» : Def :=
  ⟨"reply_3a_Rows.read",
    (Term.All Quan.Q2 (Term.Ref "reply_3a_Was") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "reply_3a_Head")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Row")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Row"))))))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "reply_3a_Head" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Taken.then") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Head.take") (Term.Var 6)) (Term.App Quan.Q2 (Term.Ref "Byte.num") (Term.Var 4))) (Term.Var 3)) (Term.Var 5)) (Term.Var 1))) (Term.Var 0)) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "reply_3a_Rows.read") (Term.Var 8)) (Term.Var 4)) (Term.Var 1)) (Term.Var 0))))))) Term.Efq))) Term.Efq))))))) Term.Efq))) Term.Efq)))),
    false⟩

def «wholeVersion.reply_3a_Table» : Def :=
  ⟨"reply_3a_Table",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["reply_3a_Table"]) (Term.App Quan.Q1 (Term.Ref "reply_3a_Table.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.reply_3a_Table.arms» : Def :=
  ⟨"reply_3a_Table.arms",
    (Term.All Quan.Q1 (Term.Enu ["reply_3a_Table"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "reply_3a_Table" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "reply_3a_Head")) (Term.Sig Quan.Q1 (Term.Ref "Bytes") (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «wholeVersion.reply_3a_Table.next» : Def :=
  ⟨"reply_3a_Table.next",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bytes") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "reply_3a_Head")) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "reply_3a_Head")) (Term.Ref "reply_3a_Table")) (Term.Ref "reply_3a_Table"))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Table") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Var 1))))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.reply_3a_Table.read» : Def :=
  ⟨"reply_3a_Table.read",
    (Term.All Quan.Q1 (Term.Ref "Bytes") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "reply_3a_Head")) (Term.Ref "reply_3a_Table"))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Table.next") (Term.App Quan.Q1 (Term.Ref "U32.is__zero") (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 7)))) (Term.Var 1)) (Term.Var 0)) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Table.read") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Head") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Num.x") (Term.App Quan.Q1 (Term.Ref "Num.next") (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))))) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Table") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Table") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) Term.Efq) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Table") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Table") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Table") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Table") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))))))),
    false⟩

def «wholeVersion.reply_3a_Taken» : Def :=
  ⟨"reply_3a_Taken",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["reply_3a_Taken"]) (Term.App Quan.Q1 (Term.Ref "reply_3a_Taken.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.reply_3a_Taken.arms» : Def :=
  ⟨"reply_3a_Taken.arms",
    (Term.All Quan.Q1 (Term.Enu ["reply_3a_Taken"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "reply_3a_Taken" (Term.Sig Quan.Q1 (Term.Ref "Row") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «wholeVersion.reply_3a_Taken.of» : Def :=
  ⟨"reply_3a_Taken.of",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Verdict")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Hint"))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "reply_3a_Taken"))))))),
    (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Taken") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Row") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))))),
    false⟩

def «wholeVersion.reply_3a_Taken.then» : Def :=
  ⟨"reply_3a_Taken.then",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "reply_3a_Taken")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Row")) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Row")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Row"))))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Row")))))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "reply_3a_Taken" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))))) Term.Efq) Term.Efq))))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))) Term.Efq) Term.Efq))),
    false⟩

def «wholeVersion.reply_3a_Verdict.of» : Def :=
  ⟨"reply_3a_Verdict.of",
    (Term.All Quan.Q2 (Term.Ref "U32") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Verdict"))),
    (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Verdict"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit49"))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Verdict.Found") (Term.Lab "()")) (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Verdict"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit48"))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Verdict.None") (Term.Lab "()")) (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Verdict"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 0)) (Term.Ref "U32.lit63"))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Verdict.Unknown") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «wholeVersion.reply_3a_Verdict.read» : Def :=
  ⟨"reply_3a_Verdict.read",
    (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Verdict"))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.Ref "reply_3a_Verdict.of") (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 0)))),
    false⟩

def «wholeVersion.reply_3a_Was» : Def :=
  ⟨"reply_3a_Was",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["reply_3a_Was"]) (Term.App Quan.Q1 (Term.Ref "reply_3a_Was.arms") (Term.Var 0))),
    false⟩

def «wholeVersion.reply_3a_Was.arms» : Def :=
  ⟨"reply_3a_Was.arms",
    (Term.All Quan.Q1 (Term.Enu ["reply_3a_Was"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "reply_3a_Was" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «wholeVersion.reply_3a_Was.of» : Def :=
  ⟨"reply_3a_Was.of",
    (Term.All Quan.Q1 (Term.Ref "Instance") (Term.Ref "reply_3a_Was")),
    (Term.Prj (Term.Mat "Instance" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "reply_3a_Was") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Opens.of") (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq)),
    false⟩

def «wholeVersion.reply_3a_World.read» : Def :=
  ⟨"reply_3a_World.read",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Items.read.qvv_1") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))),
    false⟩

def «wholeVersion.reply_3a_Worlds.read» : Def :=
  ⟨"reply_3a_Worlds.read",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term"))))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Items.read.qvv_2") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))),
    false⟩

def wholeVersion : List Def :=
  [«wholeVersion.Asks»,
   «wholeVersion.Bool»,
   «wholeVersion.Bool.and»,
   «wholeVersion.Bool.arms»,
   «wholeVersion.Bool.cmp»,
   «wholeVersion.Bool.not»,
   «wholeVersion.Bool.or»,
   «wholeVersion.Bool.pick»,
   «wholeVersion.Cmp»,
   «wholeVersion.Cmp.arms»,
   «wholeVersion.Cmp.is__eq»,
   «wholeVersion.Cmp.is__gt»,
   «wholeVersion.Cmp.is__le»,
   «wholeVersion.Cmp.is__lt»,
   «wholeVersion.Defs.Found»,
   «wholeVersion.Either»,
   «wholeVersion.Either.arms»,
   «wholeVersion.Empty»,
   «wholeVersion.Empty.arms»,
   «wholeVersion.Found.Def»,
   «wholeVersion.Law.Found»,
   «wholeVersion.Law.Whole»,
   «wholeVersion.List»,
   «wholeVersion.List.append»,
   «wholeVersion.List.arms»,
   «wholeVersion.List.get»,
   «wholeVersion.List.length»,
   «wholeVersion.Maybe»,
   «wholeVersion.Maybe.arms»,
   «wholeVersion.Maybe.map»,
   «wholeVersion.Names.Def»,
   «wholeVersion.Nat»,
   «wholeVersion.Nat.add»,
   «wholeVersion.Nat.arms»,
   «wholeVersion.Nat.cmp»,
   «wholeVersion.Nat.double»,
   «wholeVersion.Nat.is__eq»,
   «wholeVersion.Nat.is__gt»,
   «wholeVersion.Nat.is__le»,
   «wholeVersion.Nat.is__lt»,
   «wholeVersion.Nat.sub»,
   «wholeVersion.Page.Found»,
   «wholeVersion.Question.Names»,
   «wholeVersion.Sigma»,
   «wholeVersion.Sigma.arms»,
   «wholeVersion.U32»,
   «wholeVersion.U32.arms»,
   «wholeVersion.U32.cmp»,
   «wholeVersion.U32.from__nat»,
   «wholeVersion.U32.inc»,
   «wholeVersion.U32.is__eq»,
   «wholeVersion.U32.is__lt»,
   «wholeVersion.U32.is__zero»,
   «wholeVersion.U32.lit0»,
   «wholeVersion.U32.lit1»,
   «wholeVersion.U32.lit103»,
   «wholeVersion.U32.lit104»,
   «wholeVersion.U32.lit108»,
   «wholeVersion.U32.lit109»,
   «wholeVersion.U32.lit111»,
   «wholeVersion.U32.lit112»,
   «wholeVersion.U32.lit114»,
   «wholeVersion.U32.lit116»,
   «wholeVersion.U32.lit117»,
   «wholeVersion.U32.lit120»,
   «wholeVersion.U32.lit253»,
   «wholeVersion.U32.lit254»,
   «wholeVersion.U32.lit255»,
   «wholeVersion.U32.lit48»,
   «wholeVersion.U32.lit49»,
   «wholeVersion.U32.lit50»,
   «wholeVersion.U32.lit63»,
   «wholeVersion.U32.lit66»,
   «wholeVersion.U32.lit69»,
   «wholeVersion.U32.lit73»,
   «wholeVersion.U32.lit79»,
   «wholeVersion.U32.lit80»,
   «wholeVersion.U32.lit81»,
   «wholeVersion.U32.lit8388608»,
   «wholeVersion.U32.lit98»,
   «wholeVersion.U32.lit99»,
   «wholeVersion.U32.or»,
   «wholeVersion.U32.shl»,
   «wholeVersion.U32.shln»,
   «wholeVersion.U32.to__nat»,
   «wholeVersion.Unit»,
   «wholeVersion.Unit.arms»,
   «wholeVersion.Word»,
   «wholeVersion.Word.Con»,
   «wholeVersion.Word.Con.arms»,
   «wholeVersion.Word.Nil»,
   «wholeVersion.Word.Nil.arms»,
   «wholeVersion.Word.cmp»,
   «wholeVersion.Word.cmp.fin»,
   «wholeVersion.Word.inc»,
   «wholeVersion.Word.or»,
   «wholeVersion.Word.shl»,
   «wholeVersion.Word.shl.put»,
   «wholeVersion.Word.to__nat»,
   «wholeVersion.Word.zero»,
   «wholeVersion.Book.read»,
   «wholeVersion.Book.read.all»,
   «wholeVersion.Book.read.ann»,
   «wholeVersion.Book.read.app»,
   «wholeVersion.Book.read.byte»,
   «wholeVersion.Book.read.def»,
   «wholeVersion.Book.read.defs»,
   «wholeVersion.Book.read.done»,
   «wholeVersion.Book.read.enu»,
   «wholeVersion.Book.read.eql»,
   «wholeVersion.Book.read.go»,
   «wholeVersion.Book.read.lab»,
   «wholeVersion.Book.read.lam»,
   «wholeVersion.Book.read.let»,
   «wholeVersion.Book.read.mat»,
   «wholeVersion.Book.read.min»,
   «wholeVersion.Book.read.names»,
   «wholeVersion.Book.read.prj»,
   «wholeVersion.Book.read.ref»,
   «wholeVersion.Book.read.rwt»,
   «wholeVersion.Book.read.sig»,
   «wholeVersion.Book.read.step»,
   «wholeVersion.Book.read.succ»,
   «wholeVersion.Book.read.token»,
   «wholeVersion.Book.read.token16»,
   «wholeVersion.Book.read.token24»,
   «wholeVersion.Book.read.token32»,
   «wholeVersion.Book.read.token8»,
   «wholeVersion.Book.read.tup»,
   «wholeVersion.Book.read.typ»,
   «wholeVersion.Book.read.var»,
   «wholeVersion.Def»,
   «wholeVersion.Def.arms»,
   «wholeVersion.Item»,
   «wholeVersion.Item.arms»,
   «wholeVersion.Quan»,
   «wholeVersion.Quan.arms»,
   «wholeVersion.Term»,
   «wholeVersion.Term.arms»,
   «wholeVersion.Arg»,
   «wholeVersion.Arg.arms»,
   «wholeVersion.Book.get»,
   «wholeVersion.Book.get.if»,
   «wholeVersion.Env.sub»,
   «wholeVersion.Quan.fld»,
   «wholeVersion.Quan.live»,
   «wholeVersion.Quan.lives__as»,
   «wholeVersion.Quan.name»,
   «wholeVersion.Term.args»,
   «wholeVersion.Term.head»,
   «wholeVersion.Term.inst»,
   «wholeVersion.Term.lift»,
   «wholeVersion.Term.lift.at»,
   «wholeVersion.Term.shift»,
   «wholeVersion.Term.shift.at»,
   «wholeVersion.Term.subst»,
   «wholeVersion.Term.takes»,
   «wholeVersion.Byte.from__u32»,
   «wholeVersion.Byte.is__eq»,
   «wholeVersion.Byte.to__u32»,
   «wholeVersion.Name.is__eq»,
   «wholeVersion.Word.low»,
   «wholeVersion.Word.pad»,
   «wholeVersion.Conv»,
   «wholeVersion.Conv.arms»,
   «wholeVersion.Ctx.get»,
   «wholeVersion.Def.Typed»,
   «wholeVersion.Def.Typed.arms»,
   «wholeVersion.Fits»,
   «wholeVersion.Fits.arms»,
   «wholeVersion.Names.erase»,
   «wholeVersion.Names.erase.if»,
   «wholeVersion.Names.has»,
   «wholeVersion.Names.quans»,
   «wholeVersion.Names.within»,
   «wholeVersion.Par»,
   «wholeVersion.Par.arms»,
   «wholeVersion.Pars»,
   «wholeVersion.Pars.arms»,
   «wholeVersion.Quan.is__eq»,
   «wholeVersion.Quan.lams__as»,
   «wholeVersion.Quan.lin»,
   «wholeVersion.Term.T1»,
   «wholeVersion.Term.T2»,
   «wholeVersion.Term.at__pair»,
   «wholeVersion.Term.is__closed»,
   «wholeVersion.Term.is__quan»,
   «wholeVersion.Term.kindof»,
   «wholeVersion.Term.qmin»,
   «wholeVersion.Term.qmin.pick»,
   «wholeVersion.Term.quan»,
   «wholeVersion.Term.up»,
   «wholeVersion.Typed»,
   «wholeVersion.Typed.arms»,
   «wholeVersion.Typed.data»,
   «wholeVersion.Arg.cmp»,
   «wholeVersion.Arg.cmp.of»,
   «wholeVersion.Arg.descend»,
   «wholeVersion.Arg.descend.pick»,
   «wholeVersion.Book.index»,
   «wholeVersion.Book.index.if»,
   «wholeVersion.Bool.or__else»,
   «wholeVersion.Cmp.then»,
   «wholeVersion.Cols.add»,
   «wholeVersion.Cols.at»,
   «wholeVersion.Def.is__live»,
   «wholeVersion.Guard»,
   «wholeVersion.Guard.arms»,
   «wholeVersion.Guard.at»,
   «wholeVersion.Guard.bind»,
   «wholeVersion.Guard.hit»,
   «wholeVersion.Guard.next»,
   «wholeVersion.Guard.pat»,
   «wholeVersion.Guard.tags»,
   «wholeVersion.Hit»,
   «wholeVersion.Hit.arms»,
   «wholeVersion.Hits.has»,
   «wholeVersion.Nat.when»,
   «wholeVersion.Next»,
   «wholeVersion.Next.arms»,
   «wholeVersion.Next.guard»,
   «wholeVersion.Next.rest»,
   «wholeVersion.Next.tag»,
   «wholeVersion.Pat»,
   «wholeVersion.Pat.arms»,
   «wholeVersion.Pat.cmp»,
   «wholeVersion.Pat.ins»,
   «wholeVersion.Pat.ins.if»,
   «wholeVersion.Pat.left»,
   «wholeVersion.Pat.of__hits»,
   «wholeVersion.Pat.of__tags»,
   «wholeVersion.Pat.right»,
   «wholeVersion.Pat.walk»,
   «wholeVersion.Pat.walk.cmp»,
   «wholeVersion.Pat.walk.fields»,
   «wholeVersion.Pat.walk.first»,
   «wholeVersion.Pat.walk.found»,
   «wholeVersion.Pat.walk.pair»,
   «wholeVersion.Pat.walk.then»,
   «wholeVersion.Pat.walk.visit»,
   «wholeVersion.Pat.walk.visited»,
   «wholeVersion.Path.is__eq»,
   «wholeVersion.Path.is__eq.if»,
   «wholeVersion.Path.reverse»,
   «wholeVersion.Piece»,
   «wholeVersion.Piece.arms»,
   «wholeVersion.Piece.field»,
   «wholeVersion.Piece.is»,
   «wholeVersion.Quan.allows»,
   «wholeVersion.Tags.at»,
   «wholeVersion.Term.called»,
   «wholeVersion.Term.called.at»,
   «wholeVersion.Term.called.head»,
   «wholeVersion.Term.called.own»,
   «wholeVersion.Term.live»,
   «wholeVersion.Term.node»,
   «wholeVersion.Term.tree»,
   «wholeVersion.Term.tree.app»,
   «wholeVersion.Term.uses»,
   «wholeVersion.Term.uses.var»,
   «wholeVersion.Walk»,
   «wholeVersion.Walk.arms»,
   «wholeVersion.Walked»,
   «wholeVersion.Walked.arms»,
   «wholeVersion.Walked.cmp»,
   «wholeVersion.ImpliedVerdict»,
   «wholeVersion.ImpliedVerdict.arms»,
   «wholeVersion.Limits»,
   «wholeVersion.Limits.arms»,
   «wholeVersion.Tag»,
   «wholeVersion.Tag.arms»,
   «wholeVersion.Verdict»,
   «wholeVersion.Verdict.arms»,
   «wholeVersion.Num»,
   «wholeVersion.Num.arms»,
   «wholeVersion.Num.next»,
   «wholeVersion.Def.name»,
   «wholeVersion.Defs.Distinct»,
   «wholeVersion.Change»,
   «wholeVersion.Change.arms»,
   «wholeVersion.Choice»,
   «wholeVersion.Choice.arms»,
   «wholeVersion.name»,
   «wholeVersion.Defs.add»,
   «wholeVersion.Defs.before»,
   «wholeVersion.Defs.before.if»,
   «wholeVersion.Defs.count»,
   «wholeVersion.Defs.count.if»,
   «wholeVersion.Defs.drop»,
   «wholeVersion.Defs.drop.if»,
   «wholeVersion.Defs.insert»,
   «wholeVersion.Defs.names»,
   «wholeVersion.Defs.put»,
   «wholeVersion.Defs.put.at»,
   «wholeVersion.Defs.put.if»,
   «wholeVersion.Defs.swap»,
   «wholeVersion.Hint»,
   «wholeVersion.Hint.arms»,
   «wholeVersion.Instance.change»,
   «wholeVersion.Lists»,
   «wholeVersion.Names.drop»,
   «wholeVersion.Names.drop.if»,
   «wholeVersion.Names.put»,
   «wholeVersion.Row»,
   «wholeVersion.Row.arms»,
   «wholeVersion.Row.gives»,
   «wholeVersion.Row.world»,
   «wholeVersion.Rows.Say»,
   «wholeVersion.Asked»,
   «wholeVersion.Asked.arms»,
   «wholeVersion.Asked.tag»,
   «wholeVersion.Asked.tag.if»,
   «wholeVersion.Claim»,
   «wholeVersion.Claim.arms»,
   «wholeVersion.Claim.is__eq»,
   «wholeVersion.Def.Good»,
   «wholeVersion.Defs.Good»,
   «wholeVersion.Defs.fill»,
   «wholeVersion.Defs.keep»,
   «wholeVersion.Defs.keep.if»,
   «wholeVersion.Instance»,
   «wholeVersion.Instance.arms»,
   «wholeVersion.Instance.fill»,
   «wholeVersion.Position»,
   «wholeVersion.Position.arms»,
   «wholeVersion.Position.is__eq»,
   «wholeVersion.Proven»,
   «wholeVersion.Proven.arms»,
   «wholeVersion.Question»,
   «wholeVersion.Question.arms»,
   «wholeVersion.World.body»,
   «wholeVersion.World.body.if»,
   «wholeVersion.question__at»,
   «wholeVersion.tag»,
   «wholeVersion.compact_3a_Bytes»,
   «wholeVersion.compact_3a_Mode»,
   «wholeVersion.compact_3a_Mode.arms»,
   «wholeVersion.compact_3a_Run»,
   «wholeVersion.compact_3a_Run.arms»,
   «wholeVersion.compact_3a_Unpack»,
   «wholeVersion.compact_3a_Unpack.ROOM»,
   «wholeVersion.compact_3a_Unpack.add»,
   «wholeVersion.compact_3a_Unpack.arms»,
   «wholeVersion.compact_3a_Unpack.at»,
   «wholeVersion.compact_3a_Unpack.book»,
   «wholeVersion.compact_3a_Unpack.copy»,
   «wholeVersion.compact_3a_Unpack.empty»,
   «wholeVersion.compact_3a_Unpack.end»,
   «wholeVersion.compact_3a_Unpack.ended»,
   «wholeVersion.compact_3a_Unpack.go»,
   «wholeVersion.compact_3a_Unpack.idle»,
   «wholeVersion.compact_3a_Unpack.index»,
   «wholeVersion.compact_3a_Unpack.next»,
   «wholeVersion.compact_3a_Unpack.of»,
   «wholeVersion.compact_3a_Unpack.one»,
   «wholeVersion.compact_3a_Unpack.part»,
   «wholeVersion.compact_3a_Unpack.read»,
   «wholeVersion.compact_3a_Unpack.run»,
   «wholeVersion.compact_3a_Unpack.start»,
   «wholeVersion.compact_3a_Unpack.text»,
   «wholeVersion.Ask.read»,
   «wholeVersion.Batch»,
   «wholeVersion.Batch.arms»,
   «wholeVersion.Batch.ask»,
   «wholeVersion.Batch.close»,
   «wholeVersion.Batch.cmd»,
   «wholeVersion.Batch.read»,
   «wholeVersion.Byte.num»,
   «wholeVersion.Bytes»,
   «wholeVersion.Claim.read»,
   «wholeVersion.Cmd»,
   «wholeVersion.Cmd.arms»,
   «wholeVersion.Cmd.of»,
   «wholeVersion.Cmd.read»,
   «wholeVersion.Cmds.read»,
   «wholeVersion.Edit.read»,
   «wholeVersion.Implied.cmd»,
   «wholeVersion.Implied.read»,
   «wholeVersion.Letter»,
   «wholeVersion.Letter.arms»,
   «wholeVersion.Letter.of»,
   «wholeVersion.Name.byte»,
   «wholeVersion.Names»,
   «wholeVersion.Open.num»,
   «wholeVersion.Open.read»,
   «wholeVersion.Page.four»,
   «wholeVersion.Page.num»,
   «wholeVersion.Page.one»,
   «wholeVersion.Page.three»,
   «wholeVersion.Page.two»,
   «wholeVersion.Reply»,
   «wholeVersion.Reply.arms»,
   «wholeVersion.Sent»,
   «wholeVersion.Sent.after»,
   «wholeVersion.Sent.arms»,
   «wholeVersion.Sent.next»,
   «wholeVersion.Sent.read»,
   «wholeVersion.Tag.read»,
   «wholeVersion.reply_3a_By.read»,
   «wholeVersion.reply_3a_Changes.read»,
   «wholeVersion.reply_3a_Choice.read»,
   «wholeVersion.reply_3a_Choices.read»,
   «wholeVersion.reply_3a_Def.read»,
   «wholeVersion.reply_3a_Defs.skip»,
   «wholeVersion.reply_3a_Defs.tail»,
   «wholeVersion.reply_3a_Edit.of»,
   «wholeVersion.reply_3a_Edit.read»,
   «wholeVersion.reply_3a_Edits.read»,
   «wholeVersion.reply_3a_Flag.read»,
   «wholeVersion.reply_3a_Head»,
   «wholeVersion.reply_3a_Head.arms»,
   «wholeVersion.reply_3a_Head.take»,
   «wholeVersion.reply_3a_Hint.fuel»,
   «wholeVersion.reply_3a_Hint.guess»,
   «wholeVersion.reply_3a_Hint.made»,
   «wholeVersion.reply_3a_Hint.open»,
   «wholeVersion.reply_3a_Hint.read»,
   «wholeVersion.reply_3a_Hints.go»,
   «wholeVersion.reply_3a_Hints.read»,
   «wholeVersion.reply_3a_Instance.of»,
   «wholeVersion.reply_3a_Instance.read»,
   «wholeVersion.reply_3a_Items.put»,
   «wholeVersion.reply_3a_Items.read.qvv_1»,
   «wholeVersion.reply_3a_Items.read.qvv_2»,
   «wholeVersion.reply_3a_Items.read.qvv_3»,
   «wholeVersion.reply_3a_Items.read.qvv_4»,
   «wholeVersion.reply_3a_Items.read.qvv_5»,
   «wholeVersion.reply_3a_Mark»,
   «wholeVersion.reply_3a_Mark.arms»,
   «wholeVersion.reply_3a_Mark.of»,
   «wholeVersion.reply_3a_Name»,
   «wholeVersion.reply_3a_Num.x»,
   «wholeVersion.reply_3a_Opens.names»,
   «wholeVersion.reply_3a_Opens.of»,
   «wholeVersion.reply_3a_Piece»,
   «wholeVersion.reply_3a_Piece.arms»,
   «wholeVersion.reply_3a_Piece.of»,
   «wholeVersion.reply_3a_Piece.read»,
   «wholeVersion.reply_3a_Pieces.fill»,
   «wholeVersion.reply_3a_Reply.book»,
   «wholeVersion.reply_3a_Reply.left»,
   «wholeVersion.reply_3a_Reply.of»,
   «wholeVersion.reply_3a_Reply.read»,
   «wholeVersion.reply_3a_Reply.table»,
   «wholeVersion.reply_3a_Rows.read»,
   «wholeVersion.reply_3a_Table»,
   «wholeVersion.reply_3a_Table.arms»,
   «wholeVersion.reply_3a_Table.next»,
   «wholeVersion.reply_3a_Table.read»,
   «wholeVersion.reply_3a_Taken»,
   «wholeVersion.reply_3a_Taken.arms»,
   «wholeVersion.reply_3a_Taken.of»,
   «wholeVersion.reply_3a_Taken.then»,
   «wholeVersion.reply_3a_Verdict.of»,
   «wholeVersion.reply_3a_Verdict.read»,
   «wholeVersion.reply_3a_Was»,
   «wholeVersion.reply_3a_Was.arms»,
   «wholeVersion.reply_3a_Was.of»,
   «wholeVersion.reply_3a_World.read»,
   «wholeVersion.reply_3a_Worlds.read»]
