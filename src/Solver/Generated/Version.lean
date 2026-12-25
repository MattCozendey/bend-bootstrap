import Shared.DataForm

-- Made by src/Shared/scripts/Defs.lean from the `bend -o` output of src/Solver/Core/run_law.bend (src/Solver/generate.ts).
-- Do not edit it.

open Quan Term

set_option maxRecDepth 100000

def «theoryVersion.Answer.Claim» : Def :=
  ⟨"Answer.Claim",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Term.Enu" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Term.Enu" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Found.Claim") (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.fill") (Term.Var 0)) (Term.Var 3)) (Term.App Quan.Q1 (Term.Ref "Defs.bodies") (Term.Var 5)))) (Term.Var 2)) Term.Efq) Term.Efq))) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Ref "Unit") Term.Efq) Term.Efq))) Term.Efq)))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Ref "Unit") Term.Efq) Term.Efq))) Term.Efq)))))))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Ref "Unit") Term.Efq)))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Ref "Unit"))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Ref "Unit")))))),
    false⟩

def «theoryVersion.Bool» : Def :=
  ⟨"Bool",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["False", "True"]) (Term.App Quan.Q1 (Term.Ref "Bool.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.Bool.and» : Def :=
  ⟨"Bool.and",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Bool.arms» : Def :=
  ⟨"Bool.arms",
    (Term.All Quan.Q1 (Term.Enu ["False", "True"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "False" (Term.Enu ["()"]) (Term.Mat "True" (Term.Enu ["()"]) Term.Efq)),
    false⟩

def «theoryVersion.Bool.cmp» : Def :=
  ⟨"Bool.cmp",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Cmp"))),
    (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()")) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "LT") (Term.Lab "()")) Term.Efq) Term.Efq))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()")) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Bool.full__add» : Def :=
  ⟨"Bool.full__add",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q2 (Term.Ref "Bool") (Term.All Quan.Q2 (Term.Ref "Bool") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.Ref "Bool")) (Term.Ref "Bool"))))),
    (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Tuple") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.xor") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Tuple") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.xor") (Term.Var 1)) (Term.Var 0))) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Bool.not» : Def :=
  ⟨"Bool.not",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Bool.or» : Def :=
  ⟨"Bool.or",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Bool.xor» : Def :=
  ⟨"Bool.xor",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.Var 0))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Cmp» : Def :=
  ⟨"Cmp",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["LT", "EQ", "GT"]) (Term.App Quan.Q1 (Term.Ref "Cmp.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.Cmp.arms» : Def :=
  ⟨"Cmp.arms",
    (Term.All Quan.Q1 (Term.Enu ["LT", "EQ", "GT"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "LT" (Term.Enu ["()"]) (Term.Mat "EQ" (Term.Enu ["()"]) (Term.Mat "GT" (Term.Enu ["()"]) Term.Efq))),
    false⟩

def «theoryVersion.Cmp.is__eq» : Def :=
  ⟨"Cmp.is__eq",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "EQ" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))),
    false⟩

def «theoryVersion.Cmp.is__le» : Def :=
  ⟨"Cmp.is__le",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "GT" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))),
    false⟩

def «theoryVersion.Cmp.is__lt» : Def :=
  ⟨"Cmp.is__lt",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "LT" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))),
    false⟩

def «theoryVersion.Defs.bodies» : Def :=
  ⟨"Defs.bodies",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.bodies") (Term.Var 0)) (Term.Lab "()")))) Term.Efq))) Term.Efq))))))))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Found.Claim» : Def :=
  ⟨"Found.Claim",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.Good") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Var 0))) (Term.Lam Quan.Q0 (Term.App Quan.Q1 (Term.Ref "Defs.Distinct") (Term.Var 1)))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Goals.Proven") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) Term.Efq))))) Term.Efq)))),
    false⟩

def «theoryVersion.Goals.Proven» : Def :=
  ⟨"Goals.Proven",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Ref "Unit") Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Proven") (Term.Var 2)) (Term.Var 1))) (Term.Lam Quan.Q0 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Goals.Proven") (Term.Var 3)) (Term.Var 1)))) Term.Efq))))) Term.Efq)))),
    false⟩

def «theoryVersion.Law.Run» : Def :=
  ⟨"Law.Run",
    (Term.All Quan.Q1 (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Typ (Term.Lab "Q1"))),
    (Term.Lam Quan.Q1 (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Answer.Claim") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Tagged.book") (Term.App Quan.Q2 (Term.Var 1) (Term.Var 0))) (Term.Ref "U32.lit49"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Tagged.book") (Term.Var 0)) (Term.Ref "U32.lit81"))))),
    false⟩

def «theoryVersion.Law.Session» : Def :=
  ⟨"Law.Session",
    (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Live"))) (Term.Typ (Term.Lab "Q1"))),
    (Term.Lam Quan.Q1 (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q2 (Term.Ref "U32") (Term.All Quan.Q2 (Term.Ref "U32") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Book.read") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Commands.book") (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")))) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bytes.at") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session.reply") (Term.Var 4)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Command.ask") (Term.Var 3)) (Term.Var 2))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Var 8) (Term.Var 7)) (Term.Var 0))))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Form.nat 12)) (Term.Var 1))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit49")) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Good") (Term.Var 6)) (Term.App Quan.Q1 (Term.Ref "U32.to__nat") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.add") (Term.Var 4)) (Term.App Quan.Q1 (Term.Ref "U32.from__nat") (Term.Var 2)))))))))))))),
    false⟩

def «theoryVersion.List» : Def :=
  ⟨"List",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.Typ (Term.Var 1)))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Nil", "Con"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.arms") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «theoryVersion.List.append» : Def :=
  ⟨"List.append",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 1)) (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 2)) (Term.Var 1)) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 3)) (Term.Var 2)))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Var 4)) (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))))) Term.Efq))))),
    false⟩

def «theoryVersion.List.arms» : Def :=
  ⟨"List.arms",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.Enu ["Nil", "Con"]) (Term.Typ (Term.Var 2))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Nil" (Term.Enu ["()"]) (Term.Mat "Con" (Term.Sig Quan.Q1 (Term.Var 0) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 2)) (Term.Var 1)) (Term.Enu ["()"]))) Term.Efq)))),
    false⟩

def «theoryVersion.List.get» : Def :=
  ⟨"List.get",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 1)) (Term.Var 0)) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Var 3)) (Term.Var 2)))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.get") (Term.Var 4)) (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))))) Term.Efq))))),
    false⟩

def «theoryVersion.List.length» : Def :=
  ⟨"List.length",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 1)) (Term.Var 0)) (Term.Ref "Nat")))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.length") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))))) Term.Efq))))),
    false⟩

def «theoryVersion.Live.reply» : Def :=
  ⟨"Live.reply",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.Ref "Live") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Prj (Term.Mat "End" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Do" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Live.said") (Term.App Quan.Q1 (Term.Var 1) (Term.Var 0)))) Term.Efq))))) Term.Efq))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "End" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Do" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Live.reply") (Term.Var 3)) (Term.App Quan.Q1 (Term.Var 1) (Term.Var 4))) (Term.Var 0))) Term.Efq))))) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Live.said» : Def :=
  ⟨"Live.said",
    (Term.All Quan.Q1 (Term.Ref "Live") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Prj (Term.Mat "Do" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 1) Term.Efq))))) (Term.Mat "End" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Maybe» : Def :=
  ⟨"Maybe",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.Typ (Term.Var 1)))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["None", "Some"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.arms") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «theoryVersion.Maybe.arms» : Def :=
  ⟨"Maybe.arms",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.Enu ["None", "Some"]) (Term.Typ (Term.Var 2))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "None" (Term.Enu ["()"]) (Term.Mat "Some" (Term.Sig Quan.Q1 (Term.Var 0) (Term.Enu ["()"])) Term.Efq)))),
    false⟩

def «theoryVersion.Nat» : Def :=
  ⟨"Nat",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Zero", "Succ"]) (Term.App Quan.Q1 (Term.Ref "Nat.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.Nat.add» : Def :=
  ⟨"Nat.add",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Nat.arms» : Def :=
  ⟨"Nat.arms",
    (Term.All Quan.Q1 (Term.Enu ["Zero", "Succ"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Zero" (Term.Enu ["()"]) (Term.Mat "Succ" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Enu ["()"])) Term.Efq)),
    false⟩

def «theoryVersion.Nat.cmp» : Def :=
  ⟨"Nat.cmp",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Cmp"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()")) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "LT") (Term.Lab "()")) Term.Efq))) Term.Efq))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.cmp") (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Nat.double» : Def :=
  ⟨"Nat.double",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Nat")),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.double") (Term.Var 0)) (Term.Lab "()"))) (Term.Lab "()"))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Nat.is__eq» : Def :=
  ⟨"Nat.is__eq",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__eq") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «theoryVersion.Nat.is__le» : Def :=
  ⟨"Nat.is__le",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__le") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «theoryVersion.Nat.is__lt» : Def :=
  ⟨"Nat.is__lt",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__lt") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «theoryVersion.Nat.sub» : Def :=
  ⟨"Nat.sub",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.sub") (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Pair» : Def :=
  ⟨"Pair",
    (Term.All Quan.Q0 (Term.Typ (Term.Lab "Q1")) (Term.All Quan.Q0 (Term.Typ (Term.Lab "Q1")) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Var 1)) (Term.Lam Quan.Q0 (Term.Var 1))))),
    false⟩

def «theoryVersion.Session.reply» : Def :=
  ⟨"Session.reply",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Live")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Live.said") (Term.App Quan.Q1 (Term.Var 0) (Term.Var 1))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Live.reply") (Term.Var 2)) (Term.App Quan.Q1 (Term.Var 0) (Term.Var 3))) (Term.Var 1)))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Sigma» : Def :=
  ⟨"Sigma",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q0 (Term.All Quan.Q0 (Term.Var 0) (Term.Typ (Term.Var 2))) (Term.Typ (Term.Min (Term.Var 3) (Term.Var 2))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Tuple"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma.arms") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))))),
    false⟩

def «theoryVersion.Sigma.arms» : Def :=
  ⟨"Sigma.arms",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q0 (Term.All Quan.Q0 (Term.Var 0) (Term.Typ (Term.Var 2))) (Term.All Quan.Q1 (Term.Enu ["Tuple"]) (Term.Typ (Term.Min (Term.Var 4) (Term.Var 3)))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Tuple" (Term.Sig Quan.Q1 (Term.Var 1) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.Var 1) (Term.Var 0)) (Term.Enu ["()"]))) Term.Efq))))),
    false⟩

def «theoryVersion.Tagged.book» : Def :=
  ⟨"Tagged.book",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Ref "U32") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Tagged.book.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.is__eq") (Term.Var 2)) (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Var 0)))) (Term.Var 1))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Tagged.book.if» : Def :=
  ⟨"Tagged.book.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.read") (Term.Var 0))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.U32» : Def :=
  ⟨"U32",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["U32"]) (Term.App Quan.Q1 (Term.Ref "U32.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.U32.add» : Def :=
  ⟨"U32.add",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "U32"))),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.add") (Form.nat 32)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) Term.Efq)) Term.Efq))) Term.Efq)),
    false⟩

def «theoryVersion.U32.arms» : Def :=
  ⟨"U32.arms",
    (Term.All Quan.Q1 (Term.Enu ["U32"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "U32" (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 32)) (Term.Enu ["()"])) Term.Efq),
    false⟩

def «theoryVersion.U32.cmp» : Def :=
  ⟨"U32.cmp",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Cmp"))),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.cmp") (Form.nat 32)) (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq)) Term.Efq))) Term.Efq)),
    false⟩

def «theoryVersion.U32.from__nat» : Def :=
  ⟨"U32.from__nat",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "U32")),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Ref "U32.lit0") Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "U32.inc") (Term.App Quan.Q1 (Term.Ref "U32.from__nat") (Term.Var 0))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.U32.inc» : Def :=
  ⟨"U32.inc",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "U32")),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.inc") (Form.nat 32)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) Term.Efq)),
    false⟩

def «theoryVersion.U32.is__eq» : Def :=
  ⟨"U32.is__eq",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__eq") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «theoryVersion.U32.lit0» : Def :=
  ⟨"U32.lit0",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 0) (Term.Lab "()"))),
    false⟩

def «theoryVersion.U32.lit48» : Def :=
  ⟨"U32.lit48",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 48) (Term.Lab "()"))),
    false⟩

def «theoryVersion.U32.lit49» : Def :=
  ⟨"U32.lit49",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 49) (Term.Lab "()"))),
    false⟩

def «theoryVersion.U32.lit50» : Def :=
  ⟨"U32.lit50",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 50) (Term.Lab "()"))),
    false⟩

def «theoryVersion.U32.lit66» : Def :=
  ⟨"U32.lit66",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 66) (Term.Lab "()"))),
    false⟩

def «theoryVersion.U32.lit67» : Def :=
  ⟨"U32.lit67",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 67) (Term.Lab "()"))),
    false⟩

def «theoryVersion.U32.lit73» : Def :=
  ⟨"U32.lit73",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 73) (Term.Lab "()"))),
    false⟩

def «theoryVersion.U32.lit81» : Def :=
  ⟨"U32.lit81",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 81) (Term.Lab "()"))),
    false⟩

def «theoryVersion.U32.shr» : Def :=
  ⟨"U32.shr",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "U32")),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.shr") (Form.nat 32)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) Term.Efq)),
    false⟩

def «theoryVersion.U32.shrn» : Def :=
  ⟨"U32.shrn",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "U32"))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Var 0) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "U32.shr") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.shrn") (Term.Var 1)) (Term.Var 0))) Term.Efq))) Term.Efq)))),
    false⟩

def «theoryVersion.U32.to__nat» : Def :=
  ⟨"U32.to__nat",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Nat")),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.to__nat") (Form.nat 32)) (Term.Var 0)) Term.Efq))) Term.Efq)),
    false⟩

def «theoryVersion.Unit» : Def :=
  ⟨"Unit",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Unit"]) (Term.App Quan.Q1 (Term.Ref "Unit.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.Unit.arms» : Def :=
  ⟨"Unit.arms",
    (Term.All Quan.Q1 (Term.Enu ["Unit"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Unit" (Term.Enu ["()"]) Term.Efq),
    false⟩

def «theoryVersion.Word» : Def :=
  ⟨"Word",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Typ (Term.Lab "Q2"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Ref "Word.Nil") Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q0 (Term.Ref "Word.Con") (Term.Var 0)) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Word.Con» : Def :=
  ⟨"Word.Con",
    (Term.All Quan.Q0 (Term.Ref "Nat") (Term.Typ (Term.Lab "Q2"))),
    (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["WCon"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Word.Con.arms") (Term.Var 1)) (Term.Var 0)))),
    false⟩

def «theoryVersion.Word.Con.arms» : Def :=
  ⟨"Word.Con.arms",
    (Term.All Quan.Q0 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Enu ["WCon"]) (Term.Typ (Term.Lab "Q2")))),
    (Term.Lam Quan.Q0 (Term.Mat "WCon" (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.Enu ["()"]))) Term.Efq)),
    false⟩

def «theoryVersion.Word.Nil» : Def :=
  ⟨"Word.Nil",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["WNil"]) (Term.App Quan.Q1 (Term.Ref "Word.Nil.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.Word.Nil.arms» : Def :=
  ⟨"Word.Nil.arms",
    (Term.All Quan.Q1 (Term.Enu ["WNil"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "WNil" (Term.Enu ["()"]) Term.Efq),
    false⟩

def «theoryVersion.Word.adc.group» : Def :=
  ⟨"Word.adc.group",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Sig Quan.Q1 (Term.Enu ["Word.adc", "Word.adc.con"]) (Term.App Quan.Q1 (Term.Mat "Word.adc" (Term.Enu ["()"]) (Term.Mat "Word.adc.con" (Term.Sig Quan.Q1 (Term.Sig Quan.Q1 (Term.Enu ["Word.adc"]) (Term.Enu ["()"])) (Term.Enu ["()"])) Term.Efq)) (Term.Var 0))) (Term.App Quan.Q1 (Term.Prj (Term.Mat "Word.adc" (Term.Mat "()" (Term.All Quan.Q1 (Term.Ref "Bool") (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 5))) Term.Efq) (Term.Mat "Word.adc.con" (Term.Prj (Term.Prj (Term.Mat "Word.adc" (Term.Mat "()" (Term.Mat "()" (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.Ref "Bool")) (Term.Ref "Bool")) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) Term.Efq) Term.Efq) Term.Efq))) Term.Efq))) (Term.Var 0))))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Prj (Term.Mat "Word.adc" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()")))))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Ann (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.adc.group") (Term.Var 5)) (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Word.adc.con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Word.adc") (Term.Lab "()")) (Term.Lab "()")))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Bool.full__add") (Term.Var 4)) (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()")))))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Ann (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.adc.group") (Term.Var 5)) (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Word.adc.con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Word.adc") (Term.Lab "()")) (Term.Lab "()")))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Bool.full__add") (Term.Var 4)) (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.Var 2))) (Term.Var 0))) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()")))))) Term.Efq) Term.Efq))) Term.Efq))))) Term.Efq)) Term.Efq))))) Term.Efq)) Term.Efq))) Term.Efq))) (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))))) Term.Efq) (Term.Mat "Word.adc.con" (Term.Prj (Term.Prj (Term.Mat "Word.adc" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Prj (Term.Mat "Tuple" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Ann (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.adc.group") (Term.Var 6)) (Term.Var 5)) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Word.adc") (Term.Lab "()"))) (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 6))) (Term.Lab "()")))) Term.Efq))))) Term.Efq)) (Term.Var 0))))))) Term.Efq) Term.Efq) Term.Efq))) Term.Efq))) (Term.Var 0)) (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1))))))),
    false⟩

def «theoryVersion.Word.add» : Def :=
  ⟨"Word.add",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 2))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Ann (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.adc.group") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Word.adc") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 2)))))),
    false⟩

def «theoryVersion.Word.cmp» : Def :=
  ⟨"Word.cmp",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.Ref "Cmp")))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()")))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.cmp.fin") (Term.Var 3)) (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.cmp") (Term.Var 4)) (Term.Var 2)) (Term.Var 0))) Term.Efq))))) Term.Efq)) Term.Efq))))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Word.cmp.fin» : Def :=
  ⟨"Word.cmp.fin",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Cmp")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "LT" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "LT") (Term.Lab "()")) Term.Efq) (Term.Mat "EQ" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.cmp") (Term.Var 1)) (Term.Var 0)) Term.Efq) (Term.Mat "GT" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) Term.Efq) Term.Efq)))))),
    false⟩

def «theoryVersion.Word.inc» : Def :=
  ⟨"Word.inc",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) Term.Efq))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.inc") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))) Term.Efq) Term.Efq)))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Word.shr» : Def :=
  ⟨"Word.shr",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.shr.pad") (Term.Var 2)) (Term.Var 0)) Term.Efq))))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Word.shr.pad» : Def :=
  ⟨"Word.shr.pad",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.shr.pad") (Term.Var 2)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Word.to__nat» : Def :=
  ⟨"Word.to__nat",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Nat.double") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.to__nat") (Term.Var 1)) (Term.Var 0))) Term.Efq))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.double") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.to__nat") (Term.Var 1)) (Term.Var 0))) (Term.Lab "()"))) Term.Efq))) Term.Efq) Term.Efq)))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Word.zero» : Def :=
  ⟨"Word.zero",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()")) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.zero") (Term.Var 0)) (Term.Lab "()")))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Def» : Def :=
  ⟨"Def",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Def"]) (Term.App Quan.Q1 (Term.Ref "Def.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.Def.arms» : Def :=
  ⟨"Def.arms",
    (Term.All Quan.Q1 (Term.Enu ["Def"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Def" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Enu ["()"]))))) Term.Efq),
    false⟩

def «theoryVersion.Quan» : Def :=
  ⟨"Quan",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Quan.Q0", "Quan.Q1", "Quan.Q2"]) (Term.App Quan.Q1 (Term.Ref "Quan.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.Quan.arms» : Def :=
  ⟨"Quan.arms",
    (Term.All Quan.Q1 (Term.Enu ["Quan.Q0", "Quan.Q1", "Quan.Q2"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Quan.Q0" (Term.Enu ["()"]) (Term.Mat "Quan.Q1" (Term.Enu ["()"]) (Term.Mat "Quan.Q2" (Term.Enu ["()"]) Term.Efq))),
    false⟩

def «theoryVersion.Term» : Def :=
  ⟨"Term",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Term.Var", "Term.Ref", "Term.Ann", "Term.Let", "Term.Typ", "Term.Min", "Term.All", "Term.Lam", "Term.App", "Term.Sig",
 "Term.Tup", "Term.Prj", "Term.Enu", "Term.Lab", "Term.Mat", "Term.Efq", "Term.Eql", "Term.Rfl", "Term.Rwt"]) (Term.App Quan.Q1 (Term.Ref "Term.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.Term.arms» : Def :=
  ⟨"Term.arms",
    (Term.All Quan.Q1 (Term.Enu ["Term.Var", "Term.Ref", "Term.Ann", "Term.Let", "Term.Typ", "Term.Min", "Term.All", "Term.Lam", "Term.App", "Term.Sig",
 "Term.Tup", "Term.Prj", "Term.Enu", "Term.Lab", "Term.Mat", "Term.Efq", "Term.Eql", "Term.Rfl", "Term.Rwt"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Term.Var" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Enu ["()"])) (Term.Mat "Term.Ref" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])) (Term.Mat "Term.Ann" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"]))) (Term.Mat "Term.Let" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])))) (Term.Mat "Term.Typ" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])) (Term.Mat "Term.Min" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"]))) (Term.Mat "Term.All" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])))) (Term.Mat "Term.Lam" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"]))) (Term.Mat "Term.App" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])))) (Term.Mat "Term.Sig" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])))) (Term.Mat "Term.Tup" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])))) (Term.Mat "Term.Prj" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])) (Term.Mat "Term.Enu" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Enu ["()"])) (Term.Mat "Term.Lab" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])) (Term.Mat "Term.Mat" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])))) (Term.Mat "Term.Efq" (Term.Enu ["()"]) (Term.Mat "Term.Eql" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])))) (Term.Mat "Term.Rfl" (Term.Enu ["()"]) (Term.Mat "Term.Rwt" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"])))) Term.Efq))))))))))))))))))),
    false⟩

def «theoryVersion.Arg» : Def :=
  ⟨"Arg",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Arg"]) (Term.App Quan.Q1 (Term.Ref "Arg.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.Arg.arms» : Def :=
  ⟨"Arg.arms",
    (Term.All Quan.Q1 (Term.Enu ["Arg"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Arg" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «theoryVersion.Book.get» : Def :=
  ⟨"Book.get",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Def")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.get.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 5)) (Term.Var 0))) (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Book.get") (Term.Var 1)) (Term.Var 0)))) Term.Efq))) Term.Efq))))))))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Book.get.if» : Def :=
  ⟨"Book.get.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Def") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Def"))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Env.sub» : Def :=
  ⟨"Env.sub",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Term"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Var 1) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Env.sub") (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Quan.fld» : Def :=
  ⟨"Quan.fld",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.All Quan.Q1 (Term.Ref "Quan") (Term.Ref "Quan"))),
    (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Quan.Q0") (Term.Lab "()"))) Term.Efq) (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Quan.Q2") (Term.Lab "()"))) Term.Efq) Term.Efq)))),
    false⟩

def «theoryVersion.Quan.live» : Def :=
  ⟨"Quan.live",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) Term.Efq)))),
    false⟩

def «theoryVersion.Quan.lives__as» : Def :=
  ⟨"Quan.lives__as",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.All Quan.Q1 (Term.Ref "Quan") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))))))),
    false⟩

def «theoryVersion.Quan.name» : Def :=
  ⟨"Quan.name",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit81")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit48")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq) (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit81")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit49")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq) (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit81")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit50")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq) Term.Efq)))),
    false⟩

def «theoryVersion.Term.args» : Def :=
  ⟨"Term.args",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Arg")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Arg")))),
    (Term.Prj (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.args") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Arg") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0)))))),
    false⟩

def «theoryVersion.Term.head» : Def :=
  ⟨"Term.head",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term")),
    (Term.Prj (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Term.head") (Term.Var 1)) Term.Efq))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Var 1) (Term.Var 0)))))),
    false⟩

def «theoryVersion.Term.inst» : Def :=
  ⟨"Term.inst",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))),
    false⟩

def «theoryVersion.Term.lift» : Def :=
  ⟨"Term.lift",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Term")))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Env.sub") (Term.Var 1)) (Term.Var 0))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.lift.at") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__lt") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) (Term.Var 0)) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Env.sub") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.sub") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))) Term.Efq))) Term.Efq)))),
    false⟩

def «theoryVersion.Term.lift.at» : Def :=
  ⟨"Term.lift.at",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Term.shift» : Def :=
  ⟨"Term.shift",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Term")))),
    (Term.Prj (Term.Mat "Term.Var" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.shift.at") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__lt") (Term.Var 2)) (Term.Var 0))) (Term.Var 2)) (Term.Var 1)) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Ref" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Ref") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Ann" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Ann") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))))) Term.Efq))))) (Term.Mat "Term.Let" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Let") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Typ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Min") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))))) Term.Efq))))) (Term.Mat "Term.All" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Lam" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Lam") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))))) Term.Efq))))) (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Sig" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Sig") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Tup" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Prj" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Prj") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Enu" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Mat") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Efq") (Term.Lab "()")))) Term.Efq) (Term.Mat "Term.Eql" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 4)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Rfl" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Rfl") (Term.Lab "()")))) Term.Efq) (Term.Mat "Term.Rwt" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Rwt") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 4)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) Term.Efq)))))))))))))))))))),
    false⟩

def «theoryVersion.Term.shift.at» : Def :=
  ⟨"Term.shift.at",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Nat")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 1))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.Var 1)) (Term.Var 0)))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Term.subst» : Def :=
  ⟨"Term.subst",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Term")))),
    (Term.Prj (Term.Mat "Term.Var" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Term.lift") (Term.Var 1)) (Term.Var 0)) (Term.Var 2)))) Term.Efq))) (Term.Mat "Term.Ref" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Ref") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Ann" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Ann") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))))) Term.Efq))))) (Term.Mat "Term.Let" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Let") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Typ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Min") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))))) Term.Efq))))) (Term.Mat "Term.All" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Lam" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Lam") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))))) Term.Efq))))) (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Sig" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Sig") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Tup" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Prj" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Prj") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Enu" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Mat") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Efq") (Term.Lab "()")))) Term.Efq) (Term.Mat "Term.Eql" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 4)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) (Term.Mat "Term.Rfl" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Rfl") (Term.Lab "()")))) Term.Efq) (Term.Mat "Term.Rwt" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Term.Rwt") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 4)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))))) Term.Efq))))))) Term.Efq)))))))))))))))))))),
    false⟩

def «theoryVersion.Term.takes» : Def :=
  ⟨"Term.takes",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Term.Lam" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq))))) (Term.Mat "Term.Prj" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq))) (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq))))))) (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))))))))),
    false⟩

def «theoryVersion.Byte.from__u32» : Def :=
  ⟨"Byte.from__u32",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.low") (Form.nat 8)) (Form.nat 24)) (Term.Var 0)) Term.Efq))) Term.Efq)),
    false⟩

def «theoryVersion.Byte.is__eq» : Def :=
  ⟨"Byte.is__eq",
    (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__eq") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.cmp") (Form.nat 8)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «theoryVersion.Byte.to__u32» : Def :=
  ⟨"Byte.to__u32",
    (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.Ref "U32")),
    (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.pad") (Form.nat 8)) (Form.nat 24)) (Term.Var 0)) (Term.Lab "()")))),
    false⟩

def «theoryVersion.Name.is__eq» : Def :=
  ⟨"Name.is__eq",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.is__eq") (Term.Var 3)) (Term.Var 1))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 2)) (Term.Var 0))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Word.low» : Def :=
  ⟨"Word.low",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.Var 1)) (Term.Var 0))) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 2))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()")))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.low") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Word.pad» : Def :=
  ⟨"Word.pad",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.Var 2)) (Term.Var 1)))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.zero") (Term.Var 1)))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.pad") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Conv» : Def :=
  ⟨"Conv",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Conv"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Conv.arms") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))),
    false⟩

def «theoryVersion.Conv.arms» : Def :=
  ⟨"Conv.arms",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Enu ["Conv"]) (Term.Typ (Term.Lab "Q1")))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Conv" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pars") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pars") (Term.Var 4)) (Term.Var 2)) (Term.Var 1)) (Term.Enu ["()"])))) Term.Efq)))),
    false⟩

def «theoryVersion.Ctx.get» : Def :=
  ⟨"Ctx.get",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Term")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Ctx.get") (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Def.Typed» : Def :=
  ⟨"Def.Typed",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Def") (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Def.Typed"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Def.Typed.arms") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «theoryVersion.Def.Typed.arms» : Def :=
  ⟨"Def.Typed.arms",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Def") (Term.All Quan.Q1 (Term.Enu ["Def.Typed"]) (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Def.Typed" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) (Term.Var 2)) (Term.Ref "Term.T1")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) (Term.Var 2)) (Term.Var 3)) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))))) (Term.Ref "Def")) (Term.Enu ["()"]))))))))) Term.Efq))),
    false⟩

def «theoryVersion.Fits» : Def :=
  ⟨"Fits",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Fits.conv", "Fits.typ", "Fits.enu", "Fits.all", "Fits.trans"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Fits.arms") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))),
    false⟩

def «theoryVersion.Fits.arms» : Def :=
  ⟨"Fits.arms",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Enu ["Fits.conv", "Fits.typ", "Fits.enu", "Fits.all", "Fits.trans"]) (Term.Typ (Term.Lab "Q1")))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Fits.conv" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Conv") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Enu ["()"])) (Term.Mat "Fits.typ" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Conv") (Term.Var 5)) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.Ref "Term.quan") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q2") (Term.Lab "()")))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Conv") (Term.Var 6)) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.Ref "Term.quan") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q2") (Term.Lab "()")))))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))))) (Term.Mat "Fits.enu" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.within") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))))) (Term.Mat "Fits.all" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Fits") (Term.Var 7)) (Term.Var 1)) (Term.Var 3)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Fits") (Term.Var 8)) (Term.Var 3)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Fits.trans" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Fits") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Fits") (Term.Var 4)) (Term.Var 1)) (Term.Var 2)) (Term.Enu ["()"])))) Term.Efq)))))))),
    false⟩

def «theoryVersion.Names.erase» : Def :=
  ⟨"Names.erase",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Names.erase.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 2)) (Term.Var 0))) (Term.Var 2)) (Term.Var 1)) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.erase") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Names.erase.if» : Def :=
  ⟨"Names.erase.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 1)))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Names.has» : Def :=
  ⟨"Names.has",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.has") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Names.quans» : Def :=
  ⟨"Names.quans",
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.name") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q0") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.name") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q1") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.name") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q2") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))),
    false⟩

def «theoryVersion.Names.within» : Def :=
  ⟨"Names.within",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.has") (Term.Var 0)) (Term.Var 2))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.within") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Par» : Def :=
  ⟨"Par",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Par.var", "Par.ref", "Par.ann", "Par.lett", "Par.typ", "Par.min", "Par.all", "Par.lam", "Par.app", "Par.sig",
 "Par.tup", "Par.prj", "Par.enu", "Par.lab", "Par.mat", "Par.efq", "Par.eql", "Par.rfl", "Par.rwt", "Par.delta",
 "Par.unann", "Par.unlet", "Par.beta", "Par.split", "Par.hit", "Par.miss", "Par.cast", "Par.meet"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par.arms") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))),
    false⟩

def «theoryVersion.Par.arms» : Def :=
  ⟨"Par.arms",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Enu ["Par.var", "Par.ref", "Par.ann", "Par.lett", "Par.typ", "Par.min", "Par.all", "Par.lam", "Par.app", "Par.sig",
 "Par.tup", "Par.prj", "Par.enu", "Par.lab", "Par.mat", "Par.efq", "Par.eql", "Par.rfl", "Par.rwt", "Par.delta",
 "Par.unann", "Par.unlet", "Par.beta", "Par.split", "Par.hit", "Par.miss", "Par.cast", "Par.meet"]) (Term.Typ (Term.Lab "Q1")))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Par.var" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))) (Term.Mat "Par.ref" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Ref") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Ref") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))) (Term.Mat "Par.ann" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 6)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Ann") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Ann") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))) (Term.Mat "Par.lett" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Let") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Let") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Par.typ" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 4)) (Term.Var 1)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))))) (Term.Mat "Par.min" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 6)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Min") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Min") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))) (Term.Mat "Par.all" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Par.lam" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 6)) (Term.Var 1)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Quan.lams__as") (Term.Var 3)) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Lam") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Lam") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))) (Term.Mat "Par.app" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Par.sig" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Sig") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Sig") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Par.tup" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Par.prj" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 4)) (Term.Var 1)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Prj") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Prj") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))))) (Term.Mat "Par.enu" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))) (Term.Mat "Par.lab" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))) (Term.Mat "Par.mat" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Mat") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Mat") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Par.efq" (Term.Sig Quan.Q1 (Term.Eql (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Term.Efq") (Term.Lab "()")) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Term.Efq") (Term.Lab "()")) (Term.Ref "Term")) (Term.Enu ["()"]))) (Term.Mat "Par.eql" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 5)) (Term.Var 4)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 9)) (Term.Var 4)) (Term.Var 3)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 10)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 10) (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 10) (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))))) (Term.Mat "Par.rfl" (Term.Sig Quan.Q1 (Term.Eql (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Term.Rfl") (Term.Lab "()")) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Term.Rfl") (Term.Lab "()")) (Term.Ref "Term")) (Term.Enu ["()"]))) (Term.Mat "Par.rwt" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 5)) (Term.Var 4)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 9)) (Term.Var 4)) (Term.Var 3)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 10)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 10) (Term.Tup Quan.Q1 (Term.Lab "Term.Rwt") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 10) (Term.Tup Quan.Q1 (Term.Lab "Term.Rwt") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))))) (Term.Mat "Par.delta" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Book.get") (Term.Var 6)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Def"))) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Ref") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))))))) (Term.Mat "Par.unann" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 4)) (Term.Var 1)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Ann") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Enu ["()"]))))) (Term.Mat "Par.unlet" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Let") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.Var 3)) (Term.Var 5)) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Par.beta" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 9)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 9) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Lam") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 9) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.Var 5)) (Term.Var 3)) (Term.Ref "Term")) (Term.Enu ["()"]))))))))))) (Term.Mat "Par.split" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 10)) (Term.Var 5)) (Term.Var 4)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 11)) (Term.Var 4)) (Term.Var 3)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 12)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 12) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 10) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Prj") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 9) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 12) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 11) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.fld") (Term.Var 10)) (Term.Var 11)) (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))))))) (Term.Mat "Par.hit" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 6)) (Term.Var 1)) (Term.Var 4)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 6) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Mat") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"]))))))) (Term.Mat "Par.miss" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 8)) (Term.Var 1)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 5)) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 9) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Mat") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Lab "()"))) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 9) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Lab "()"))) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))))) (Term.Mat "Par.cast" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 4)) (Term.Var 0)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Rwt") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Rfl") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"]))))) (Term.Mat "Par.meet" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 6)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 7)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Min") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Term.qmin") (Term.Var 5)) (Term.Var 3)) (Term.Ref "Term")) (Term.Enu ["()"]))))))))) Term.Efq))))))))))))))))))))))))))))))),
    false⟩

def «theoryVersion.Pars» : Def :=
  ⟨"Pars",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Pars.refl", "Pars.step"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pars.arms") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))),
    false⟩

def «theoryVersion.Pars.arms» : Def :=
  ⟨"Pars.arms",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Enu ["Pars.refl", "Pars.step"]) (Term.Typ (Term.Lab "Q1")))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Pars.refl" (Term.Sig Quan.Q1 (Term.Eql (Term.Var 1) (Term.Var 0) (Term.Ref "Term")) (Term.Enu ["()"])) (Term.Mat "Pars.step" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Par") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pars") (Term.Var 4)) (Term.Var 1)) (Term.Var 2)) (Term.Enu ["()"])))) Term.Efq))))),
    false⟩

def «theoryVersion.Quan.is__eq» : Def :=
  ⟨"Quan.is__eq",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.All Quan.Q1 (Term.Ref "Quan") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq) (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Prj (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq) (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Prj (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq) Term.Efq)))),
    false⟩

def «theoryVersion.Quan.lams__as» : Def :=
  ⟨"Quan.lams__as",
    (Term.All Quan.Q2 (Term.Ref "Quan") (Term.All Quan.Q2 (Term.Ref "Quan") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.is__eq") (Term.Var 1)) (Term.Var 0))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.is__eq") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Quan.lin") (Term.Var 0)))))),
    false⟩

def «theoryVersion.Quan.lin» : Def :=
  ⟨"Quan.lin",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.Ref "Quan")),
    (Term.Prj (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Quan.Q1") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Var 1) (Term.Var 0)))))),
    false⟩

def «theoryVersion.Term.T1» : Def :=
  ⟨"Term.T1",
    (Term.Ref "Term"),
    (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.quan") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q1") (Term.Lab "()"))) (Term.Lab "()"))),
    false⟩

def «theoryVersion.Term.T2» : Def :=
  ⟨"Term.T2",
    (Term.Ref "Term"),
    (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.quan") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q2") (Term.Lab "()"))) (Term.Lab "()"))),
    false⟩

def «theoryVersion.Term.at__pair» : Def :=
  ⟨"Term.at__pair",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 0)) (Form.nat 2)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))),
    false⟩

def «theoryVersion.Term.is__closed» : Def :=
  ⟨"Term.is__closed",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Term.Var" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__lt") (Term.Var 1)) (Term.Var 0))) Term.Efq))) (Term.Mat "Term.Ref" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq))) (Term.Mat "Term.Ann" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) (Term.Mat "Term.Let" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq))))))) (Term.Mat "Term.Typ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0))) Term.Efq))) (Term.Mat "Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) (Term.Mat "Term.All" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq))))))) (Term.Mat "Term.Lam" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) Term.Efq))))) (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Term.Sig" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq))))))) (Term.Mat "Term.Tup" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Term.Prj" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0))) Term.Efq))) (Term.Mat "Term.Enu" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq))) (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq))) (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) (Term.Mat "Term.Eql" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 3)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Var 0)))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Term.Rfl" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) (Term.Mat "Term.Rwt" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 3)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Lab "()")))))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.is__closed") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) Term.Efq)))))))))))))))))))),
    false⟩

def «theoryVersion.Term.is__quan» : Def :=
  ⟨"Term.is__quan",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Ref "Quan") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Quan.name") (Term.Var 0)))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))))))),
    false⟩

def «theoryVersion.Term.kindof» : Def :=
  ⟨"Term.kindof",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term"))),
    (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Ref "Term.T1")) Term.Efq) (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Ref "Term.T2")) Term.Efq) Term.Efq)))),
    false⟩

def «theoryVersion.Term.qmin» : Def :=
  ⟨"Term.qmin",
    (Term.All Quan.Q2 (Term.Ref "Term") (Term.All Quan.Q2 (Term.Ref "Term") (Term.Ref "Term"))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.qmin.pick") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.is__quan") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Quan.Q2") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.is__quan") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Quan.Q2") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.is__quan") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Quan.Q0") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.is__quan") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Quan.Q0") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.is__quan") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Quan.Q1") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.is__quan") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Quan.Q1") (Term.Lab "()"))))) (Term.Var 1)) (Term.Var 0)))),
    false⟩

def «theoryVersion.Term.qmin.pick» : Def :=
  ⟨"Term.qmin.pick",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term")))))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 1)))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.quan") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q0") (Term.Lab "()"))))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.quan") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q0") (Term.Lab "()")))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.quan") (Term.Tup Quan.Q1 (Term.Lab "Quan.Q1") (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Min") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Term.quan» : Def :=
  ⟨"Term.quan",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.Ref "Term")),
    (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.name") (Term.Var 0)) (Term.Lab "()")))),
    false⟩

def «theoryVersion.Term.up» : Def :=
  ⟨"Term.up",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term")),
    (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")))),
    false⟩

def «theoryVersion.Typed» : Def :=
  ⟨"Typed",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.Typ (Term.Lab "Q1")))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Typed.var", "Typed.ref", "Typed.ann", "Typed.lett", "Typed.typ", "Typed.min", "Typed.all", "Typed.lam", "Typed.app",
 "Typed.sig", "Typed.tup", "Typed.prj", "Typed.enu", "Typed.lab", "Typed.mat", "Typed.efq", "Typed.eql", "Typed.rfl",
 "Typed.rwt", "Typed.conv"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed.arms") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))))),
    false⟩

def «theoryVersion.Typed.arms» : Def :=
  ⟨"Typed.arms",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q0 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Enu ["Typed.var", "Typed.ref", "Typed.ann", "Typed.lett", "Typed.typ", "Typed.min", "Typed.all", "Typed.lam", "Typed.app",
 "Typed.sig", "Typed.tup", "Typed.prj", "Typed.enu", "Typed.lab", "Typed.mat", "Typed.efq", "Typed.eql", "Typed.rfl",
 "Typed.rwt", "Typed.conv"]) (Term.Typ (Term.Lab "Q1"))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Typed.var" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Ctx.get") (Term.Var 4)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Term"))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.shift") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))))) (Term.Mat "Typed.ref" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Book.get") (Term.Var 9)) (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Def"))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Ref") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.subst") (Term.Var 5)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Typed.ann" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 4)) (Term.Var 3)) (Term.Var 1)) (Term.Ref "Term.T1")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 5)) (Term.Var 4)) (Term.Var 1)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Ann") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Enu ["()"]))))) (Term.Mat "Typed.lett" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 7)) (Term.Var 6)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Typed.data") (Term.Var 8)) (Term.Var 7)) (Term.Var 4)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 9)) (Term.Var 8)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.Var 2)) (Term.Var 4))) (Term.Var 6)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Let") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))) (Term.Mat "Typed.typ" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 4)) (Term.Var 3)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Ref "Names.quans") (Term.Lab "()")))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 3) (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 3) (Term.Ref "Term.T1") (Term.Ref "Term")) (Term.Enu ["()"]))))) (Term.Mat "Typed.min" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 5)) (Term.Var 4)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Ref "Names.quans") (Term.Lab "()")))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 6)) (Term.Var 5)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Ref "Names.quans") (Term.Lab "()")))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 5) (Term.Tup Quan.Q1 (Term.Lab "Term.Min") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 5) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Ref "Names.quans") (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"]))))))) (Term.Mat "Typed.all" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 6)) (Term.Var 5)) (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.kindof") (Term.Var 2)) (Term.Ref "Term.T1"))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 7)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Lab "()"))))) (Term.Var 1)) (Term.Ref "Term.T1")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 6) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 6) (Term.Ref "Term.T1") (Term.Ref "Term")) (Term.Enu ["()"])))))))) (Term.Mat "Typed.lam" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.lives__as") (Term.Var 3)) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Typed.data") (Term.Var 9)) (Term.Var 8)) (Term.Var 5)) (Term.Var 3)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 10)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 9) (Term.Lab "()"))))) (Term.Var 2)) (Term.Var 3)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 9) (Term.Tup Quan.Q1 (Term.Lab "Term.Lam") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 9) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))))) (Term.Mat "Typed.app" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 8)) (Term.Var 7)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 9)) (Term.Var 8)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.Var 3)) (Term.Var 5)) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Typed.sig" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 7)) (Term.Var 6)) (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.kindof") (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 8)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 7) (Term.Lab "()"))))) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.up") (Term.Var 1)) (Term.Lab "()")))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Sig") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Typ") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))) (Term.Mat "Typed.tup" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 8)) (Term.Var 7)) (Term.Var 3)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 9)) (Term.Var 8)) (Term.Var 3)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.Var 1)) (Term.Var 4))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 8) (Term.Tup Quan.Q1 (Term.Lab "Term.Sig") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))) (Term.Mat "Typed.prj" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 10)) (Term.Var 9)) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.fld") (Term.Var 5)) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.at__pair") (Term.Var 5)) (Term.Var 1)) (Term.Lab "()"))))) (Term.Lab "()")))))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 9) (Term.Tup Quan.Q1 (Term.Lab "Term.Prj") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 9) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Sig") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))))) (Term.Mat "Typed.enu" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 2) (Term.Ref "Term.T2") (Term.Ref "Term")) (Term.Enu ["()"])))) (Term.Mat "Typed.lab" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.has") (Term.Var 0)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Ref "Term")) (Term.Enu ["()"])))))) (Term.Mat "Typed.mat" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.has") (Term.Var 4)) (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 11)) (Term.Var 10)) (Term.Var 4)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Lab "()"))))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 12)) (Term.Var 11)) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.erase") (Term.Var 6)) (Term.Var 7)) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 11) (Term.Tup Quan.Q1 (Term.Lab "Term.Mat") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 11) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 10) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"]))))))))))))) (Term.Mat "Typed.efq" (Term.Sig Quan.Q1 (Term.Ref "Quan") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.Efq") (Term.Lab "()")) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 4) (Term.Tup Quan.Q1 (Term.Lab "Term.All") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Enu") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))) (Term.Mat "Typed.eql" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 6)) (Term.Var 5)) (Term.Var 0)) (Term.Ref "Term.T1")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 7)) (Term.Var 6)) (Term.Var 3)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 8)) (Term.Var 7)) (Term.Var 3)) (Term.Var 2)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 7) (Term.Ref "Term.T2") (Term.Ref "Term")) (Term.Enu ["()"]))))))))) (Term.Mat "Typed.rfl" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Conv") (Term.Var 6)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 5) (Term.Tup Quan.Q1 (Term.Lab "Term.Rfl") (Term.Lab "()")) (Term.Ref "Term")) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 5) (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"]))))))) (Term.Mat "Typed.rwt" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 9)) (Term.Var 8)) (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 10)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Eql") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.up") (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.up") (Term.Var 1)) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 9) (Term.Lab "()")))) (Term.Lab "()"))))) (Term.Var 5)) (Term.Ref "Term.T1")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Fits") (Term.Var 11)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.Var 6)) (Term.App Quan.Q1 (Term.Ref "Term.up") (Term.Var 7)))) (Term.Var 3))) (Term.Var 8)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 12)) (Term.Var 11)) (Term.Var 6)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.inst") (Term.Var 7)) (Term.Tup Quan.Q1 (Term.Lab "Term.Rfl") (Term.Lab "()")))) (Term.Var 5))) (Term.Sig Quan.Q1 (Term.Eql (Term.Var 11) (Term.Tup Quan.Q1 (Term.Lab "Term.Rwt") (Term.Tup Quan.Q1 (Term.Var 9) (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 7) (Term.Lab "()"))))) (Term.Ref "Term")) (Term.Enu ["()"])))))))))))) (Term.Mat "Typed.conv" (Term.Sig Quan.Q1 (Term.Ref "Term") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Fits") (Term.Var 5)) (Term.Var 1)) (Term.Var 2)) (Term.Enu ["()"])))) Term.Efq)))))))))))))))))))))))),
    false⟩

def «theoryVersion.Typed.data» : Def :=
  ⟨"Typed.data",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q1 (Term.Ref "Quan") (Term.All Quan.Q1 (Term.Ref "Term") (Term.Typ (Term.Lab "Q1")))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Typed") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Ref "Term.T2"))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Ref "Unit")))))))),
    false⟩

def «theoryVersion.Arg.cmp» : Def :=
  ⟨"Arg.cmp",
    (Term.All Quan.Q2 (Term.Ref "Guard") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Arg") (Term.Ref "Cmp")))),
    (Term.Prj (Term.Mat "Guard" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Arg" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Arg.cmp.of") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cols.at") (Term.Var 5)) (Term.Var 2))) (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 1))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.cmp") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Guard.pat") (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()")))))))) (Term.Var 3))) (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 8) (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()")))))))) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) (Term.Var 1)))) Term.Efq))))) Term.Efq))) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «theoryVersion.Arg.cmp.of» : Def :=
  ⟨"Arg.cmp.of",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Cmp")) (Term.Ref "Cmp")))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()")))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()"))))))) Term.Efq) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()"))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()"))))))) Term.Efq) Term.Efq) Term.Efq)))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")))))))),
    false⟩

def «theoryVersion.Arg.descend» : Def :=
  ⟨"Arg.descend",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Arg")) (Term.All Quan.Q2 (Term.Ref "Guard") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Cmp")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()")))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Arg.descend.pick") (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Arg.cmp") (Term.Var 1)) (Term.Var 0)) (Term.Var 3))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Arg.descend") (Term.Var 3)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Arg.descend.pick» : Def :=
  ⟨"Arg.descend.pick",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Cmp")) (Term.Ref "Cmp"))),
    (Term.Prj (Term.Mat "EQ" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()")))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Var 2) (Term.Var 1))))))),
    false⟩

def «theoryVersion.Book.index» : Def :=
  ⟨"Book.index",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Book.index.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 5)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Book.index") (Term.Var 1)) (Term.Var 0)))) Term.Efq))) Term.Efq))))))))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Book.index.if» : Def :=
  ⟨"Book.index.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Lab "()"))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Bool.or__else» : Def :=
  ⟨"Bool.or__else",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Bool")) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()")))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Cmp.then» : Def :=
  ⟨"Cmp.then",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Cmp"))),
    (Term.Prj (Term.Mat "LT" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "LT") (Term.Lab "()"))) Term.Efq) (Term.Mat "EQ" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "GT" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()"))) Term.Efq) Term.Efq)))),
    false⟩

def «theoryVersion.Cols.add» : Def :=
  ⟨"Cols.add",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Ref "Bool") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cols.add") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Cols.at» : Def :=
  ⟨"Cols.at",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cols.at") (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Def.is__live» : Def :=
  ⟨"Def.is__live",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Bool")))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.tree") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))))))) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))))),
    false⟩

def «theoryVersion.Guard» : Def :=
  ⟨"Guard",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Guard"]) (Term.App Quan.Q1 (Term.Ref "Guard.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.Guard.arms» : Def :=
  ⟨"Guard.arms",
    (Term.All Quan.Q1 (Term.Enu ["Guard"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Guard" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece"))) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Hit")) (Term.Enu ["()"])))))) Term.Efq),
    false⟩

def «theoryVersion.Guard.at» : Def :=
  ⟨"Guard.at",
    (Term.All Quan.Q1 (Term.Ref "Guard") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Bool"))))),
    (Term.Prj (Term.Mat "Guard" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Term.Var" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Piece.is") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Tags.at") (Term.Var 4)) (Term.Var 0))) (Term.Var 2)) (Term.Var 1)) Term.Efq))) (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Hits.has") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))))))))) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «theoryVersion.Guard.bind» : Def :=
  ⟨"Guard.bind",
    (Term.All Quan.Q1 (Term.Ref "Guard") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")) (Term.Ref "Guard"))),
    (Term.Prj (Term.Mat "Guard" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))))) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «theoryVersion.Guard.hit» : Def :=
  ⟨"Guard.hit",
    (Term.All Quan.Q1 (Term.Ref "Guard") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Guard")))),
    (Term.Prj (Term.Mat "Guard" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))))) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Piece" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Hit") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Lab "()")))))))) Term.Efq) Term.Efq))))) Term.Efq))) Term.Efq))) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «theoryVersion.Guard.next» : Def :=
  ⟨"Guard.next",
    (Term.All Quan.Q1 (Term.Ref "Guard") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece"))) (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Next")))),
    (Term.Prj (Term.Mat "Guard" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Next") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))))) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))) Term.Efq))))) (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Next") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Piece") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.length") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cols.add") (Term.Var 3)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))))) Term.Efq) Term.Efq))) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «theoryVersion.Guard.pat» : Def :=
  ⟨"Guard.pat",
    (Term.All Quan.Q1 (Term.Ref "Guard") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Pat"))),
    (Term.Prj (Term.Mat "Guard" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Pat.of__hits") (Term.Var 1)) (Term.Var 0)) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Pat.of__tags") (Term.Var 2)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Pat.hole") (Term.Lab "()"))))) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «theoryVersion.Guard.tags» : Def :=
  ⟨"Guard.tags",
    (Term.All Quan.Q1 (Term.Ref "Guard") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")))),
    (Term.Prj (Term.Mat "Guard" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 1) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «theoryVersion.Hit» : Def :=
  ⟨"Hit",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Hit"]) (Term.App Quan.Q1 (Term.Ref "Hit.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.Hit.arms» : Def :=
  ⟨"Hit.arms",
    (Term.All Quan.Q1 (Term.Enu ["Hit"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Hit" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])))) Term.Efq),
    false⟩

def «theoryVersion.Hits.has» : Def :=
  ⟨"Hits.has",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Hit")) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Bool"))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Hit" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__eq") (Term.Var 6)) (Term.Var 2))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Path.is__eq") (Term.Var 5)) (Term.Var 1)))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 4)) (Term.Var 0)))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Hits.has") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))) Term.Efq))) Term.Efq))))))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Nat.when» : Def :=
  ⟨"Nat.when",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Nat")) (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()")))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Next» : Def :=
  ⟨"Next",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Next"]) (Term.App Quan.Q1 (Term.Ref "Next.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.Next.arms» : Def :=
  ⟨"Next.arms",
    (Term.All Quan.Q1 (Term.Enu ["Next"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Next" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")) (Term.Sig Quan.Q1 (Term.Ref "Guard") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece"))) (Term.Enu ["()"])))) Term.Efq),
    false⟩

def «theoryVersion.Next.guard» : Def :=
  ⟨"Next.guard",
    (Term.All Quan.Q1 (Term.Ref "Next") (Term.Ref "Guard")),
    (Term.Prj (Term.Mat "Next" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 1) Term.Efq))))))) Term.Efq)),
    false⟩

def «theoryVersion.Next.rest» : Def :=
  ⟨"Next.rest",
    (Term.All Quan.Q1 (Term.Ref "Next") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")))),
    (Term.Prj (Term.Mat "Next" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 0) Term.Efq))))))) Term.Efq)),
    false⟩

def «theoryVersion.Next.tag» : Def :=
  ⟨"Next.tag",
    (Term.All Quan.Q1 (Term.Ref "Next") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece"))),
    (Term.Prj (Term.Mat "Next" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 2) Term.Efq))))))) Term.Efq)),
    false⟩

def «theoryVersion.Pat» : Def :=
  ⟨"Pat",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Pat.hole", "Pat.pair"]) (Term.App Quan.Q1 (Term.Ref "Pat.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.Pat.arms» : Def :=
  ⟨"Pat.arms",
    (Term.All Quan.Q1 (Term.Enu ["Pat.hole", "Pat.pair"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Pat.hole" (Term.Enu ["()"]) (Term.Mat "Pat.pair" (Term.Sig Quan.Q1 (Term.Ref "Pat") (Term.Sig Quan.Q1 (Term.Ref "Pat") (Term.Enu ["()"]))) Term.Efq)),
    false⟩

def «theoryVersion.Pat.cmp» : Def :=
  ⟨"Pat.cmp",
    (Term.All Quan.Q1 (Term.Ref "Pat") (Term.All Quan.Q1 (Term.Ref "Guard") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Cmp")))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Walked.cmp") (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Walk.cmp") (Term.Lab "()"))) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))))),
    false⟩

def «theoryVersion.Pat.ins» : Def :=
  ⟨"Pat.ins",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.Ref "Pat") (Term.Ref "Pat"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Pat.pair") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.left") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Pat.ins") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Pat.right") (Term.Var 0))) (Term.Lab "()"))))) Term.Efq))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Pat.pair") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Pat.ins") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Pat.left") (Term.Var 0))) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.right") (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))) Term.Efq) Term.Efq)))) Term.Efq))),
    false⟩

def «theoryVersion.Pat.ins.if» : Def :=
  ⟨"Pat.ins.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Ref "Pat") (Term.Ref "Pat")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Pat.ins") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Path.reverse") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) (Term.Var 0)))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Pat.left» : Def :=
  ⟨"Pat.left",
    (Term.All Quan.Q1 (Term.Ref "Pat") (Term.Ref "Pat")),
    (Term.Prj (Term.Mat "Pat.hole" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Pat.hole") (Term.Lab "()")) Term.Efq) (Term.Mat "Pat.pair" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 1) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Pat.of__hits» : Def :=
  ⟨"Pat.of__hits",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Hit")) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Pat") (Term.Ref "Pat")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Hit" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Pat.of__hits") (Term.Var 2)) (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.ins.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__eq") (Term.Var 5)) (Term.Var 1))) (Term.Var 4)) (Term.Var 0))))) Term.Efq))) Term.Efq))))))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Pat.of__tags» : Def :=
  ⟨"Pat.of__tags",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece"))) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Pat") (Term.Ref "Pat")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Pat.of__tags") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))) Term.Efq))) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Piece" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Pat.of__tags") (Term.Var 2)) (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.ins.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__eq") (Term.Var 4)) (Term.Var 1))) (Term.Var 3)) (Term.Var 0))))) Term.Efq))) Term.Efq) Term.Efq))))) Term.Efq))) Term.Efq)))) Term.Efq))),
    false⟩

def «theoryVersion.Pat.right» : Def :=
  ⟨"Pat.right",
    (Term.All Quan.Q1 (Term.Ref "Pat") (Term.Ref "Pat")),
    (Term.Prj (Term.Mat "Pat.hole" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Pat.hole") (Term.Lab "()")) Term.Efq) (Term.Mat "Pat.pair" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 0) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Pat.walk» : Def :=
  ⟨"Pat.walk",
    (Term.All Quan.Q2 (Term.Ref "Pat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Walk") (Term.All Quan.Q2 (Term.Ref "Guard") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.Ref "Term") (Term.Ref "Walked")))))))),
    (Term.Prj (Term.Mat "Pat.hole" (Term.Mat "()" (Term.Prj (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Walk.cmp" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.cmp") (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Tup Quan.Q1 (Term.Lab "Pat.hole") (Term.Lab "()"))) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Walk.fields") (Term.Lab "()"))) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bool") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Lab "()"))))))))) Term.Efq) (Term.Mat "Walk.fields" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.fields") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.at") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bad") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))))))) Term.Efq) (Term.Mat "Walk.visit" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Walked.bool") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Lab "()"))))))) Term.Efq))) Term.Efq)))) Term.Efq))) (Term.Mat "Zero" (Term.Mat "()" (Term.Prj (Term.Mat "Walk.fields" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.fields") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.at") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bad") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))))))) Term.Efq) (Term.Mat "Walk.visit" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Walked.bool") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Lab "()"))))))) Term.Efq))) (Term.Mat "Walk.cmp" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) (Term.Lab "()"))))))) Term.Efq) Term.Efq)))) Term.Efq) Term.Efq))) Term.Efq) (Term.Mat "Pat.pair" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Walk.cmp" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.cmp") (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Tup Quan.Q1 (Term.Lab "Pat.pair") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Walk.fields") (Term.Lab "()"))) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Walk.visit") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Var 1)))))))) Term.Efq) (Term.Mat "Walk.fields" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Term.Tup" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.fields") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.at") (Term.Var 5)) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.pair") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.first") (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 3))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 10)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Walk.cmp") (Term.Lab "()"))) (Term.Var 7)) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Var 3)))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.at") (Term.Var 7)) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Var 3))))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.then") (Term.Var 0)) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 9)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Walk.fields") (Term.Lab "()"))) (Term.Var 7)) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Var 2))))))) Term.Efq))))))) (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.fields") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.at") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Var 0)))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bad") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))))))))))) Term.Efq) (Term.Mat "Walk.visit" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.visit") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Path.is__eq") (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 8)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Walk.cmp") (Term.Lab "()"))) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Var 1)))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 7)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Walk.visit") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()")))) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Var 1)))))))) Term.Efq))) Term.Efq)))) Term.Efq))) (Term.Mat "Zero" (Term.Mat "()" (Term.Prj (Term.Mat "Walk.fields" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Term.Tup" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.fields") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.at") (Term.Var 5)) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.pair") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.first") (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 3))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 9)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Walk.cmp") (Term.Lab "()"))) (Term.Var 7)) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Var 3)))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.at") (Term.Var 7)) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Var 3))))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Lab "()"))))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.then") (Term.Var 0)) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 8)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Walk.fields") (Term.Lab "()"))) (Term.Var 7)) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) (Term.Var 2))))))) Term.Efq))))))) (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.fields") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.at") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Var 0)))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bad") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))))))))))) Term.Efq) (Term.Mat "Walk.visit" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.visit") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Path.is__eq") (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 7)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Walk.cmp") (Term.Lab "()"))) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Var 1)))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Pat.walk") (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Walk.visit") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()")))) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Var 1)))))))) Term.Efq))) (Term.Mat "Walk.cmp" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) (Term.Lab "()"))))))) Term.Efq) Term.Efq)))) Term.Efq) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Pat.walk.cmp» : Def :=
  ⟨"Pat.walk.cmp",
    (Term.All Quan.Q1 (Term.Ref "Walked") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Ref "Walked")) (Term.Ref "Walked"))),
    (Term.Prj (Term.Mat "Walked.cmp" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) Term.Efq))) (Term.Mat "Walked.bad" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.visited") (Term.App Quan.Q1 (Term.Var 0) (Term.Var 1)))) Term.Efq))) (Term.Mat "Walked.bool" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq))) Term.Efq)))),
    false⟩

def «theoryVersion.Pat.walk.fields» : Def :=
  ⟨"Pat.walk.fields",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Walked")) (Term.Ref "Walked"))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()")))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Pat.walk.first» : Def :=
  ⟨"Pat.walk.first",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Walked")) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Bool")) (Term.Ref "Walked")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bool") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))) (Term.Lab "()"))))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Pat.walk.found» : Def :=
  ⟨"Pat.walk.found",
    (Term.All Quan.Q1 (Term.Ref "Walked") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Walked")) (Term.Ref "Walked"))),
    (Term.Prj (Term.Mat "Walked.cmp" (Term.Prj (Term.Prj (Term.Mat "GT" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()")))) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bool") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq)))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()")))))))),
    false⟩

def «theoryVersion.Pat.walk.pair» : Def :=
  ⟨"Pat.walk.pair",
    (Term.All Quan.Q1 (Term.Ref "Walked") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Walked")) (Term.Ref "Walked")))),
    (Term.Prj (Term.Mat "Walked.cmp" (Term.Prj (Term.Prj (Term.Mat "GT" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bad") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Var 2))))) Term.Efq)))))) (Term.Mat "Walked.bool" (Term.Prj (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()"))))) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bad") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) Term.Efq)))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.bad") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))))))),
    false⟩

def «theoryVersion.Pat.walk.then» : Def :=
  ⟨"Pat.walk.then",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.All Quan.Q1 (Term.Ref "Walked") (Term.Ref "Walked"))),
    (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Walked.cmp" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.then") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Var 1) (Term.Var 0))))))),
    false⟩

def «theoryVersion.Pat.walk.visit» : Def :=
  ⟨"Pat.walk.visit",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Walked")) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Walked")) (Term.Ref "Walked")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Pat.walk.found") (Term.App Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()")))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 1) (Term.Var 0)))))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Pat.walk.visited» : Def :=
  ⟨"Pat.walk.visited",
    (Term.All Quan.Q1 (Term.Ref "Walked") (Term.Ref "Walked")),
    (Term.Prj (Term.Mat "Walked.bool" (Term.Prj (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "LT") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq)))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Walked.cmp") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) (Term.Lab "()"))))))),
    false⟩

def «theoryVersion.Path.is__eq» : Def :=
  ⟨"Path.is__eq",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Path.is__eq.if") (Term.Var 3)) (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Path.is__eq") (Term.Var 2)) (Term.Var 0))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Path.is__eq.if» : Def :=
  ⟨"Path.is__eq.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))))))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Path.reverse» : Def :=
  ⟨"Path.reverse",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Path.reverse") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Piece» : Def :=
  ⟨"Piece",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Piece"]) (Term.App Quan.Q1 (Term.Ref "Piece.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.Piece.arms» : Def :=
  ⟨"Piece.arms",
    (Term.All Quan.Q1 (Term.Enu ["Piece"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Piece" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «theoryVersion.Piece.field» : Def :=
  ⟨"Piece.field",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")) (Term.All Quan.Q1 (Term.Ref "Bool") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")))),
    (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Piece" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Piece") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) Term.Efq) Term.Efq))))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Piece.is» : Def :=
  ⟨"Piece.is",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Prj (Term.Mat "Piece" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__eq") (Term.Var 3)) (Term.Var 1))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Path.is__eq") (Term.Var 2)) (Term.Var 0))))) Term.Efq) Term.Efq))))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Quan.allows» : Def :=
  ⟨"Quan.allows",
    (Term.All Quan.Q1 (Term.Ref "Quan") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Quan.Q0" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__eq") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")))) Term.Efq) (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__le") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))))) Term.Efq) (Term.Mat "Quan.Q2" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) Term.Efq)))),
    false⟩

def «theoryVersion.Tags.at» : Def :=
  ⟨"Tags.at",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece"))) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Var 1) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Tags.at") (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Term.called» : Def :=
  ⟨"Term.called",
    (Term.All Quan.Q1 (Term.Ref "Guard") (Term.All Quan.Q2 (Term.Ref "Term") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.called.head") (Term.App Quan.Q1 (Term.Ref "Term.head") (Term.Var 0))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.args") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) (Term.Var 1)))),
    false⟩

def «theoryVersion.Term.called.at» : Def :=
  ⟨"Term.called.at",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Cmp")) (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or__else") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__lt") (Term.Var 2)) (Term.Var 1))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.called.own") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__eq") (Term.Var 3)) (Term.Var 2))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 2) (Term.Var 0)))))))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Term.called.head» : Def :=
  ⟨"Term.called.head",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Arg")) (Term.All Quan.Q2 (Term.Ref "Guard") (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "Term.Ref" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Guard" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.called.at") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Book.index") (Term.Var 4)) (Term.Var 6))) (Term.Var 3)) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Arg.descend") (Term.Var 6)) (Term.Tup Quan.Q1 (Term.Lab "Guard") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))) Term.Efq))))))))))) Term.Efq))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))))),
    false⟩

def «theoryVersion.Term.called.own» : Def :=
  ⟨"Term.called.own",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Cmp")) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__lt") (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Term.live» : Def :=
  ⟨"Term.live",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q2 (Term.Ref "Guard") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or__else") (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.Var 0))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.called") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))))))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or__else") (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 4)))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 3)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))))) Term.Efq))))))) (Term.Mat "Term.Ref" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or__else") (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.Var 0))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.called") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Term.Ref") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))))))) Term.Efq))) (Term.Mat "Term.Ann" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))))) Term.Efq))))) (Term.Mat "Term.Let" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.allows") (Term.Var 4)) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or__else") (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 4)))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 4)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))))))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.bind") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))) Term.Efq))))))) (Term.Mat "Term.Lam" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.allows") (Term.Var 3)) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.bind") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))) Term.Efq))))) (Term.Mat "Term.Tup" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or__else") (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 4)))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 4)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))) Term.Efq))))))) (Term.Mat "Term.Prj" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))))) Term.Efq))) (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))) Term.Efq))))))) (Term.Mat "Term.Rwt" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 4)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))) Term.Efq))))))) (Term.Mat "Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))))))))))))))))),
    false⟩

def «theoryVersion.Term.node» : Def :=
  ⟨"Term.node",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Prj (Term.Mat "Term.Var" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Term.takes") (Term.App Quan.Q1 (Term.Ref "Term.head") (Term.Var 1))) Term.Efq) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Term.takes") (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Var 1) (Term.Var 0)) (Term.Lab "()")))))) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.takes") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Var 0))))))),
    false⟩

def «theoryVersion.Term.tree» : Def :=
  ⟨"Term.tree",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q2 (Term.Ref "Guard") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Piece"))) (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "Term.Lam" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Let Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.next") (Term.Var 1)) (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 3))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Quan.allows") (Term.Var 4)) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.tree") (Term.Var 3)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.bind") (Term.App Quan.Q1 (Term.Ref "Next.guard") (Term.Var 0))) (Term.App Quan.Q1 (Term.Ref "Next.tag") (Term.Var 0)))) (Term.App Quan.Q1 (Term.Ref "Next.rest") (Term.Var 0))))))) Term.Efq))))) (Term.Mat "Term.Prj" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Let Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.next") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.tree") (Term.Var 3)) (Term.App Quan.Q1 (Term.Ref "Next.guard") (Term.Var 0))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Piece.field") (Term.App Quan.Q1 (Term.Ref "Next.tag") (Term.Var 0))) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Piece.field") (Term.App Quan.Q1 (Term.Ref "Next.tag") (Term.Var 0))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Next.rest") (Term.Var 0)) (Term.Lab "()")))) (Term.Lab "()")))))))) Term.Efq))) (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Let Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.next") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.tree") (Term.Var 4)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Guard.hit") (Term.App Quan.Q1 (Term.Ref "Next.guard") (Term.Var 0))) (Term.App Quan.Q1 (Term.Ref "Next.tag") (Term.Var 0))) (Term.Var 5))) (Term.App Quan.Q1 (Term.Ref "Next.rest") (Term.Var 0)))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.tree") (Term.Var 3)) (Term.App Quan.Q1 (Term.Ref "Next.guard") (Term.Var 0))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Next.tag") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Next.rest") (Term.Var 0)) (Term.Lab "()"))))))))) Term.Efq))))))) (Term.Mat "Term.Efq" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))) Term.Efq) (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Prj (Term.Mat "Term.Var" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Term.tree.app") (Term.App Quan.Q1 (Term.Ref "Term.node") (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.Lab "()"))))))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.tree") (Term.Var 4)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Tags.at") (Term.App Quan.Q1 (Term.Ref "Guard.tags") (Term.Var 2))) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Var") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))) (Term.Lab "()")))))) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))))))) Term.Efq) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Var 3) (Term.Var 2)) (Term.Lab "()")))))) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))))) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.live") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Var 2))) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))))))))))))),
    false⟩

def «theoryVersion.Term.tree.app» : Def :=
  ⟨"Term.tree.app",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Bool")) (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Term.uses» : Def :=
  ⟨"Term.uses",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "Term.Var" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses.var") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__eq") (Term.Var 0)) (Term.Var 1)))) Term.Efq))) (Term.Mat "Term.Ann" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 2)) (Term.Var 0))) Term.Efq))))) (Term.Mat "Term.Let" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.when") (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 3))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 3)) (Term.Var 1))))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq))))))) (Term.Mat "Term.Lam" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) Term.Efq))))) (Term.Mat "Term.App" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.when") (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 3))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 2)) (Term.Var 1)))))) Term.Efq))))))) (Term.Mat "Term.Tup" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.when") (Term.App Quan.Q1 (Term.Ref "Quan.live") (Term.Var 3))) (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 3)) (Term.Var 1))))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Term.Prj" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 1)) (Term.Var 0))) Term.Efq))) (Term.Mat "Term.Mat" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Term.Rwt" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 3)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))))) (Term.Mat "Term.Min" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Term.uses") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")))))))))))))))),
    false⟩

def «theoryVersion.Term.uses.var» : Def :=
  ⟨"Term.uses.var",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Nat")),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Walk» : Def :=
  ⟨"Walk",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Walk.cmp", "Walk.fields", "Walk.visit"]) (Term.App Quan.Q1 (Term.Ref "Walk.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.Walk.arms» : Def :=
  ⟨"Walk.arms",
    (Term.All Quan.Q1 (Term.Enu ["Walk.cmp", "Walk.fields", "Walk.visit"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Walk.cmp" (Term.Enu ["()"]) (Term.Mat "Walk.fields" (Term.Enu ["()"]) (Term.Mat "Walk.visit" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Enu ["()"])) Term.Efq))),
    false⟩

def «theoryVersion.Walked» : Def :=
  ⟨"Walked",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Walked.cmp", "Walked.bad", "Walked.bool"]) (Term.App Quan.Q1 (Term.Ref "Walked.arms") (Term.Var 0))),
    false⟩

def «theoryVersion.Walked.arms» : Def :=
  ⟨"Walked.arms",
    (Term.All Quan.Q1 (Term.Enu ["Walked.cmp", "Walked.bad", "Walked.bool"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Walked.cmp" (Term.Sig Quan.Q1 (Term.Ref "Cmp") (Term.Enu ["()"])) (Term.Mat "Walked.bad" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Enu ["()"])) (Term.Mat "Walked.bool" (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Enu ["()"])) Term.Efq))),
    false⟩

def «theoryVersion.Walked.cmp» : Def :=
  ⟨"Walked.cmp",
    (Term.All Quan.Q1 (Term.Ref "Walked") (Term.Ref "Cmp")),
    (Term.Prj (Term.Mat "Walked.cmp" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 0) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")))))),
    false⟩

def «theoryVersion.Def.Good» : Def :=
  ⟨"Def.Good",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Def") (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Def.Typed") (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))))) (Term.Lam Quan.Q0 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Def.is__live") (Term.Var 6)) (Term.Var 5)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")))) Term.Efq))))))))) Term.Efq)))),
    false⟩

def «theoryVersion.Defs.Good» : Def :=
  ⟨"Defs.Good",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Ref "Unit") Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Def.Good") (Term.Var 3)) (Term.Var 2)) (Term.Var 1))) (Term.Lam Quan.Q0 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.Good") (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))) (Term.Var 1)))) Term.Efq))))) Term.Efq))))),
    false⟩

def «theoryVersion.Defs.fill» : Def :=
  ⟨"Defs.fill",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "World.body") (Term.Var 1)) (Term.Var 0)) (Term.Var 6)) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()")))))) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.fill") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))))) Term.Efq))) Term.Efq))))))))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Defs.keep» : Def :=
  ⟨"Defs.keep",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.keep.if") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Names.has") (Term.Var 0)) (Term.Var 5))) (Term.Tup Quan.Q1 (Term.Lab "Def") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 4) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.keep") (Term.Var 1)) (Term.Var 0)))) Term.Efq))) Term.Efq))))))))) Term.Efq))) Term.Efq))),
    false⟩

def «theoryVersion.Defs.keep.if» : Def :=
  ⟨"Defs.keep.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Def") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def"))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Proven» : Def :=
  ⟨"Proven",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Proven"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Proven.arms") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «theoryVersion.Proven.arms» : Def :=
  ⟨"Proven.arms",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Enu ["Proven"]) (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Proven" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.Sig Quan.Q1 (Term.Ref "Def") (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Book.get") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.keep") (Term.Var 3)) (Term.Var 1))) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Def"))) (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Defs.Good") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.keep") (Term.Var 4)) (Term.Var 2))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Defs.keep") (Term.Var 4)) (Term.Var 2))) (Term.Enu ["()"]))))) Term.Efq))),
    false⟩

def «theoryVersion.World.body» : Def :=
  ⟨"World.body",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term"))))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "World.body.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 5)) (Term.Var 1))) (Term.Var 3)) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "World.body") (Term.Var 4)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Var 0))))))) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Var 0)))))))),
    false⟩

def «theoryVersion.World.body.if» : Def :=
  ⟨"World.body.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Term") (Term.All Quan.Q1 (Term.Ref "Term") (Term.Ref "Term")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 1))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Bytes.four» : Def :=
  ⟨"Bytes.four",
    (Term.All Quan.Q2 (Term.Ref "U32") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.shrn") (Term.Var 1)) (Form.nat 24))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.shrn") (Term.Var 1)) (Form.nat 16))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.shrn") (Term.Var 1)) (Form.nat 8))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))))),
    false⟩

def «theoryVersion.Bytes.at» : Def :=
  ⟨"Bytes.at",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bytes.at") (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Command.ask» : Def :=
  ⟨"Command.ask",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit67")) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Bytes.four") (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Bytes.four") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) (Term.Lab "()")))))),
    false⟩

def «theoryVersion.Command.book» : Def :=
  ⟨"Command.book",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Command.book.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 2))) (Term.Ref "U32.lit73"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.App Quan.Q1 (Term.Ref "Byte.to__u32") (Term.Var 2))) (Term.Ref "U32.lit66"))) (Term.Var 1)) (Term.Var 0))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Command.book.if» : Def :=
  ⟨"Command.book.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 0)) (Term.Var 1)))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))),
    false⟩

def «theoryVersion.Commands.book» : Def :=
  ⟨"Commands.book",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Commands.book") (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Command.book") (Term.Var 2)) (Term.Var 0)))) Term.Efq))))) Term.Efq))),
    false⟩

def «theoryVersion.Def.name» : Def :=
  ⟨"Def.name",
    (Term.All Quan.Q1 (Term.Ref "Def") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Prj (Term.Mat "Def" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 3) Term.Efq))))))))) Term.Efq)),
    false⟩

def «theoryVersion.Defs.Distinct» : Def :=
  ⟨"Defs.Distinct",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.Typ (Term.Lab "Q1"))),
    (Term.Lam Quan.Q1 (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Def") (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.get") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Def"))) (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Book.index") (Term.Var 3)) (Term.App Quan.Q1 (Term.Ref "Def.name") (Term.Var 1))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat"))))))),
    false⟩

def «theoryVersion.Good» : Def :=
  ⟨"Good",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Nat") (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Good"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Good.arms") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «theoryVersion.Good.arms» : Def :=
  ⟨"Good.arms",
    (Term.All Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q0 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Enu ["Good"]) (Term.Typ (Term.Lab "Q1"))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Good" (Term.Sig Quan.Q1 (Term.Ref "Def") (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.get") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Def"))) (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Def.Good") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Sig Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Book.index") (Term.Var 4)) (Term.App Quan.Q1 (Term.Ref "Def.name") (Term.Var 2))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat"))) (Term.Enu ["()"]))))) Term.Efq))),
    false⟩

def theoryVersion : List Def :=
  [«theoryVersion.Answer.Claim»,
   «theoryVersion.Bool»,
   «theoryVersion.Bool.and»,
   «theoryVersion.Bool.arms»,
   «theoryVersion.Bool.cmp»,
   «theoryVersion.Bool.full__add»,
   «theoryVersion.Bool.not»,
   «theoryVersion.Bool.or»,
   «theoryVersion.Bool.xor»,
   «theoryVersion.Cmp»,
   «theoryVersion.Cmp.arms»,
   «theoryVersion.Cmp.is__eq»,
   «theoryVersion.Cmp.is__le»,
   «theoryVersion.Cmp.is__lt»,
   «theoryVersion.Defs.bodies»,
   «theoryVersion.Found.Claim»,
   «theoryVersion.Goals.Proven»,
   «theoryVersion.Law.Run»,
   «theoryVersion.Law.Session»,
   «theoryVersion.List»,
   «theoryVersion.List.append»,
   «theoryVersion.List.arms»,
   «theoryVersion.List.get»,
   «theoryVersion.List.length»,
   «theoryVersion.Live.reply»,
   «theoryVersion.Live.said»,
   «theoryVersion.Maybe»,
   «theoryVersion.Maybe.arms»,
   «theoryVersion.Nat»,
   «theoryVersion.Nat.add»,
   «theoryVersion.Nat.arms»,
   «theoryVersion.Nat.cmp»,
   «theoryVersion.Nat.double»,
   «theoryVersion.Nat.is__eq»,
   «theoryVersion.Nat.is__le»,
   «theoryVersion.Nat.is__lt»,
   «theoryVersion.Nat.sub»,
   «theoryVersion.Pair»,
   «theoryVersion.Session.reply»,
   «theoryVersion.Sigma»,
   «theoryVersion.Sigma.arms»,
   «theoryVersion.Tagged.book»,
   «theoryVersion.Tagged.book.if»,
   «theoryVersion.U32»,
   «theoryVersion.U32.add»,
   «theoryVersion.U32.arms»,
   «theoryVersion.U32.cmp»,
   «theoryVersion.U32.from__nat»,
   «theoryVersion.U32.inc»,
   «theoryVersion.U32.is__eq»,
   «theoryVersion.U32.lit0»,
   «theoryVersion.U32.lit48»,
   «theoryVersion.U32.lit49»,
   «theoryVersion.U32.lit50»,
   «theoryVersion.U32.lit66»,
   «theoryVersion.U32.lit67»,
   «theoryVersion.U32.lit73»,
   «theoryVersion.U32.lit81»,
   «theoryVersion.U32.shr»,
   «theoryVersion.U32.shrn»,
   «theoryVersion.U32.to__nat»,
   «theoryVersion.Unit»,
   «theoryVersion.Unit.arms»,
   «theoryVersion.Word»,
   «theoryVersion.Word.Con»,
   «theoryVersion.Word.Con.arms»,
   «theoryVersion.Word.Nil»,
   «theoryVersion.Word.Nil.arms»,
   «theoryVersion.Word.adc.group»,
   «theoryVersion.Word.add»,
   «theoryVersion.Word.cmp»,
   «theoryVersion.Word.cmp.fin»,
   «theoryVersion.Word.inc»,
   «theoryVersion.Word.shr»,
   «theoryVersion.Word.shr.pad»,
   «theoryVersion.Word.to__nat»,
   «theoryVersion.Word.zero»,
   «theoryVersion.Def»,
   «theoryVersion.Def.arms»,
   «theoryVersion.Quan»,
   «theoryVersion.Quan.arms»,
   «theoryVersion.Term»,
   «theoryVersion.Term.arms»,
   «theoryVersion.Arg»,
   «theoryVersion.Arg.arms»,
   «theoryVersion.Book.get»,
   «theoryVersion.Book.get.if»,
   «theoryVersion.Env.sub»,
   «theoryVersion.Quan.fld»,
   «theoryVersion.Quan.live»,
   «theoryVersion.Quan.lives__as»,
   «theoryVersion.Quan.name»,
   «theoryVersion.Term.args»,
   «theoryVersion.Term.head»,
   «theoryVersion.Term.inst»,
   «theoryVersion.Term.lift»,
   «theoryVersion.Term.lift.at»,
   «theoryVersion.Term.shift»,
   «theoryVersion.Term.shift.at»,
   «theoryVersion.Term.subst»,
   «theoryVersion.Term.takes»,
   «theoryVersion.Byte.from__u32»,
   «theoryVersion.Byte.is__eq»,
   «theoryVersion.Byte.to__u32»,
   «theoryVersion.Name.is__eq»,
   «theoryVersion.Word.low»,
   «theoryVersion.Word.pad»,
   «theoryVersion.Conv»,
   «theoryVersion.Conv.arms»,
   «theoryVersion.Ctx.get»,
   «theoryVersion.Def.Typed»,
   «theoryVersion.Def.Typed.arms»,
   «theoryVersion.Fits»,
   «theoryVersion.Fits.arms»,
   «theoryVersion.Names.erase»,
   «theoryVersion.Names.erase.if»,
   «theoryVersion.Names.has»,
   «theoryVersion.Names.quans»,
   «theoryVersion.Names.within»,
   «theoryVersion.Par»,
   «theoryVersion.Par.arms»,
   «theoryVersion.Pars»,
   «theoryVersion.Pars.arms»,
   «theoryVersion.Quan.is__eq»,
   «theoryVersion.Quan.lams__as»,
   «theoryVersion.Quan.lin»,
   «theoryVersion.Term.T1»,
   «theoryVersion.Term.T2»,
   «theoryVersion.Term.at__pair»,
   «theoryVersion.Term.is__closed»,
   «theoryVersion.Term.is__quan»,
   «theoryVersion.Term.kindof»,
   «theoryVersion.Term.qmin»,
   «theoryVersion.Term.qmin.pick»,
   «theoryVersion.Term.quan»,
   «theoryVersion.Term.up»,
   «theoryVersion.Typed»,
   «theoryVersion.Typed.arms»,
   «theoryVersion.Typed.data»,
   «theoryVersion.Arg.cmp»,
   «theoryVersion.Arg.cmp.of»,
   «theoryVersion.Arg.descend»,
   «theoryVersion.Arg.descend.pick»,
   «theoryVersion.Book.index»,
   «theoryVersion.Book.index.if»,
   «theoryVersion.Bool.or__else»,
   «theoryVersion.Cmp.then»,
   «theoryVersion.Cols.add»,
   «theoryVersion.Cols.at»,
   «theoryVersion.Def.is__live»,
   «theoryVersion.Guard»,
   «theoryVersion.Guard.arms»,
   «theoryVersion.Guard.at»,
   «theoryVersion.Guard.bind»,
   «theoryVersion.Guard.hit»,
   «theoryVersion.Guard.next»,
   «theoryVersion.Guard.pat»,
   «theoryVersion.Guard.tags»,
   «theoryVersion.Hit»,
   «theoryVersion.Hit.arms»,
   «theoryVersion.Hits.has»,
   «theoryVersion.Nat.when»,
   «theoryVersion.Next»,
   «theoryVersion.Next.arms»,
   «theoryVersion.Next.guard»,
   «theoryVersion.Next.rest»,
   «theoryVersion.Next.tag»,
   «theoryVersion.Pat»,
   «theoryVersion.Pat.arms»,
   «theoryVersion.Pat.cmp»,
   «theoryVersion.Pat.ins»,
   «theoryVersion.Pat.ins.if»,
   «theoryVersion.Pat.left»,
   «theoryVersion.Pat.of__hits»,
   «theoryVersion.Pat.of__tags»,
   «theoryVersion.Pat.right»,
   «theoryVersion.Pat.walk»,
   «theoryVersion.Pat.walk.cmp»,
   «theoryVersion.Pat.walk.fields»,
   «theoryVersion.Pat.walk.first»,
   «theoryVersion.Pat.walk.found»,
   «theoryVersion.Pat.walk.pair»,
   «theoryVersion.Pat.walk.then»,
   «theoryVersion.Pat.walk.visit»,
   «theoryVersion.Pat.walk.visited»,
   «theoryVersion.Path.is__eq»,
   «theoryVersion.Path.is__eq.if»,
   «theoryVersion.Path.reverse»,
   «theoryVersion.Piece»,
   «theoryVersion.Piece.arms»,
   «theoryVersion.Piece.field»,
   «theoryVersion.Piece.is»,
   «theoryVersion.Quan.allows»,
   «theoryVersion.Tags.at»,
   «theoryVersion.Term.called»,
   «theoryVersion.Term.called.at»,
   «theoryVersion.Term.called.head»,
   «theoryVersion.Term.called.own»,
   «theoryVersion.Term.live»,
   «theoryVersion.Term.node»,
   «theoryVersion.Term.tree»,
   «theoryVersion.Term.tree.app»,
   «theoryVersion.Term.uses»,
   «theoryVersion.Term.uses.var»,
   «theoryVersion.Walk»,
   «theoryVersion.Walk.arms»,
   «theoryVersion.Walked»,
   «theoryVersion.Walked.arms»,
   «theoryVersion.Walked.cmp»,
   «theoryVersion.Def.Good»,
   «theoryVersion.Defs.Good»,
   «theoryVersion.Defs.fill»,
   «theoryVersion.Defs.keep»,
   «theoryVersion.Defs.keep.if»,
   «theoryVersion.Proven»,
   «theoryVersion.Proven.arms»,
   «theoryVersion.World.body»,
   «theoryVersion.World.body.if»,
   «theoryVersion.Bytes.four»,
   «theoryVersion.Bytes.at»,
   «theoryVersion.Command.ask»,
   «theoryVersion.Command.book»,
   «theoryVersion.Command.book.if»,
   «theoryVersion.Commands.book»,
   «theoryVersion.Def.name»,
   «theoryVersion.Defs.Distinct»,
   «theoryVersion.Good»,
   «theoryVersion.Good.arms»]
