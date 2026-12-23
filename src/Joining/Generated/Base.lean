import Shared.DataForm

-- Made by src/Shared/scripts/Defs.lean from the `bend -o` output of src/main.bend (src/Joining/generate.ts).
-- Do not edit it.

open Quan Term

set_option maxRecDepth 100000

def «baseVersion.Bool» : Def :=
  ⟨"Bool",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["False", "True"]) (Term.App Quan.Q1 (Term.Ref "Bool.arms") (Term.Var 0))),
    false⟩

def «baseVersion.Bool.and» : Def :=
  ⟨"Bool.and",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) Term.Efq))),
    false⟩

def «baseVersion.Bool.arms» : Def :=
  ⟨"Bool.arms",
    (Term.All Quan.Q1 (Term.Enu ["False", "True"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "False" (Term.Enu ["()"]) (Term.Mat "True" (Term.Enu ["()"]) Term.Efq)),
    false⟩

def «baseVersion.Bool.cmp» : Def :=
  ⟨"Bool.cmp",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Cmp"))),
    (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()")) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "LT") (Term.Lab "()")) Term.Efq) Term.Efq))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()")) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))),
    false⟩

def «baseVersion.Bool.full__add» : Def :=
  ⟨"Bool.full__add",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q2 (Term.Ref "Bool") (Term.All Quan.Q2 (Term.Ref "Bool") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.Ref "Bool")) (Term.Ref "Bool"))))),
    (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Tuple") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.xor") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Tuple") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.xor") (Term.Var 1)) (Term.Var 0))) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))))) Term.Efq) Term.Efq))),
    false⟩

def «baseVersion.Bool.not» : Def :=
  ⟨"Bool.not",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «baseVersion.Bool.or» : Def :=
  ⟨"Bool.or",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «baseVersion.Bool.pick» : Def :=
  ⟨"Bool.pick",
    (Term.All Quan.Q0 (Term.Typ (Term.Lab "Q1")) (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Var 1) (Term.All Quan.Q1 (Term.Var 2) (Term.Var 3))))),
    (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 1))) Term.Efq) Term.Efq)))),
    false⟩

def «baseVersion.Bool.xor» : Def :=
  ⟨"Bool.xor",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.Var 0))) Term.Efq) Term.Efq))),
    false⟩

def «baseVersion.Cmp» : Def :=
  ⟨"Cmp",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["LT", "EQ", "GT"]) (Term.App Quan.Q1 (Term.Ref "Cmp.arms") (Term.Var 0))),
    false⟩

def «baseVersion.Cmp.arms» : Def :=
  ⟨"Cmp.arms",
    (Term.All Quan.Q1 (Term.Enu ["LT", "EQ", "GT"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "LT" (Term.Enu ["()"]) (Term.Mat "EQ" (Term.Enu ["()"]) (Term.Mat "GT" (Term.Enu ["()"]) Term.Efq))),
    false⟩

def «baseVersion.Cmp.is__eq» : Def :=
  ⟨"Cmp.is__eq",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "EQ" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))),
    false⟩

def «baseVersion.Cmp.is__ge» : Def :=
  ⟨"Cmp.is__ge",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "LT" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))),
    false⟩

def «baseVersion.Cmp.is__le» : Def :=
  ⟨"Cmp.is__le",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "GT" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))),
    false⟩

def «baseVersion.Cmp.is__lt» : Def :=
  ⟨"Cmp.is__lt",
    (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "LT" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))),
    false⟩

def «baseVersion.Either» : Def :=
  ⟨"Either",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.Typ (Term.Min (Term.Var 3) (Term.Var 2))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Inl", "Inr"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Either.arms") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))))),
    false⟩

def «baseVersion.Either.arms» : Def :=
  ⟨"Either.arms",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q1 (Term.Enu ["Inl", "Inr"]) (Term.Typ (Term.Min (Term.Var 4) (Term.Var 3)))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Inl" (Term.Sig Quan.Q1 (Term.Var 1) (Term.Enu ["()"])) (Term.Mat "Inr" (Term.Sig Quan.Q1 (Term.Var 0) (Term.Enu ["()"])) Term.Efq)))))),
    false⟩

def «baseVersion.Empty» : Def :=
  ⟨"Empty",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu []) (Term.App Quan.Q1 (Term.Ref "Empty.arms") (Term.Var 0))),
    false⟩

def «baseVersion.Empty.arms» : Def :=
  ⟨"Empty.arms",
    (Term.All Quan.Q1 (Term.Enu []) (Term.Typ (Term.Lab "Q2"))),
    Term.Efq,
    false⟩

def «baseVersion.Exists» : Def :=
  ⟨"Exists",
    (Term.All Quan.Q0 (Term.Typ (Term.Lab "Q1")) (Term.All Quan.Q0 (Term.All Quan.Q0 (Term.Var 0) (Term.Typ (Term.Lab "Q1"))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Var 1)) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.Var 1) (Term.Var 0)))))),
    false⟩

def «baseVersion.List» : Def :=
  ⟨"List",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.Typ (Term.Var 1)))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Nil", "Con"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.arms") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «baseVersion.List.append» : Def :=
  ⟨"List.append",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 1)) (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 2)) (Term.Var 1)) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 3)) (Term.Var 2)))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Var 4)) (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))))) Term.Efq))))),
    false⟩

def «baseVersion.List.arms» : Def :=
  ⟨"List.arms",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.Enu ["Nil", "Con"]) (Term.Typ (Term.Var 2))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Nil" (Term.Enu ["()"]) (Term.Mat "Con" (Term.Sig Quan.Q1 (Term.Var 0) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 2)) (Term.Var 1)) (Term.Enu ["()"]))) Term.Efq)))),
    false⟩

def «baseVersion.List.drop» : Def :=
  ⟨"List.drop",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 1)) (Term.Var 0)) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 3)) (Term.Var 2)))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.drop") (Term.Var 6)) (Term.Var 5)) (Term.Var 0)) (Term.Var 1))) Term.Efq))) Term.Efq))) (Term.Var 0)) (Term.Var 1))) Term.Efq))))) Term.Efq))))),
    false⟩

def «baseVersion.List.get» : Def :=
  ⟨"List.get",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 1)) (Term.Var 0)) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Var 3)) (Term.Var 2)))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.get") (Term.Var 4)) (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))))) Term.Efq))))),
    false⟩

def «baseVersion.List.last» : Def :=
  ⟨"List.last",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 1)) (Term.Var 0)) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Var 2)) (Term.Var 1))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.last.go") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Var 1)) (Term.Lab "()"))) Term.Efq))))) Term.Efq))))),
    false⟩

def «baseVersion.List.last.go» : Def :=
  ⟨"List.last.go",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 1)) (Term.Var 0)) (Term.All Quan.Q1 (Term.Var 1) (Term.Var 2))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.last.go") (Term.Var 4)) (Term.Var 3)) (Term.Var 1)) (Term.Var 2))) Term.Efq))))) Term.Efq))))),
    false⟩

def «baseVersion.List.length» : Def :=
  ⟨"List.length",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 1)) (Term.Var 0)) (Term.Ref "Nat")))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.length") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))))) Term.Efq))))),
    false⟩

def «baseVersion.List.replicate» : Def :=
  ⟨"List.replicate",
    (Term.All Quan.Q0 (Term.Typ (Term.Lab "Q2")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Var 1) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Var 2))))),
    (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "List.replicate") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))) Term.Efq)))),
    false⟩

def «baseVersion.List.reverse» : Def :=
  ⟨"List.reverse",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 1)) (Term.Var 0)) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 2)) (Term.Var 1))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.reverse.go") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))))),
    false⟩

def «baseVersion.List.reverse.go» : Def :=
  ⟨"List.reverse.go",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 1)) (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 2)) (Term.Var 1)) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 3)) (Term.Var 2)))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.reverse.go") (Term.Var 4)) (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq))))) Term.Efq))))),
    false⟩

def «baseVersion.List.take» : Def :=
  ⟨"List.take",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 1)) (Term.Var 0)) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Var 3)) (Term.Var 2)))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.take") (Term.Var 4)) (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))) Term.Efq))) Term.Efq))))) Term.Efq))))),
    false⟩

def «baseVersion.Maybe» : Def :=
  ⟨"Maybe",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.Typ (Term.Var 1)))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["None", "Some"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.arms") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «baseVersion.Maybe.arms» : Def :=
  ⟨"Maybe.arms",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.Enu ["None", "Some"]) (Term.Typ (Term.Var 2))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "None" (Term.Enu ["()"]) (Term.Mat "Some" (Term.Sig Quan.Q1 (Term.Var 0) (Term.Enu ["()"])) Term.Efq)))),
    false⟩

def «baseVersion.Maybe.bind» : Def :=
  ⟨"Maybe.bind",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Var 2)) (Term.Var 1)) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Var 2) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Var 4)) (Term.Var 2))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Var 4)) (Term.Var 2))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Var 1))) Term.Efq))) Term.Efq)))))),
    false⟩

def «baseVersion.Maybe.default» : Def :=
  ⟨"Maybe.default",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Var 1)) (Term.Var 0)) (Term.All Quan.Q1 (Term.Var 1) (Term.Var 2))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 1)) Term.Efq))) Term.Efq))))),
    false⟩

def «baseVersion.Maybe.is__some» : Def :=
  ⟨"Maybe.is__some",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Var 1)) (Term.Var 0)) (Term.Ref "Bool")))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq))) Term.Efq))))),
    false⟩

def «baseVersion.Maybe.map» : Def :=
  ⟨"Maybe.map",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 0)) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Var 1) (Term.Var 1)) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Var 3)) (Term.Var 2)) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Var 4)) (Term.Var 2))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Var 1) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) Term.Efq))))))),
    false⟩

def «baseVersion.Nat» : Def :=
  ⟨"Nat",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Zero", "Succ"]) (Term.App Quan.Q1 (Term.Ref "Nat.arms") (Term.Var 0))),
    false⟩

def «baseVersion.Nat.add» : Def :=
  ⟨"Nat.add",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))) Term.Efq))),
    false⟩

def «baseVersion.Nat.arms» : Def :=
  ⟨"Nat.arms",
    (Term.All Quan.Q1 (Term.Enu ["Zero", "Succ"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Zero" (Term.Enu ["()"]) (Term.Mat "Succ" (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Enu ["()"])) Term.Efq)),
    false⟩

def «baseVersion.Nat.cmp» : Def :=
  ⟨"Nat.cmp",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Cmp"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()")) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "LT") (Term.Lab "()")) Term.Efq))) Term.Efq))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.cmp") (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «baseVersion.Nat.double» : Def :=
  ⟨"Nat.double",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Nat")),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.double") (Term.Var 0)) (Term.Lab "()"))) (Term.Lab "()"))) Term.Efq))) Term.Efq))),
    false⟩

def «baseVersion.Nat.is__eq» : Def :=
  ⟨"Nat.is__eq",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__eq") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «baseVersion.Nat.is__le» : Def :=
  ⟨"Nat.is__le",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__le") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «baseVersion.Nat.max» : Def :=
  ⟨"Nat.max",
    (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Var 0)) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Nat.max") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «baseVersion.Nat.mul» : Def :=
  ⟨"Nat.mul",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.Var 0)) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Nat.mul") (Term.Var 1)) (Term.Var 0)))) Term.Efq))) Term.Efq))),
    false⟩

def «baseVersion.Nat.sub» : Def :=
  ⟨"Nat.sub",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.sub") (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «baseVersion.Pair» : Def :=
  ⟨"Pair",
    (Term.All Quan.Q0 (Term.Typ (Term.Lab "Q1")) (Term.All Quan.Q0 (Term.Typ (Term.Lab "Q1")) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Var 1)) (Term.Lam Quan.Q0 (Term.Var 1))))),
    false⟩

def «baseVersion.Sigma» : Def :=
  ⟨"Sigma",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q0 (Term.All Quan.Q0 (Term.Var 0) (Term.Typ (Term.Var 2))) (Term.Typ (Term.Min (Term.Var 3) (Term.Var 2))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Tuple"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma.arms") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))))),
    false⟩

def «baseVersion.Sigma.arms» : Def :=
  ⟨"Sigma.arms",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q0 (Term.All Quan.Q0 (Term.Var 0) (Term.Typ (Term.Var 2))) (Term.All Quan.Q1 (Term.Enu ["Tuple"]) (Term.Typ (Term.Min (Term.Var 4) (Term.Var 3)))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Tuple" (Term.Sig Quan.Q1 (Term.Var 1) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.Var 1) (Term.Var 0)) (Term.Enu ["()"]))) Term.Efq))))),
    false⟩

def «baseVersion.U32» : Def :=
  ⟨"U32",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["U32"]) (Term.App Quan.Q1 (Term.Ref "U32.arms") (Term.Var 0))),
    false⟩

def «baseVersion.U32.add» : Def :=
  ⟨"U32.add",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "U32"))),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.add") (Form.nat 32)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) Term.Efq)) Term.Efq))) Term.Efq)),
    false⟩

def «baseVersion.U32.arms» : Def :=
  ⟨"U32.arms",
    (Term.All Quan.Q1 (Term.Enu ["U32"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "U32" (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 32)) (Term.Enu ["()"])) Term.Efq),
    false⟩

def «baseVersion.U32.cmp» : Def :=
  ⟨"U32.cmp",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Cmp"))),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.cmp") (Form.nat 32)) (Term.Var 1)) (Term.Var 0)) Term.Efq))) Term.Efq)) Term.Efq))) Term.Efq)),
    false⟩

def «baseVersion.U32.from__nat» : Def :=
  ⟨"U32.from__nat",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "U32")),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Ref "U32.lit0") Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "U32.inc") (Term.App Quan.Q1 (Term.Ref "U32.from__nat") (Term.Var 0))) Term.Efq))) Term.Efq))),
    false⟩

def «baseVersion.U32.inc» : Def :=
  ⟨"U32.inc",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "U32")),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.inc") (Form.nat 32)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) Term.Efq)),
    false⟩

def «baseVersion.U32.is__eq» : Def :=
  ⟨"U32.is__eq",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__eq") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «baseVersion.U32.is__ge» : Def :=
  ⟨"U32.is__ge",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__ge") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «baseVersion.U32.is__le» : Def :=
  ⟨"U32.is__le",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__le") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «baseVersion.U32.is__lt» : Def :=
  ⟨"U32.is__lt",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__lt") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «baseVersion.U32.lit0» : Def :=
  ⟨"U32.lit0",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 0) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit1» : Def :=
  ⟨"U32.lit1",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 1) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit101» : Def :=
  ⟨"U32.lit101",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 101) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit109» : Def :=
  ⟨"U32.lit109",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 109) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit110» : Def :=
  ⟨"U32.lit110",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 110) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit111» : Def :=
  ⟨"U32.lit111",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 111) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit116» : Def :=
  ⟨"U32.lit116",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 116) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit118» : Def :=
  ⟨"U32.lit118",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 118) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit126» : Def :=
  ⟨"U32.lit126",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 126) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit4294967295» : Def :=
  ⟨"U32.lit4294967295",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 4294967295) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit48» : Def :=
  ⟨"U32.lit48",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 48) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit57» : Def :=
  ⟨"U32.lit57",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 57) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit58» : Def :=
  ⟨"U32.lit58",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 58) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit61» : Def :=
  ⟨"U32.lit61",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 61) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit65» : Def :=
  ⟨"U32.lit65",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 65) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit66» : Def :=
  ⟨"U32.lit66",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 66) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit67» : Def :=
  ⟨"U32.lit67",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 67) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit67108863» : Def :=
  ⟨"U32.lit67108863",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 67108863) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit68» : Def :=
  ⟨"U32.lit68",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 68) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit69» : Def :=
  ⟨"U32.lit69",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 69) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit70» : Def :=
  ⟨"U32.lit70",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 70) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit71» : Def :=
  ⟨"U32.lit71",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 71) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit72» : Def :=
  ⟨"U32.lit72",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 72) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit76» : Def :=
  ⟨"U32.lit76",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 76) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit77» : Def :=
  ⟨"U32.lit77",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 77) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit78» : Def :=
  ⟨"U32.lit78",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 78) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit80» : Def :=
  ⟨"U32.lit80",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 80) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit82» : Def :=
  ⟨"U32.lit82",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 82) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit84» : Def :=
  ⟨"U32.lit84",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 84) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit85» : Def :=
  ⟨"U32.lit85",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 85) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit87» : Def :=
  ⟨"U32.lit87",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 87) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit88» : Def :=
  ⟨"U32.lit88",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 88) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit97» : Def :=
  ⟨"U32.lit97",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 97) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.lit99» : Def :=
  ⟨"U32.lit99",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 99) (Term.Lab "()"))),
    false⟩

def «baseVersion.U32.max» : Def :=
  ⟨"U32.max",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "U32"))),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Bool.pick") (Term.Ref "U32")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__lt") (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) Term.Efq))) Term.Efq)) Term.Efq))) Term.Efq)),
    false⟩

def «baseVersion.U32.shl» : Def :=
  ⟨"U32.shl",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "U32")),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.shl") (Form.nat 32)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) Term.Efq)),
    false⟩

def «baseVersion.U32.shln» : Def :=
  ⟨"U32.shln",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "U32"))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Var 0) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "U32.shl") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.shln") (Term.Var 1)) (Term.Var 0))) Term.Efq))) Term.Efq)))),
    false⟩

def «baseVersion.U32.shr» : Def :=
  ⟨"U32.shr",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "U32")),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.shr") (Form.nat 32)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) Term.Efq)),
    false⟩

def «baseVersion.U32.shrn» : Def :=
  ⟨"U32.shrn",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "U32"))),
    (Term.Lam Quan.Q2 (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Var 0) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "U32.shr") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.shrn") (Term.Var 1)) (Term.Var 0))) Term.Efq))) Term.Efq)))),
    false⟩

def «baseVersion.U32.to__nat» : Def :=
  ⟨"U32.to__nat",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.Ref "Nat")),
    (Term.Prj (Term.Mat "U32" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.to__nat") (Form.nat 32)) (Term.Var 0)) Term.Efq))) Term.Efq)),
    false⟩

def «baseVersion.Unit» : Def :=
  ⟨"Unit",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Unit"]) (Term.App Quan.Q1 (Term.Ref "Unit.arms") (Term.Var 0))),
    false⟩

def «baseVersion.Unit.arms» : Def :=
  ⟨"Unit.arms",
    (Term.All Quan.Q1 (Term.Enu ["Unit"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Unit" (Term.Enu ["()"]) Term.Efq),
    false⟩

def «baseVersion.Word» : Def :=
  ⟨"Word",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Typ (Term.Lab "Q2"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Ref "Word.Nil") Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q0 (Term.Ref "Word.Con") (Term.Var 0)) Term.Efq))) Term.Efq))),
    false⟩

def «baseVersion.Word.Con» : Def :=
  ⟨"Word.Con",
    (Term.All Quan.Q0 (Term.Ref "Nat") (Term.Typ (Term.Lab "Q2"))),
    (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["WCon"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Word.Con.arms") (Term.Var 1)) (Term.Var 0)))),
    false⟩

def «baseVersion.Word.Con.arms» : Def :=
  ⟨"Word.Con.arms",
    (Term.All Quan.Q0 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Enu ["WCon"]) (Term.Typ (Term.Lab "Q2")))),
    (Term.Lam Quan.Q0 (Term.Mat "WCon" (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.Enu ["()"]))) Term.Efq)),
    false⟩

def «baseVersion.Word.Nil» : Def :=
  ⟨"Word.Nil",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["WNil"]) (Term.App Quan.Q1 (Term.Ref "Word.Nil.arms") (Term.Var 0))),
    false⟩

def «baseVersion.Word.Nil.arms» : Def :=
  ⟨"Word.Nil.arms",
    (Term.All Quan.Q1 (Term.Enu ["WNil"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "WNil" (Term.Enu ["()"]) Term.Efq),
    false⟩

def «baseVersion.Word.adc.group» : Def :=
  ⟨"Word.adc.group",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Sig Quan.Q1 (Term.Enu ["Word.adc", "Word.adc.con"]) (Term.App Quan.Q1 (Term.Mat "Word.adc" (Term.Enu ["()"]) (Term.Mat "Word.adc.con" (Term.Sig Quan.Q1 (Term.Sig Quan.Q1 (Term.Enu ["Word.adc"]) (Term.Enu ["()"])) (Term.Enu ["()"])) Term.Efq)) (Term.Var 0))) (Term.App Quan.Q1 (Term.Prj (Term.Mat "Word.adc" (Term.Mat "()" (Term.All Quan.Q1 (Term.Ref "Bool") (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 5))) Term.Efq) (Term.Mat "Word.adc.con" (Term.Prj (Term.Prj (Term.Mat "Word.adc" (Term.Mat "()" (Term.Mat "()" (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Pair") (Term.Ref "Bool")) (Term.Ref "Bool")) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()"))))) Term.Efq) Term.Efq) Term.Efq))) Term.Efq))) (Term.Var 0))))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Prj (Term.Mat "Word.adc" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()")))))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Ann (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.adc.group") (Term.Var 5)) (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Word.adc.con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Word.adc") (Term.Lab "()")) (Term.Lab "()")))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Bool.full__add") (Term.Var 4)) (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()")))))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Ann (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.adc.group") (Term.Var 5)) (Term.Var 3)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Word.adc.con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Word.adc") (Term.Lab "()")) (Term.Lab "()")))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Bool.full__add") (Term.Var 4)) (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.Var 2))) (Term.Var 0))) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Lab "()")))))) Term.Efq) Term.Efq))) Term.Efq))))) Term.Efq)) Term.Efq))))) Term.Efq)) Term.Efq))) Term.Efq))) (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))))) Term.Efq) (Term.Mat "Word.adc.con" (Term.Prj (Term.Prj (Term.Mat "Word.adc" (Term.Mat "()" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Prj (Term.Mat "Tuple" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Ann (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.adc.group") (Term.Var 6)) (Term.Var 5)) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Word.adc") (Term.Lab "()"))) (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 6))) (Term.Lab "()")))) Term.Efq))))) Term.Efq)) (Term.Var 0))))))) Term.Efq) Term.Efq) Term.Efq))) Term.Efq))) (Term.Var 0)) (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1))))))),
    false⟩

def «baseVersion.Word.add» : Def :=
  ⟨"Word.add",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 2))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Ann (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.adc.group") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "Word.adc") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 2)))))),
    false⟩

def «baseVersion.Word.cmp» : Def :=
  ⟨"Word.cmp",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.Ref "Cmp")))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "EQ") (Term.Lab "()")))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.cmp.fin") (Term.Var 3)) (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.cmp") (Term.Var 4)) (Term.Var 2)) (Term.Var 0))) Term.Efq))))) Term.Efq)) Term.Efq))))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «baseVersion.Word.cmp.fin» : Def :=
  ⟨"Word.cmp.fin",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Cmp") (Term.Ref "Cmp")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "LT" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "LT") (Term.Lab "()")) Term.Efq) (Term.Mat "EQ" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.cmp") (Term.Var 1)) (Term.Var 0)) Term.Efq) (Term.Mat "GT" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "GT") (Term.Lab "()")) Term.Efq) Term.Efq)))))),
    false⟩

def «baseVersion.Word.inc» : Def :=
  ⟨"Word.inc",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) Term.Efq))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.inc") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))) Term.Efq) Term.Efq)))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «baseVersion.Word.shl» : Def :=
  ⟨"Word.shl",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.shl.put") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «baseVersion.Word.shl.put» : Def :=
  ⟨"Word.shl.put",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 2))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()")))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.shl.put") (Term.Var 3)) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «baseVersion.Word.shr» : Def :=
  ⟨"Word.shr",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.shr.pad") (Term.Var 2)) (Term.Var 0)) Term.Efq))))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «baseVersion.Word.shr.pad» : Def :=
  ⟨"Word.shr.pad",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.shr.pad") (Term.Var 2)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «baseVersion.Word.to__nat» : Def :=
  ⟨"Word.to__nat",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Prj (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Nat.double") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.to__nat") (Term.Var 1)) (Term.Var 0))) Term.Efq))) Term.Efq) (Term.Mat "True" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.double") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.to__nat") (Term.Var 1)) (Term.Var 0))) (Term.Lab "()"))) Term.Efq))) Term.Efq) Term.Efq)))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «baseVersion.Word.zero» : Def :=
  ⟨"Word.zero",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()")) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.zero") (Term.Var 0)) (Term.Lab "()")))) Term.Efq))) Term.Efq))),
    false⟩

def baseVersion : List Def :=
  [«baseVersion.Bool»,
   «baseVersion.Bool.and»,
   «baseVersion.Bool.arms»,
   «baseVersion.Bool.cmp»,
   «baseVersion.Bool.full__add»,
   «baseVersion.Bool.not»,
   «baseVersion.Bool.or»,
   «baseVersion.Bool.pick»,
   «baseVersion.Bool.xor»,
   «baseVersion.Cmp»,
   «baseVersion.Cmp.arms»,
   «baseVersion.Cmp.is__eq»,
   «baseVersion.Cmp.is__ge»,
   «baseVersion.Cmp.is__le»,
   «baseVersion.Cmp.is__lt»,
   «baseVersion.Either»,
   «baseVersion.Either.arms»,
   «baseVersion.Empty»,
   «baseVersion.Empty.arms»,
   «baseVersion.Exists»,
   «baseVersion.List»,
   «baseVersion.List.append»,
   «baseVersion.List.arms»,
   «baseVersion.List.drop»,
   «baseVersion.List.get»,
   «baseVersion.List.last»,
   «baseVersion.List.last.go»,
   «baseVersion.List.length»,
   «baseVersion.List.replicate»,
   «baseVersion.List.reverse»,
   «baseVersion.List.reverse.go»,
   «baseVersion.List.take»,
   «baseVersion.Maybe»,
   «baseVersion.Maybe.arms»,
   «baseVersion.Maybe.bind»,
   «baseVersion.Maybe.default»,
   «baseVersion.Maybe.is__some»,
   «baseVersion.Maybe.map»,
   «baseVersion.Nat»,
   «baseVersion.Nat.add»,
   «baseVersion.Nat.arms»,
   «baseVersion.Nat.cmp»,
   «baseVersion.Nat.double»,
   «baseVersion.Nat.is__eq»,
   «baseVersion.Nat.is__le»,
   «baseVersion.Nat.max»,
   «baseVersion.Nat.mul»,
   «baseVersion.Nat.sub»,
   «baseVersion.Pair»,
   «baseVersion.Sigma»,
   «baseVersion.Sigma.arms»,
   «baseVersion.U32»,
   «baseVersion.U32.add»,
   «baseVersion.U32.arms»,
   «baseVersion.U32.cmp»,
   «baseVersion.U32.from__nat»,
   «baseVersion.U32.inc»,
   «baseVersion.U32.is__eq»,
   «baseVersion.U32.is__ge»,
   «baseVersion.U32.is__le»,
   «baseVersion.U32.is__lt»,
   «baseVersion.U32.lit0»,
   «baseVersion.U32.lit1»,
   «baseVersion.U32.lit101»,
   «baseVersion.U32.lit109»,
   «baseVersion.U32.lit110»,
   «baseVersion.U32.lit111»,
   «baseVersion.U32.lit116»,
   «baseVersion.U32.lit118»,
   «baseVersion.U32.lit126»,
   «baseVersion.U32.lit4294967295»,
   «baseVersion.U32.lit48»,
   «baseVersion.U32.lit57»,
   «baseVersion.U32.lit58»,
   «baseVersion.U32.lit61»,
   «baseVersion.U32.lit65»,
   «baseVersion.U32.lit66»,
   «baseVersion.U32.lit67»,
   «baseVersion.U32.lit67108863»,
   «baseVersion.U32.lit68»,
   «baseVersion.U32.lit69»,
   «baseVersion.U32.lit70»,
   «baseVersion.U32.lit71»,
   «baseVersion.U32.lit72»,
   «baseVersion.U32.lit76»,
   «baseVersion.U32.lit77»,
   «baseVersion.U32.lit78»,
   «baseVersion.U32.lit80»,
   «baseVersion.U32.lit82»,
   «baseVersion.U32.lit84»,
   «baseVersion.U32.lit85»,
   «baseVersion.U32.lit87»,
   «baseVersion.U32.lit88»,
   «baseVersion.U32.lit97»,
   «baseVersion.U32.lit99»,
   «baseVersion.U32.max»,
   «baseVersion.U32.shl»,
   «baseVersion.U32.shln»,
   «baseVersion.U32.shr»,
   «baseVersion.U32.shrn»,
   «baseVersion.U32.to__nat»,
   «baseVersion.Unit»,
   «baseVersion.Unit.arms»,
   «baseVersion.Word»,
   «baseVersion.Word.Con»,
   «baseVersion.Word.Con.arms»,
   «baseVersion.Word.Nil»,
   «baseVersion.Word.Nil.arms»,
   «baseVersion.Word.adc.group»,
   «baseVersion.Word.add»,
   «baseVersion.Word.cmp»,
   «baseVersion.Word.cmp.fin»,
   «baseVersion.Word.inc»,
   «baseVersion.Word.shl»,
   «baseVersion.Word.shl.put»,
   «baseVersion.Word.shr»,
   «baseVersion.Word.shr.pad»,
   «baseVersion.Word.to__nat»,
   «baseVersion.Word.zero»]
