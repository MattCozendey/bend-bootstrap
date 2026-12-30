import Shared.DataForm

-- Made by src/Shared/scripts/Defs.lean from the `bend -o` output of src/main.bend.
-- Do not edit it.

open Quan Term

set_option maxRecDepth 100000

def «programVersion.Program.bit» : Def :=
  ⟨"Program.bit",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Term")),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.ctor") (Term.Ref "Program.name.true")) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.ctor") (Term.Ref "Program.name.false")) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «programVersion.Program.bytes» : Def :=
  ⟨"Program.bytes",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Term")),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.ctor") (Term.Ref "Program.name.nil")) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.ctor") (Term.Ref "Program.name.con")) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.word") (Form.nat 8)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.bytes") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()"))))) Term.Efq))))) Term.Efq))),
    false⟩

def «programVersion.Program.ctor» : Def :=
  ⟨"Program.ctor",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.Ref "Term"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Quan.Q1") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.fields") (Term.Var 0)) (Term.Lab "()"))))))),
    false⟩

def «programVersion.Program.fields» : Def :=
  ⟨"Program.fields",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Term")) (Term.Ref "Term")),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Term.Lab") (Term.Tup Quan.Q1 (Term.Ref "Program.name.unit") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Term.Tup") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Quan.Q1") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.fields") (Term.Var 0)) (Term.Lab "()"))))) Term.Efq))))) Term.Efq))),
    false⟩

def «programVersion.Program.name.con» : Def :=
  ⟨"Program.name.con",
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit67")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit111")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit110")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))),
    false⟩

def «programVersion.Program.name.false» : Def :=
  ⟨"Program.name.false",
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit70")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit97")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit108")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit115")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit101")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))),
    false⟩

def «programVersion.Program.name.main» : Def :=
  ⟨"Program.name.main",
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit109")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit97")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit105")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit110")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))),
    false⟩

def «programVersion.Program.name.nil» : Def :=
  ⟨"Program.name.nil",
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit78")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit105")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit108")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))),
    false⟩

def «programVersion.Program.name.true» : Def :=
  ⟨"Program.name.true",
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit84")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit114")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit117")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit101")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))),
    false⟩

def «programVersion.Program.name.unit» : Def :=
  ⟨"Program.name.unit",
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit40")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit41")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))),
    false⟩

def «programVersion.Program.name.wcon» : Def :=
  ⟨"Program.name.wcon",
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit87")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit67")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit111")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit110")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))),
    false⟩

def «programVersion.Program.name.wnil» : Def :=
  ⟨"Program.name.wnil",
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit87")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit78")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit105")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Byte.from__u32") (Term.Ref "U32.lit108")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))) (Term.Lab "()")))),
    false⟩

def «programVersion.Program.result» : Def :=
  ⟨"Program.result",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Def")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Term")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))),
    (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.result.if") (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Eval.vals") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))) (Term.Var 0)) Term.Efq))) Term.Efq)))),
    false⟩

def «programVersion.Program.result.if» : Def :=
  ⟨"Program.result.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.unbytes") (Term.Var 0))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «programVersion.Program.start» : Def :=
  ⟨"Program.start",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Term")),
    (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.App") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Quan.Q1") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Term.Ref") (Term.Tup Quan.Q1 (Term.Ref "Program.name.main") (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.bytes") (Term.Var 0)) (Term.Lab "()")))))),
    false⟩

def «programVersion.Program.unbit» : Def :=
  ⟨"Program.unbit",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Bool"))),
    (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.unbit.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 0)) (Term.Ref "Program.name.true"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 0)) (Term.Ref "Program.name.false")))),
    false⟩

def «programVersion.Program.unbit.if» : Def :=
  ⟨"Program.unbit.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Bool")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))),
    false⟩

def «programVersion.Program.unbytes» : Def :=
  ⟨"Program.unbytes",
    (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Prj (Term.Mat "Term.Tup" (Term.Prj (Term.Prj (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Program.unbytes.nil") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 1)) (Term.Ref "Program.name.nil"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 0)) (Term.Ref "Program.name.unit")))) Term.Efq) Term.Efq))) (Term.Mat "Term.Tup" (Term.Prj (Term.Prj (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Term.Tup" (Term.Prj (Term.Prj (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.unbytes.con") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 3)) (Term.Ref "Program.name.con"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 0)) (Term.Ref "Program.name.unit")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.unword") (Form.nat 8)) (Term.Var 2))) (Term.App Quan.Q1 (Term.Ref "Program.unbytes") (Term.Var 1))) Term.Efq) Term.Efq) Term.Efq) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq))))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))),
    false⟩

def «programVersion.Program.unbytes.con» : Def :=
  ⟨"Program.unbytes.con",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))))),
    false⟩

def «programVersion.Program.unbytes.nil» : Def :=
  ⟨"Program.unbytes.nil",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «programVersion.Program.unword» : Def :=
  ⟨"Program.unword",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Term") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Prj (Term.Mat "Term.Tup" (Term.Prj (Term.Prj (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Program.unword.nil") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 1)) (Term.Ref "Program.name.wnil"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 0)) (Term.Ref "Program.name.unit")))) Term.Efq) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Term.Tup" (Term.Prj (Term.Prj (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Term.Tup" (Term.Prj (Term.Prj (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Term.Tup" (Term.Prj (Term.Prj (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Prj (Term.Prj (Term.Mat "Term.Tup" (Term.Prj (Term.Prj (Term.Mat "Quan.Q1" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Term.Lab" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Program.unword.con") (Term.Var 5)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 4)) (Term.Ref "Program.name.wcon"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 2)) (Term.Ref "Program.name.unit")))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Name.is__eq") (Term.Var 0)) (Term.Ref "Program.name.unit")))) (Term.App Quan.Q2 (Term.Ref "Program.unbit") (Term.Var 3))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.unword") (Term.Var 5)) (Term.Var 1))) Term.Efq) Term.Efq) Term.Efq) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))) Term.Efq) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq))) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq))) Term.Efq)))))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq))) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq)))))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))) Term.Efq))) Term.Efq))),
    false⟩

def «programVersion.Program.unword.con» : Def :=
  ⟨"Program.unword.con",
    (Term.All Quan.Q0 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 2))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))))))),
    (Term.Lam Quan.Q0 (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()"))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()"))))))))),
    false⟩

def «programVersion.Program.unword.nil» : Def :=
  ⟨"Program.unword.nil",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "WNil") (Term.Lab "()")) (Term.Lab "()"))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "None") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «programVersion.Program.word» : Def :=
  ⟨"Program.word",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 0)) (Term.Ref "Term"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.ctor") (Term.Ref "Program.name.wnil")) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.ctor") (Term.Ref "Program.name.wcon")) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.bit") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.word") (Term.Var 2)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()"))))) Term.Efq))))) Term.Efq)) Term.Efq))) Term.Efq))),
    false⟩

def «programVersion.U32.lit101» : Def :=
  ⟨"U32.lit101",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 101) (Term.Lab "()"))),
    false⟩

def «programVersion.U32.lit105» : Def :=
  ⟨"U32.lit105",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 105) (Term.Lab "()"))),
    false⟩

def «programVersion.U32.lit108» : Def :=
  ⟨"U32.lit108",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 108) (Term.Lab "()"))),
    false⟩

def «programVersion.U32.lit109» : Def :=
  ⟨"U32.lit109",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 109) (Term.Lab "()"))),
    false⟩

def «programVersion.U32.lit110» : Def :=
  ⟨"U32.lit110",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 110) (Term.Lab "()"))),
    false⟩

def «programVersion.U32.lit111» : Def :=
  ⟨"U32.lit111",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 111) (Term.Lab "()"))),
    false⟩

def «programVersion.U32.lit114» : Def :=
  ⟨"U32.lit114",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 114) (Term.Lab "()"))),
    false⟩

def «programVersion.U32.lit115» : Def :=
  ⟨"U32.lit115",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 115) (Term.Lab "()"))),
    false⟩

def «programVersion.U32.lit117» : Def :=
  ⟨"U32.lit117",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 117) (Term.Lab "()"))),
    false⟩

def «programVersion.U32.lit40» : Def :=
  ⟨"U32.lit40",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 40) (Term.Lab "()"))),
    false⟩

def «programVersion.U32.lit41» : Def :=
  ⟨"U32.lit41",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 41) (Term.Lab "()"))),
    false⟩

def «programVersion.U32.lit67» : Def :=
  ⟨"U32.lit67",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 67) (Term.Lab "()"))),
    false⟩

def «programVersion.U32.lit70» : Def :=
  ⟨"U32.lit70",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 70) (Term.Lab "()"))),
    false⟩

def «programVersion.U32.lit78» : Def :=
  ⟨"U32.lit78",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 78) (Term.Lab "()"))),
    false⟩

def «programVersion.U32.lit84» : Def :=
  ⟨"U32.lit84",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 84) (Term.Lab "()"))),
    false⟩

def «programVersion.U32.lit87» : Def :=
  ⟨"U32.lit87",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 87) (Term.Lab "()"))),
    false⟩

def «programVersion.U32.lit97» : Def :=
  ⟨"U32.lit97",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 97) (Term.Lab "()"))),
    false⟩

def programVersion : List Def :=
  [«programVersion.Program.bit»,
   «programVersion.Program.bytes»,
   «programVersion.Program.ctor»,
   «programVersion.Program.fields»,
   «programVersion.Program.name.con»,
   «programVersion.Program.name.false»,
   «programVersion.Program.name.main»,
   «programVersion.Program.name.nil»,
   «programVersion.Program.name.true»,
   «programVersion.Program.name.unit»,
   «programVersion.Program.name.wcon»,
   «programVersion.Program.name.wnil»,
   «programVersion.Program.result»,
   «programVersion.Program.result.if»,
   «programVersion.Program.start»,
   «programVersion.Program.unbit»,
   «programVersion.Program.unbit.if»,
   «programVersion.Program.unbytes»,
   «programVersion.Program.unbytes.con»,
   «programVersion.Program.unbytes.nil»,
   «programVersion.Program.unword»,
   «programVersion.Program.unword.con»,
   «programVersion.Program.unword.nil»,
   «programVersion.Program.word»,
   «programVersion.U32.lit101»,
   «programVersion.U32.lit105»,
   «programVersion.U32.lit108»,
   «programVersion.U32.lit109»,
   «programVersion.U32.lit110»,
   «programVersion.U32.lit111»,
   «programVersion.U32.lit114»,
   «programVersion.U32.lit115»,
   «programVersion.U32.lit117»,
   «programVersion.U32.lit40»,
   «programVersion.U32.lit41»,
   «programVersion.U32.lit67»,
   «programVersion.U32.lit70»,
   «programVersion.U32.lit78»,
   «programVersion.U32.lit84»,
   «programVersion.U32.lit87»,
   «programVersion.U32.lit97»]
