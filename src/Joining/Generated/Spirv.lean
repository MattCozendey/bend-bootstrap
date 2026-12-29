import Shared.DataForm

-- Made by src/Shared/scripts/Defs.lean from the `bend -o` output of src/main.bend (src/Joining/generate.ts).
-- Do not edit it.

open Quan Term

set_option maxRecDepth 100000

def «spirvVersion.Compiler_2f_Spirv_2f_spec_3a_Outcome.is__limit» : Def :=
  ⟨"Compiler_2f_Spirv_2f_spec_3a_Outcome.is__limit",
    (Term.All Quan.Q1 (Term.Ref "Shared_2f_outcome_3a_Outcome") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Shared_2f_outcome_3a_Outcome.out__of__memory" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Mat "Shared_2f_outcome_3a_Outcome.refused" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))))))),
    false⟩

def «spirvVersion.Compiler_2f_Spirv_2f_spec_3a_Right» : Def :=
  ⟨"Compiler_2f_Spirv_2f_spec_3a_Right",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Session_2f_target_3a_Right") (Term.Ref "Spirv_2f_impl_3a_Spirv.Driver")) (Term.Ref "Compiler_2f_Spirv_2f_spec_3a_Size")) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Spirv_2f_spec_3a_Size.of") (Term.Var 0)))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Spirv_2f_impl_3a_Spirv.Driver.is__open") (Term.Var 0)))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Spirv_2f_spec_3a_Outcome.is__limit") (Term.Var 0)))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Spirv_2f_spec_3a_Size.is__enough") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Spirv_2f_impl_3a_Spirv.run") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))))) (Term.Var 1)) (Term.Var 0)))),
    false⟩

def «spirvVersion.Compiler_2f_Spirv_2f_spec_3a_Size» : Def :=
  ⟨"Compiler_2f_Spirv_2f_spec_3a_Size",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Compiler_2f_Spirv_2f_spec_3a_Size"]) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Spirv_2f_spec_3a_Size.arms") (Term.Var 0))),
    false⟩

def «spirvVersion.Compiler_2f_Spirv_2f_spec_3a_Size.arms» : Def :=
  ⟨"Compiler_2f_Spirv_2f_spec_3a_Size.arms",
    (Term.All Quan.Q1 (Term.Enu ["Compiler_2f_Spirv_2f_spec_3a_Size"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Compiler_2f_Spirv_2f_spec_3a_Size" (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 64)) (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 16)) (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «spirvVersion.Compiler_2f_Spirv_2f_spec_3a_Size.is__enough» : Def :=
  ⟨"Compiler_2f_Spirv_2f_spec_3a_Size.is__enough",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Spirv_2f_spec_3a_Size") (Term.Ref "Bool")))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Compiler_2f_Spirv_2f_spec_3a_Size" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__le") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Spirv_2f_spec_3a_Spirv.need") (Term.Var 5)) (Term.Var 4)) (Term.Var 3)) (Term.Var 2))) (Term.App Quan.Q1 (Term.Ref "Spirv_2f_impl_3a_Spirv.memory") (Term.Var 1))) Term.Efq))))) Term.Efq)))))),
    false⟩

def «spirvVersion.Compiler_2f_Spirv_2f_spec_3a_Size.of» : Def :=
  ⟨"Compiler_2f_Spirv_2f_spec_3a_Size.of",
    (Term.All Quan.Q1 (Term.Ref "Spirv_2f_impl_3a_Spirv.Driver") (Term.Ref "Compiler_2f_Spirv_2f_spec_3a_Size")),
    (Term.Prj (Term.Mat "Spirv_2f_impl_3a_Spirv.Driver" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Spirv_2f_spec_3a_Size") (Term.Tup Quan.Q1 (Term.Var 5) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))) Term.Efq))))))))))))) Term.Efq)),
    false⟩

def «spirvVersion.Compiler_2f_Spirv_2f_spec_3a_Spirv.need» : Def :=
  ⟨"Compiler_2f_Spirv_2f_spec_3a_Spirv.need",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.Ref "Nat"))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Session_2f_impl_3a_Session.need") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Nat.mul") (Form.nat 960)) (Term.App Quan.Q1 (Term.Ref "Program_2f_impl_3a_Program.size") (Term.Var 3)))))))),
    false⟩

def «spirvVersion.Nat.min» : Def :=
  ⟨"Nat.min",
    (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Nat"))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Succ") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Nat.min") (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))) Term.Efq))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «spirvVersion.Spirv_2f_impl_3a_Spirv.Driver» : Def :=
  ⟨"Spirv_2f_impl_3a_Spirv.Driver",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Spirv_2f_impl_3a_Spirv.Driver"]) (Term.App Quan.Q1 (Term.Ref "Spirv_2f_impl_3a_Spirv.Driver.arms") (Term.Var 0))),
    false⟩

def «spirvVersion.Spirv_2f_impl_3a_Spirv.Driver.arms» : Def :=
  ⟨"Spirv_2f_impl_3a_Spirv.Driver.arms",
    (Term.All Quan.Q1 (Term.Enu ["Spirv_2f_impl_3a_Spirv.Driver"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Spirv_2f_impl_3a_Spirv.Driver" (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 64)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat"))) (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 16)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.Enu ["()"]))))))) Term.Efq),
    false⟩

def «spirvVersion.Spirv_2f_impl_3a_Spirv.Driver.is__open» : Def :=
  ⟨"Spirv_2f_impl_3a_Spirv.Driver.is__open",
    (Term.All Quan.Q1 (Term.Ref "Spirv_2f_impl_3a_Spirv.Driver") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Spirv_2f_impl_3a_Spirv.Driver" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.Var 3)) (Term.App Quan.Q1 (Term.Ref "Spirv_2f_impl_3a_Spirv.grants") (Term.Var 4))) Term.Efq))))))))))))) Term.Efq)),
    false⟩

def «spirvVersion.Spirv_2f_impl_3a_Spirv.grants» : Def :=
  ⟨"Spirv_2f_impl_3a_Spirv.grants",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Nat"))) (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "None" (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq))) Term.Efq) (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Spirv_2f_impl_3a_Spirv.grants") (Term.Var 0)) Term.Efq))) Term.Efq))) Term.Efq)))) Term.Efq))),
    false⟩

def «spirvVersion.Spirv_2f_impl_3a_Spirv.memory» : Def :=
  ⟨"Spirv_2f_impl_3a_Spirv.memory",
    (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 64)) (Term.Ref "Nat")),
    (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Nat.mul") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Nat.mul") (Form.nat 16)) (Form.nat 4096))) (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()")))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Nat.min") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.to__nat") (Form.nat 64)) (Term.Var 0))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Nat.mul") (Form.nat 15)) (Form.nat 4096))) (Form.nat 4095))))),
    false⟩

def «spirvVersion.Compiler_2f_Spirv_2f_spec_3a_right» : String × Term :=
  ("Compiler_2f_Spirv_2f_spec_3a_right",
    (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Spirv_2f_spec_3a_Right") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Spirv_2f_Build_2f_impl_3a_Bytes.build") (Term.Var 1)) (Term.Var 0))) (Term.Var 0)))))

def spirvVersion : List Def :=
  [«spirvVersion.Compiler_2f_Spirv_2f_spec_3a_Outcome.is__limit»,
   «spirvVersion.Compiler_2f_Spirv_2f_spec_3a_Right»,
   «spirvVersion.Compiler_2f_Spirv_2f_spec_3a_Size»,
   «spirvVersion.Compiler_2f_Spirv_2f_spec_3a_Size.arms»,
   «spirvVersion.Compiler_2f_Spirv_2f_spec_3a_Size.is__enough»,
   «spirvVersion.Compiler_2f_Spirv_2f_spec_3a_Size.of»,
   «spirvVersion.Compiler_2f_Spirv_2f_spec_3a_Spirv.need»,
   «spirvVersion.Nat.min»,
   «spirvVersion.Spirv_2f_impl_3a_Spirv.Driver»,
   «spirvVersion.Spirv_2f_impl_3a_Spirv.Driver.arms»,
   «spirvVersion.Spirv_2f_impl_3a_Spirv.Driver.is__open»,
   «spirvVersion.Spirv_2f_impl_3a_Spirv.grants»,
   «spirvVersion.Spirv_2f_impl_3a_Spirv.memory»]
