import Shared.DataForm

-- Made by src/Shared/scripts/Defs.lean from the `bend -o` output of src/main.bend (src/Joining/generate.ts).
-- Do not edit it.

open Quan Term

set_option maxRecDepth 100000

def «compileVersion.Compiler_2f_impl_3a_Compiler.compile» : Def :=
  ⟨"Compiler_2f_impl_3a_Compiler.compile",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Bytes.build") (Term.Ref "Compiler_2f_impl_3a_Compiler.fuel")) (Term.Var 0))),
    false⟩

def «compileVersion.Compiler_2f_impl_3a_Compiler.fuel» : String × Term :=
  ("Compiler_2f_impl_3a_Compiler.fuel",
    (Term.Ref "Nat"))

def compileVersion : List Def :=
  [«compileVersion.Compiler_2f_impl_3a_Compiler.compile»]
