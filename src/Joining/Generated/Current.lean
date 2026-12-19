import Shared.DataForm

-- Made by src/Shared/scripts/Defs.lean from the `bend -o` output of src/main.bend.
-- Do not edit it.

open Quan Term

set_option maxRecDepth 100000

def «currentVersion.Compiler_2f_impl_3a_Compiler.compile» : Def :=
  ⟨"Compiler_2f_impl_3a_Compiler.compile",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_impl_3a_Compiler.fueled") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_impl_3a_Compiler.budget") (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Img.small") (Term.Var 0)) (Term.Ref "U32.lit0"))) (Term.App Quan.Q1 (Term.Ref "Book.read") (Term.Var 0)))),
    false⟩

def currentVersion : List Def :=
  [«currentVersion.Compiler_2f_impl_3a_Compiler.compile»]
