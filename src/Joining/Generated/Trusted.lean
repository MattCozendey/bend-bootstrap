import Shared.DataForm

-- Made by src/Shared/scripts/Defs.lean from the `bend -o` output of src/main.bend (src/Joining/generate.ts).
-- Do not edit it.

open Quan Term

set_option maxRecDepth 100000

def «trustedVersion.Either» : Def :=
  ⟨"Either",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.Typ (Term.Min (Term.Var 3) (Term.Var 2))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Inl", "Inr"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Either.arms") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))))),
    false⟩

def «trustedVersion.Either.arms» : Def :=
  ⟨"Either.arms",
    (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Enu ["Q0", "Q1", "Q2"]) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q0 (Term.Typ (Term.Var 1)) (Term.All Quan.Q1 (Term.Enu ["Inl", "Inr"]) (Term.Typ (Term.Min (Term.Var 4) (Term.Var 3)))))))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.Mat "Inl" (Term.Sig Quan.Q1 (Term.Var 1) (Term.Enu ["()"])) (Term.Mat "Inr" (Term.Sig Quan.Q1 (Term.Var 0) (Term.Enu ["()"])) Term.Efq)))))),
    false⟩

def «trustedVersion.Empty» : Def :=
  ⟨"Empty",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu []) (Term.App Quan.Q1 (Term.Ref "Empty.arms") (Term.Var 0))),
    false⟩

def «trustedVersion.Nat.is__le» : Def :=
  ⟨"Nat.is__le",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.Ref "Bool"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Cmp.is__le") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.cmp") (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «trustedVersion.Or» : Def :=
  ⟨"Or",
    (Term.All Quan.Q0 (Term.Typ (Term.Lab "Q1")) (Term.All Quan.Q0 (Term.Typ (Term.Lab "Q1")) (Term.Typ (Term.Lab "Q1")))),
    (Term.Lam Quan.Q0 (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Either") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Var 1)) (Term.Var 0)))),
    false⟩

def «trustedVersion.Program.frames» : Def :=
  ⟨"Program.frames",
    (Term.Ref "Nat"),
    (Form.nat 16),
    false⟩

def «trustedVersion.Wasm.Engine» : Def :=
  ⟨"Wasm.Engine",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Wasm.Engine"]) (Term.App Quan.Q1 (Term.Ref "Wasm.Engine.arms") (Term.Var 0))),
    false⟩

def «trustedVersion.Wasm.Engine.arms» : Def :=
  ⟨"Wasm.Engine.arms",
    (Term.All Quan.Q1 (Term.Enu ["Wasm.Engine"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Wasm.Engine" (Term.Sig Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 64)) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Sig Quan.Q1 (Term.Ref "Bool") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Enu ["()"])))))) Term.Efq),
    false⟩

def «trustedVersion.Wasm.Outcome» : Def :=
  ⟨"Wasm.Outcome",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Wasm.Outcome.result", "Wasm.Outcome.out__of__memory", "Wasm.Outcome.out__of__stack", "Wasm.Outcome.refused",
 "Wasm.Outcome.no__result", "Wasm.Outcome.unsupported", "Wasm.Outcome.trap", "Wasm.Outcome.not__done"]) (Term.App Quan.Q1 (Term.Ref "Wasm.Outcome.arms") (Term.Var 0))),
    false⟩

def «trustedVersion.Wasm.holds» : Def :=
  ⟨"Wasm.holds",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__le") (Term.Var 0)) (Term.Var 2))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Wasm.holds") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) Term.Efq))),
    false⟩

def «trustedVersion.Wasm.run» : Def :=
  ⟨"Wasm.run",
    (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Ref "Wasm.Engine") (Term.Ref "Wasm.Outcome"))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Wasm.run.made") (Term.Var 3)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Wasm.instantiate") (Term.Var 3)) (Term.Var 2)) (Term.Var 0))) (Term.Var 1)))))),
    false⟩

def «trustedVersion.main» : Def :=
  ⟨"main",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Lam Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Compiler.compile") (Term.Var 0))),
    false⟩

def «trustedVersion.Compiler.compile» : String × Term :=
  ("Compiler.compile",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))))

def «trustedVersion.Compiler_2f_Wasm_2f_spec_3a_no__wrong__result» : String × Term :=
  ("Compiler_2f_Wasm_2f_spec_3a_no__wrong__result",
    (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.Ref "Wasm.Engine") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Wasm.run") (Term.Var 4)) (Term.App Quan.Q2 (Term.Ref "Compiler.compile") (Term.Var 3))) (Term.Var 2)) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Wasm.Outcome.result") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.Ref "Wasm.Outcome")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Exists") (Term.Ref "Nat")) (Term.Lam Quan.Q0 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.gives") (Term.Var 5)) (Term.Var 4)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))))))))))))

def «trustedVersion.Compiler_2f_Wasm_2f_spec_3a_no__other__failure» : String × Term :=
  ("Compiler_2f_Wasm_2f_spec_3a_no__other__failure",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 64)) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.gives") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Exists") (Term.Ref "Nat")) (Term.Lam Quan.Q0 (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.Ref "Bool") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Or") (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Wasm.run") (Term.Var 4)) (Term.App Quan.Q2 (Term.Ref "Compiler.compile") (Term.Var 10))) (Term.Var 9)) (Term.Tup Quan.Q1 (Term.Lab "Wasm.Engine") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))))) (Term.Tup Quan.Q1 (Term.Lab "Wasm.Outcome.result") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Lab "()"))) (Term.Ref "Wasm.Outcome"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Or") (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Wasm.run") (Term.Var 4)) (Term.App Quan.Q2 (Term.Ref "Compiler.compile") (Term.Var 10))) (Term.Var 9)) (Term.Tup Quan.Q1 (Term.Lab "Wasm.Engine") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))))) (Term.Tup Quan.Q1 (Term.Lab "Wasm.Outcome.out__of__memory") (Term.Lab "()")) (Term.Ref "Wasm.Outcome"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Or") (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Wasm.run") (Term.Var 4)) (Term.App Quan.Q2 (Term.Ref "Compiler.compile") (Term.Var 10))) (Term.Var 9)) (Term.Tup Quan.Q1 (Term.Lab "Wasm.Engine") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))))) (Term.Tup Quan.Q1 (Term.Lab "Wasm.Outcome.out__of__stack") (Term.Lab "()")) (Term.Ref "Wasm.Outcome"))) (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Wasm.run") (Term.Var 4)) (Term.App Quan.Q2 (Term.Ref "Compiler.compile") (Term.Var 10))) (Term.Var 9)) (Term.Tup Quan.Q1 (Term.Lab "Wasm.Engine") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))))) (Term.Tup Quan.Q1 (Term.Lab "Wasm.Outcome.refused") (Term.Lab "()")) (Term.Ref "Wasm.Outcome"))))))))))))))))))

def «trustedVersion.Compiler_2f_Wasm_2f_spec_3a_enough__memory» : String × Term :=
  ("Compiler_2f_Wasm_2f_spec_3a_enough__memory",
    (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 64)) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Program.gives") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__le") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Program.need") (Term.Var 5)) (Term.Var 4)) (Term.Var 3))) (Term.App Quan.Q1 (Term.Ref "Program.memory") (Term.Var 1))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Exists") (Term.Ref "Nat")) (Term.Lam Quan.Q0 (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Nat")) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Wasm.holds") (Term.Var 0)) (Term.Ref "Program.frames")) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bool")) (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Wasm.run") (Term.Var 3)) (Term.App Quan.Q2 (Term.Ref "Compiler.compile") (Term.Var 10))) (Term.Var 9)) (Term.Tup Quan.Q1 (Term.Lab "Wasm.Engine") (Term.Tup Quan.Q1 (Term.Var 6) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))))) (Term.Tup Quan.Q1 (Term.Lab "Wasm.Outcome.result") (Term.Tup Quan.Q1 (Term.Var 7) (Term.Lab "()"))) (Term.Ref "Wasm.Outcome")))))))))))))))

def «trustedVersion.Compiler_2f_Wasm_2f_spec_3a_in__subset» : String × Term :=
  ("Compiler_2f_Wasm_2f_spec_3a_in__subset",
    (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q2 (Term.Ref "Wasm.Engine") (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Wasm.run") (Term.Var 3)) (Term.App Quan.Q2 (Term.Ref "Compiler.compile") (Term.Var 2))) (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Wasm.Outcome.unsupported") (Term.Lab "()")) (Term.Ref "Wasm.Outcome")) (Term.Ref "Empty")))))))

def trustedVersion.prefixes : List String :=
  ["Shared_2f_shared_3a_", "Book_2f_impl_3a_", "Eval_2f_impl_3a_", "Wasm_2f_impl_3a_", "Program_2f_impl_3a_",
 "Compiler_2f_Wasm_2f_impl_3a_"]

def trustedVersion.names : List String :=
  ["Book_2f_impl_3a_Book.read", "Book_2f_impl_3a_Book.read.all", "Book_2f_impl_3a_Book.read.ann",
 "Book_2f_impl_3a_Book.read.app", "Book_2f_impl_3a_Book.read.byte", "Book_2f_impl_3a_Book.read.def",
 "Book_2f_impl_3a_Book.read.defs", "Book_2f_impl_3a_Book.read.done", "Book_2f_impl_3a_Book.read.enu",
 "Book_2f_impl_3a_Book.read.eql", "Book_2f_impl_3a_Book.read.go", "Book_2f_impl_3a_Book.read.lab",
 "Book_2f_impl_3a_Book.read.lam", "Book_2f_impl_3a_Book.read.let", "Book_2f_impl_3a_Book.read.mat",
 "Book_2f_impl_3a_Book.read.min", "Book_2f_impl_3a_Book.read.names", "Book_2f_impl_3a_Book.read.prj",
 "Book_2f_impl_3a_Book.read.ref", "Book_2f_impl_3a_Book.read.rwt", "Book_2f_impl_3a_Book.read.sig",
 "Book_2f_impl_3a_Book.read.step", "Book_2f_impl_3a_Book.read.succ", "Book_2f_impl_3a_Book.read.token",
 "Book_2f_impl_3a_Book.read.token16", "Book_2f_impl_3a_Book.read.token24", "Book_2f_impl_3a_Book.read.token32",
 "Book_2f_impl_3a_Book.read.token8", "Book_2f_impl_3a_Book.read.tup", "Book_2f_impl_3a_Book.read.typ",
 "Book_2f_impl_3a_Book.read.var", "Book_2f_impl_3a_Def", "Book_2f_impl_3a_Def.arms", "Book_2f_impl_3a_Item",
 "Book_2f_impl_3a_Item.arms", "Book_2f_impl_3a_Item.bool", "Book_2f_impl_3a_Item.def", "Book_2f_impl_3a_Item.defs",
 "Book_2f_impl_3a_Item.name", "Book_2f_impl_3a_Item.names", "Book_2f_impl_3a_Item.nat", "Book_2f_impl_3a_Item.quan",
 "Book_2f_impl_3a_Item.term", "Book_2f_impl_3a_Quan", "Book_2f_impl_3a_Quan.Q0", "Book_2f_impl_3a_Quan.Q1",
 "Book_2f_impl_3a_Quan.Q2", "Book_2f_impl_3a_Quan.arms", "Book_2f_impl_3a_Term", "Book_2f_impl_3a_Term.All",
 "Book_2f_impl_3a_Term.Ann", "Book_2f_impl_3a_Term.App", "Book_2f_impl_3a_Term.Efq", "Book_2f_impl_3a_Term.Enu",
 "Book_2f_impl_3a_Term.Eql", "Book_2f_impl_3a_Term.Lab", "Book_2f_impl_3a_Term.Lam", "Book_2f_impl_3a_Term.Let",
 "Book_2f_impl_3a_Term.Mat", "Book_2f_impl_3a_Term.Min", "Book_2f_impl_3a_Term.Prj", "Book_2f_impl_3a_Term.Ref",
 "Book_2f_impl_3a_Term.Rfl", "Book_2f_impl_3a_Term.Rwt", "Book_2f_impl_3a_Term.Sig", "Book_2f_impl_3a_Term.Tup",
 "Book_2f_impl_3a_Term.Typ", "Book_2f_impl_3a_Term.Var", "Book_2f_impl_3a_Term.arms",
 "Compiler_2f_Wasm_2f_impl_3a_Compiler.compile", "Eval_2f_impl_3a_Arg", "Eval_2f_impl_3a_Arg.arms",
 "Eval_2f_impl_3a_Book.get", "Eval_2f_impl_3a_Book.get.if", "Eval_2f_impl_3a_Env.sub", "Eval_2f_impl_3a_Eval.call",
 "Eval_2f_impl_3a_Eval.call.if", "Eval_2f_impl_3a_Eval.callWalk", "Eval_2f_impl_3a_Eval.callWalk.def",
 "Eval_2f_impl_3a_Eval.callWalk.head", "Eval_2f_impl_3a_Eval.meet", "Eval_2f_impl_3a_Eval.meet.of",
 "Eval_2f_impl_3a_Eval.redex", "Eval_2f_impl_3a_Eval.redex.if", "Eval_2f_impl_3a_Eval.redex.pick",
 "Eval_2f_impl_3a_Eval.run", "Eval_2f_impl_3a_Eval.step", "Eval_2f_impl_3a_Eval.step.app",
 "Eval_2f_impl_3a_Eval.step.cast", "Eval_2f_impl_3a_Eval.step.let", "Eval_2f_impl_3a_Eval.step.min",
 "Eval_2f_impl_3a_Eval.step.rwt", "Eval_2f_impl_3a_Eval.step.tup", "Eval_2f_impl_3a_Eval.step.tup__b",
 "Eval_2f_impl_3a_Eval.step.unlet", "Eval_2f_impl_3a_Eval.steps", "Eval_2f_impl_3a_Eval.vals",
 "Eval_2f_impl_3a_Eval.vals.app", "Eval_2f_impl_3a_Eval.vals.other", "Eval_2f_impl_3a_Eval.vals.ref",
 "Eval_2f_impl_3a_Eval.waits", "Eval_2f_impl_3a_Eval.walk", "Eval_2f_impl_3a_Eval.walk.app",
 "Eval_2f_impl_3a_Eval.walk.if", "Eval_2f_impl_3a_Eval.walk.leaf", "Eval_2f_impl_3a_Eval.walk.pick",
 "Eval_2f_impl_3a_Quan.binds", "Eval_2f_impl_3a_Quan.fits", "Eval_2f_impl_3a_Quan.fld", "Eval_2f_impl_3a_Quan.live",
 "Eval_2f_impl_3a_Quan.lives__as", "Eval_2f_impl_3a_Quan.min", "Eval_2f_impl_3a_Quan.name", "Eval_2f_impl_3a_Quan.read",
 "Eval_2f_impl_3a_Quan.read.if", "Eval_2f_impl_3a_Term.args", "Eval_2f_impl_3a_Term.head", "Eval_2f_impl_3a_Term.inst",
 "Eval_2f_impl_3a_Term.is__data", "Eval_2f_impl_3a_Term.is__former", "Eval_2f_impl_3a_Term.lift",
 "Eval_2f_impl_3a_Term.lift.at", "Eval_2f_impl_3a_Term.shift", "Eval_2f_impl_3a_Term.shift.at",
 "Eval_2f_impl_3a_Term.spine", "Eval_2f_impl_3a_Term.subst", "Eval_2f_impl_3a_Term.takes",
 "Program_2f_impl_3a_Form.size.ctor", "Program_2f_impl_3a_Form.size.defs", "Program_2f_impl_3a_Form.size.name",
 "Program_2f_impl_3a_Form.size.names", "Program_2f_impl_3a_Form.size.nat", "Program_2f_impl_3a_Form.size.term",
 "Program_2f_impl_3a_Program.bit", "Program_2f_impl_3a_Program.bytes", "Program_2f_impl_3a_Program.ctor",
 "Program_2f_impl_3a_Program.fields", "Program_2f_impl_3a_Program.frames", "Program_2f_impl_3a_Program.gives",
 "Program_2f_impl_3a_Program.gives.of", "Program_2f_impl_3a_Program.largest", "Program_2f_impl_3a_Program.largest.go",
 "Program_2f_impl_3a_Program.largest.next", "Program_2f_impl_3a_Program.largest.of",
 "Program_2f_impl_3a_Program.memory", "Program_2f_impl_3a_Program.name.con", "Program_2f_impl_3a_Program.name.false",
 "Program_2f_impl_3a_Program.name.main", "Program_2f_impl_3a_Program.name.nil", "Program_2f_impl_3a_Program.name.true",
 "Program_2f_impl_3a_Program.name.unit", "Program_2f_impl_3a_Program.name.wcon", "Program_2f_impl_3a_Program.name.wnil",
 "Program_2f_impl_3a_Program.need", "Program_2f_impl_3a_Program.result", "Program_2f_impl_3a_Program.result.if",
 "Program_2f_impl_3a_Program.size", "Program_2f_impl_3a_Program.size.of", "Program_2f_impl_3a_Program.start",
 "Program_2f_impl_3a_Program.unbit", "Program_2f_impl_3a_Program.unbit.if", "Program_2f_impl_3a_Program.unbytes",
 "Program_2f_impl_3a_Program.unbytes.con", "Program_2f_impl_3a_Program.unbytes.nil",
 "Program_2f_impl_3a_Program.unword", "Program_2f_impl_3a_Program.unword.con", "Program_2f_impl_3a_Program.unword.nil",
 "Program_2f_impl_3a_Program.word", "Program_2f_impl_3a_Term.size", "Shared_2f_shared_3a_Byte.from__u32",
 "Shared_2f_shared_3a_Byte.is__eq", "Shared_2f_shared_3a_Name.is__eq", "Shared_2f_shared_3a_Word.low",
 "Wasm_2f_impl_3a_Wasm.Engine", "Wasm_2f_impl_3a_Wasm.Engine.arms", "Wasm_2f_impl_3a_Wasm.Outcome",
 "Wasm_2f_impl_3a_Wasm.Outcome.arms", "Wasm_2f_impl_3a_Wasm.Outcome.no__result",
 "Wasm_2f_impl_3a_Wasm.Outcome.not__done", "Wasm_2f_impl_3a_Wasm.Outcome.out__of__memory",
 "Wasm_2f_impl_3a_Wasm.Outcome.out__of__stack", "Wasm_2f_impl_3a_Wasm.Outcome.refused",
 "Wasm_2f_impl_3a_Wasm.Outcome.result", "Wasm_2f_impl_3a_Wasm.Outcome.trap", "Wasm_2f_impl_3a_Wasm.Outcome.unsupported",
 "Wasm_2f_impl_3a_Wasm.holds", "Wasm_2f_impl_3a_Wasm.instantiate", "Wasm_2f_impl_3a_Wasm.run",
 "Wasm_2f_impl_3a_Wasm.run.made"]

def trustedVersion : List Def :=
  [«trustedVersion.Either»,
   «trustedVersion.Either.arms»,
   «trustedVersion.Empty»,
   «trustedVersion.Nat.is__le»,
   «trustedVersion.Or»,
   «trustedVersion.Program.frames»,
   «trustedVersion.Wasm.Engine»,
   «trustedVersion.Wasm.Engine.arms»,
   «trustedVersion.Wasm.Outcome»,
   «trustedVersion.Wasm.holds»,
   «trustedVersion.Wasm.run»,
   «trustedVersion.main»]
