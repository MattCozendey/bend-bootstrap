import Shared.DataForm

-- Made by src/Shared/scripts/Defs.lean from the `bend -o` output of src/Solver/Program/proofs/main.bend (src/Solver/generate.ts).
-- Do not edit it.

open Quan Term

set_option maxRecDepth 100000

def «turnsVersion.reply» : Def :=
  ⟨"reply",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bytes")) (Term.All Quan.Q1 (Term.Ref "Bytes") (Term.Ref "Bytes")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "turns_3a_Session.reply") (Term.Var 1)) (Term.Var 0)) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "main_3a_Solver.start") (Term.Var 3)) (Term.Var 0))))))),
    false⟩

def «turnsVersion.turns_3a_Live.reply» : Def :=
  ⟨"turns_3a_Live.reply",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bytes")) (Term.All Quan.Q1 (Term.Ref "main_3a_Live") (Term.All Quan.Q1 (Term.Ref "Bytes") (Term.Ref "Bytes")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Prj (Term.Mat "main_3a_End" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "main_3a_Do" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "turns_3a_Live.said") (Term.App Quan.Q1 (Term.Var 1) (Term.Var 0)))) Term.Efq))))) Term.Efq))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "main_3a_End" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "main_3a_Do" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "turns_3a_Live.reply") (Term.Var 3)) (Term.App Quan.Q1 (Term.Var 1) (Term.Var 4))) (Term.Var 0))) Term.Efq))))) Term.Efq))) Term.Efq))))) Term.Efq))),
    false⟩

def «turnsVersion.turns_3a_Live.said» : Def :=
  ⟨"turns_3a_Live.said",
    (Term.All Quan.Q1 (Term.Ref "main_3a_Live") (Term.Ref "Bytes")),
    (Term.Prj (Term.Mat "main_3a_Do" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Var 1) Term.Efq))))) (Term.Mat "main_3a_End" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «turnsVersion.turns_3a_Session.reply» : Def :=
  ⟨"turns_3a_Session.reply",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bytes")) (Term.All Quan.Q1 (Term.Ref "Bytes") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Bytes") (Term.Ref "main_3a_Live")) (Term.Ref "Bytes")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "turns_3a_Live.said") (Term.App Quan.Q1 (Term.Var 0) (Term.Var 1))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "turns_3a_Live.reply") (Term.Var 2)) (Term.App Quan.Q1 (Term.Var 0) (Term.Var 3))) (Term.Var 1)))) Term.Efq))))) Term.Efq))),
    false⟩

def «turnsVersion.law__found» : String × Term :=
  ("law__found",
    (Term.App Quan.Q1 (Term.Ref "Law.Found") (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply") (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))))

def «turnsVersion.readable» : String × Term :=
  ("readable",
    (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Bytes")) (Term.All Quan.Q2 (Term.Ref "Bytes") (Term.All Quan.Q2 (Term.Ref "Instance") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Question")) (Term.All Quan.Q2 (Term.Ref "ImpliedVerdict") (Term.All Quan.Q2 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Sent.after") (Term.App Quan.Q1 (Term.Ref "Cmds.read") (Term.Var 4))) (Term.Tup Quan.Q1 (Term.Lab "Sent.bytes") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Sent.asked") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) (Term.Ref "Sent")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Either") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply") (Term.Var 6)) (Term.Var 5)) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Ref "Bytes"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q1")) (Term.Lab "Q1")) (Term.Ref "Reply")) (Term.Lam Quan.Q0 (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply_3a_Reply.read") (Term.Var 4)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "reply") (Term.Var 7)) (Term.Var 6)) (Term.Var 5))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Reply"))))))))))))))

def «turnsVersion.whole_3a_whole» : String × Term :=
  ("whole_3a_whole",
    (Term.Ref "Law.Whole"))

def turnsVersion : List Def :=
  [«turnsVersion.reply»,
   «turnsVersion.turns_3a_Live.reply»,
   «turnsVersion.turns_3a_Live.said»,
   «turnsVersion.turns_3a_Session.reply»]
