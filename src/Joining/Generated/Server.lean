import Shared.DataForm

-- Made by src/Shared/scripts/Defs.lean from the `bend -o` output of src/main.bend (src/Joining/generate.ts).
-- Do not edit it.

open Quan Term

set_option maxRecDepth 100000

def «serverVersion.Compiler_2f_Native_2f_impl_3a_Nat.fits» : Def :=
  ⟨"Compiler_2f_Native_2f_impl_3a_Nat.fits",
    (Term.All Quan.Q2 (Term.Ref "Nat") (Term.Ref "Bool")),
    (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.is__eq") (Term.App Quan.Q1 (Term.Ref "U32.to__nat") (Term.App Quan.Q1 (Term.Ref "U32.from__nat") (Term.Var 0)))) (Term.Var 0))),
    false⟩

def «serverVersion.Session_2f_Server_2f_core_3a_Choices.put» : Def :=
  ⟨"Session_2f_Server_2f_core_3a_Choices.put",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Compiler_2f_Drive_2f_impl_3a_Choice" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put.bool") (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put.lp") (Term.Var 2)) (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Choices.put") (Term.Var 0)))) Term.Efq))) Term.Efq))))) Term.Efq))) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_core_3a_Cmd» : Def :=
  ⟨"Session_2f_Server_2f_core_3a_Cmd",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Session_2f_Server_2f_core_3a_Cmd.load", "Session_2f_Server_2f_core_3a_Cmd.upsert",
 "Session_2f_Server_2f_core_3a_Cmd.remove", "Session_2f_Server_2f_core_3a_Cmd.compile",
 "Session_2f_Server_2f_core_3a_Cmd.next", "Session_2f_Server_2f_core_3a_Cmd.log",
 "Session_2f_Server_2f_core_3a_Cmd.work", "Session_2f_Server_2f_core_3a_Cmd.halt",
 "Session_2f_Server_2f_core_3a_Cmd.bad"]) (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Cmd.arms") (Term.Var 0))),
    false⟩

def «serverVersion.Session_2f_Server_2f_core_3a_Cmd.arms» : Def :=
  ⟨"Session_2f_Server_2f_core_3a_Cmd.arms",
    (Term.All Quan.Q1 (Term.Enu ["Session_2f_Server_2f_core_3a_Cmd.load", "Session_2f_Server_2f_core_3a_Cmd.upsert",
 "Session_2f_Server_2f_core_3a_Cmd.remove", "Session_2f_Server_2f_core_3a_Cmd.compile",
 "Session_2f_Server_2f_core_3a_Cmd.next", "Session_2f_Server_2f_core_3a_Cmd.log",
 "Session_2f_Server_2f_core_3a_Cmd.work", "Session_2f_Server_2f_core_3a_Cmd.halt",
 "Session_2f_Server_2f_core_3a_Cmd.bad"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Session_2f_Server_2f_core_3a_Cmd.load" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])) (Term.Mat "Session_2f_Server_2f_core_3a_Cmd.upsert" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])) (Term.Mat "Session_2f_Server_2f_core_3a_Cmd.remove" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])) (Term.Mat "Session_2f_Server_2f_core_3a_Cmd.compile" (Term.Enu ["()"]) (Term.Mat "Session_2f_Server_2f_core_3a_Cmd.next" (Term.Enu ["()"]) (Term.Mat "Session_2f_Server_2f_core_3a_Cmd.log" (Term.Sig Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Side") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"]))) (Term.Mat "Session_2f_Server_2f_core_3a_Cmd.work" (Term.Enu ["()"]) (Term.Mat "Session_2f_Server_2f_core_3a_Cmd.halt" (Term.Enu ["()"]) (Term.Mat "Session_2f_Server_2f_core_3a_Cmd.bad" (Term.Enu ["()"]) Term.Efq))))))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_core_3a_Cmd.log.read» : Def :=
  ⟨"Session_2f_Server_2f_core_3a_Cmd.log.read",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Session_2f_Server_2f_core_3a_Cmd")),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Session_2f_Server_2f_core_3a_Cmd.log") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Side.read") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.to__u32") (Term.Var 1))) (Term.Ref "U32.lit118"))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) Term.Efq))))) (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Session_2f_Server_2f_core_3a_Cmd.bad") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_core_3a_Cmd.of» : Def :=
  ⟨"Session_2f_Server_2f_core_3a_Cmd.of",
    (Term.All Quan.Q2 (Term.Ref "U32") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Session_2f_Server_2f_core_3a_Cmd"))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_ctrl_3a_If.qv_3") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 1)) (Term.Ref "U32.lit76"))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Session_2f_Server_2f_core_3a_Cmd.load") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_ctrl_3a_If.qv_3") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 2)) (Term.Ref "U32.lit85"))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Session_2f_Server_2f_core_3a_Cmd.upsert") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_ctrl_3a_If.qv_3") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 3)) (Term.Ref "U32.lit82"))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Session_2f_Server_2f_core_3a_Cmd.remove") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_ctrl_3a_If.qv_3") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 4)) (Term.Ref "U32.lit67"))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Session_2f_Server_2f_core_3a_Cmd.compile") (Term.Lab "()")))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_ctrl_3a_If.qv_3") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 5)) (Term.Ref "U32.lit71"))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Cmd.log.read") (Term.Var 5)))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_ctrl_3a_If.qv_3") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 6)) (Term.Ref "U32.lit78"))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Session_2f_Server_2f_core_3a_Cmd.next") (Term.Lab "()")))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_ctrl_3a_If.qv_3") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 7)) (Term.Ref "U32.lit72"))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Session_2f_Server_2f_core_3a_Cmd.halt") (Term.Lab "()")))) (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_ctrl_3a_If.qv_3") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.Var 8)) (Term.Ref "U32.lit87"))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Session_2f_Server_2f_core_3a_Cmd.work") (Term.Lab "()")))) (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Session_2f_Server_2f_core_3a_Cmd.bad") (Term.Lab "()")))))))))))))))))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_core_3a_Cmd.read» : Def :=
  ⟨"Session_2f_Server_2f_core_3a_Cmd.read",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Session_2f_Server_2f_core_3a_Cmd")),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.Ref "Session_2f_Server_2f_core_3a_Cmd.of") (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.to__u32") (Term.Var 1))) (Term.Var 0)) Term.Efq))))) (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Session_2f_Server_2f_core_3a_Cmd.bad") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_core_3a_Live» : Def :=
  ⟨"Session_2f_Server_2f_core_3a_Live",
    (Term.Typ (Term.Lab "Q1")),
    (Term.Sig Quan.Q1 (Term.Enu ["Session_2f_Server_2f_core_3a_Do", "Session_2f_Server_2f_core_3a_End"]) (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Live.arms") (Term.Var 0))),
    false⟩

def «serverVersion.Session_2f_Server_2f_core_3a_Live.arms» : Def :=
  ⟨"Session_2f_Server_2f_core_3a_Live.arms",
    (Term.All Quan.Q1 (Term.Enu ["Session_2f_Server_2f_core_3a_Do", "Session_2f_Server_2f_core_3a_End"]) (Term.Typ (Term.Lab "Q1"))),
    (Term.Mat "Session_2f_Server_2f_core_3a_Do" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Session_2f_Server_2f_core_3a_Live")) (Term.Enu ["()"]))) (Term.Mat "Session_2f_Server_2f_core_3a_End" (Term.Enu ["()"]) Term.Efq)),
    false⟩

def «serverVersion.Session_2f_Server_2f_core_3a_Live.run.qvvvvv_1» : Def :=
  ⟨"Session_2f_Server_2f_core_3a_Live.run.qvvvvv_1",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Session_2f_Server_2f_core_3a_Server") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Incremental_2f_Engine_2f_core_3a_Engine") (Term.Ref "Targets_2f_Wasm_2f_Object_2f_impl_3a_Obj")) (Term.Ref "Targets_2f_Wasm_2f_Object_2f_impl_3a_Obj")) (Term.Ref "Targets_2f_Wasm_2f_Link_2f_impl_3a_Linked"))) (Term.Ref "Targets_2f_Wasm_2f_Link_2f_impl_3a_Patch")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Session_2f_Server_2f_core_3a_Live")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Server.session.qvvvvvvvv_3") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_core_3a_Made.put.fields» : Def :=
  ⟨"Session_2f_Server_2f_core_3a_Made.put.fields",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Side") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put") (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Side.byte") (Term.Var 5))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Shared_2f_wire_3a_Put.u32") (Term.App Quan.Q1 (Term.Ref "U32.from__nat") (Term.Var 3))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Shared_2f_wire_3a_Put.u32") (Term.App Quan.Q1 (Term.Ref "U32.from__nat") (Term.Var 2))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Shared_2f_wire_3a_Put.u32") (Term.App Quan.Q1 (Term.Ref "U32.from__nat") (Term.Var 1))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put.lp") (Term.Var 4)) (Term.Var 0)))))))))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_core_3a_Mades.put.qvv_2» : Def :=
  ⟨"Session_2f_Server_2f_core_3a_Mades.put.qvv_2",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_impl_3a_Made")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_impl_3a_Made.put") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Mades.put.qvv_2") (Term.Var 0))) Term.Efq))))) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_core_3a_Reply» : Def :=
  ⟨"Session_2f_Server_2f_core_3a_Reply",
    (Term.All Quan.Q0 (Term.Typ (Term.Lab "Q2")) (Term.Typ (Term.Lab "Q2"))),
    (Term.Lam Quan.Q0 (Term.Sig Quan.Q1 (Term.Enu ["Session_2f_Server_2f_core_3a_Reply.ack", "Session_2f_Server_2f_core_3a_Reply.module",
 "Session_2f_Server_2f_core_3a_Reply.part", "Session_2f_Server_2f_core_3a_Reply.log",
 "Session_2f_Server_2f_core_3a_Reply.made", "Session_2f_Server_2f_core_3a_Reply.unknown",
 "Session_2f_Server_2f_core_3a_Reply.no__book", "Session_2f_Server_2f_core_3a_Reply.no__command"]) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Session_2f_Server_2f_core_3a_Reply.arms") (Term.Var 1)) (Term.Var 0)))),
    false⟩

def «serverVersion.Session_2f_Server_2f_core_3a_Reply.arms» : Def :=
  ⟨"Session_2f_Server_2f_core_3a_Reply.arms",
    (Term.All Quan.Q0 (Term.Typ (Term.Lab "Q2")) (Term.All Quan.Q1 (Term.Enu ["Session_2f_Server_2f_core_3a_Reply.ack", "Session_2f_Server_2f_core_3a_Reply.module",
 "Session_2f_Server_2f_core_3a_Reply.part", "Session_2f_Server_2f_core_3a_Reply.log",
 "Session_2f_Server_2f_core_3a_Reply.made", "Session_2f_Server_2f_core_3a_Reply.unknown",
 "Session_2f_Server_2f_core_3a_Reply.no__book", "Session_2f_Server_2f_core_3a_Reply.no__command"]) (Term.Typ (Term.Lab "Q2")))),
    (Term.Lam Quan.Q0 (Term.Mat "Session_2f_Server_2f_core_3a_Reply.ack" (Term.Sig Quan.Q1 (Term.Ref "U32") (Term.Enu ["()"])) (Term.Mat "Session_2f_Server_2f_core_3a_Reply.module" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])) (Term.Mat "Session_2f_Server_2f_core_3a_Reply.part" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"])) (Term.Mat "Session_2f_Server_2f_core_3a_Reply.log" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice"))) (Term.Enu ["()"])) (Term.Mat "Session_2f_Server_2f_core_3a_Reply.made" (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Var 0)) (Term.Enu ["()"])) (Term.Mat "Session_2f_Server_2f_core_3a_Reply.unknown" (Term.Enu ["()"]) (Term.Mat "Session_2f_Server_2f_core_3a_Reply.no__book" (Term.Enu ["()"]) (Term.Mat "Session_2f_Server_2f_core_3a_Reply.no__command" (Term.Enu ["()"]) Term.Efq))))))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_core_3a_Reply.put.qvv_2» : Def :=
  ⟨"Session_2f_Server_2f_core_3a_Reply.put.qvv_2",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Session_2f_Server_2f_core_3a_Reply") (Term.Ref "Session_2f_Server_2f_impl_3a_Made")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Prj (Term.Mat "Session_2f_Server_2f_core_3a_Reply.ack" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put") (Term.Ref "U32.lit65")) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Shared_2f_wire_3a_Put.u32") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) Term.Efq))) (Term.Mat "Session_2f_Server_2f_core_3a_Reply.module" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put") (Term.Ref "U32.lit77")) (Term.Var 0)) Term.Efq))) (Term.Mat "Session_2f_Server_2f_core_3a_Reply.part" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put") (Term.Ref "U32.lit84")) (Term.Var 0)) Term.Efq))) (Term.Mat "Session_2f_Server_2f_core_3a_Reply.log" (Term.Prj (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put") (Term.Ref "U32.lit71")) (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Choices.put") (Term.Var 0))) Term.Efq) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put") (Term.Ref "U32.lit80")) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) Term.Efq) Term.Efq)))) (Term.Mat "Session_2f_Server_2f_core_3a_Reply.made" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put") (Term.Ref "U32.lit87")) (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Mades.put.qvv_2") (Term.Var 0))) Term.Efq))) (Term.Mat "Session_2f_Server_2f_core_3a_Reply.unknown" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put") (Term.Ref "U32.lit78")) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Session_2f_Server_2f_core_3a_Reply.no__book" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put") (Term.Ref "U32.lit66")) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) (Term.Mat "Session_2f_Server_2f_core_3a_Reply.no__command" (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put") (Term.Ref "U32.lit69")) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) Term.Efq))))))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_core_3a_Side.byte» : Def :=
  ⟨"Session_2f_Server_2f_core_3a_Side.byte",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Side") (Term.Ref "U32")),
    (Term.Prj (Term.Mat "Compiler_2f_Native_2f_impl_3a_Side.call" (Term.Mat "()" (Term.Ref "U32.lit99") Term.Efq) (Term.Mat "Compiler_2f_Native_2f_impl_3a_Side.value" (Term.Mat "()" (Term.Ref "U32.lit118") Term.Efq) (Term.Mat "Compiler_2f_Native_2f_impl_3a_Side.tree" (Term.Mat "()" (Term.Ref "U32.lit116") Term.Efq) Term.Efq)))),
    false⟩

def «serverVersion.Session_2f_Server_2f_core_3a_Side.read» : Def :=
  ⟨"Session_2f_Server_2f_core_3a_Side.read",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Compiler_2f_Native_2f_impl_3a_Side")),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Side.value") (Term.Lab "()")) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Side.call") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_impl_3a_Cmd.read» : Def :=
  ⟨"Session_2f_Server_2f_impl_3a_Cmd.read",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Session_2f_Server_2f_core_3a_Cmd")),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Cmd.read") (Term.Var 0))),
    false⟩

def «serverVersion.Session_2f_Server_2f_impl_3a_Live.run» : Def :=
  ⟨"Session_2f_Server_2f_impl_3a_Live.run",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Session_2f_Server_2f_core_3a_Server") (Term.Ref "Incremental_2f_Engine_2f_impl_3a_Engine")) (Term.Ref "Targets_2f_Wasm_2f_Link_2f_impl_3a_Patch")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Session_2f_Server_2f_core_3a_Live")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Live.run.qvvvvv_1") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_impl_3a_Made» : Def :=
  ⟨"Session_2f_Server_2f_impl_3a_Made",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Session_2f_Server_2f_impl_3a_Made"]) (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_impl_3a_Made.arms") (Term.Var 0))),
    false⟩

def «serverVersion.Session_2f_Server_2f_impl_3a_Made.arms» : Def :=
  ⟨"Session_2f_Server_2f_impl_3a_Made.arms",
    (Term.All Quan.Q1 (Term.Enu ["Session_2f_Server_2f_impl_3a_Made"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Session_2f_Server_2f_impl_3a_Made" (Term.Sig Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Side") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Sig Quan.Q1 (Term.Ref "Nat") (Term.Enu ["()"])))))) Term.Efq),
    false⟩

def «serverVersion.Session_2f_Server_2f_impl_3a_Made.put» : Def :=
  ⟨"Session_2f_Server_2f_impl_3a_Made.put",
    (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_impl_3a_Made") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Prj (Term.Mat "Session_2f_Server_2f_impl_3a_Made" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Made.put.fields") (Term.Var 5)) (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «serverVersion.Session_2f_Server_2f_impl_3a_Mades.put» : Def :=
  ⟨"Session_2f_Server_2f_impl_3a_Mades.put",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_impl_3a_Made")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Mades.put.qvv_2") (Term.Var 0))),
    false⟩

def «serverVersion.Session_2f_Server_2f_impl_3a_Reply.put» : Def :=
  ⟨"Session_2f_Server_2f_impl_3a_Reply.put",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Session_2f_Server_2f_core_3a_Reply") (Term.Ref "Session_2f_Server_2f_impl_3a_Made")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Reply.put.qvv_2") (Term.Var 0))),
    false⟩

def «serverVersion.Session_2f_Server_2f_impl_3a_Server.session.qvvv_1» : Def :=
  ⟨"Session_2f_Server_2f_impl_3a_Server.session.qvvv_1",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Session_2f_Server_2f_core_3a_Server") (Term.Ref "Incremental_2f_Engine_2f_impl_3a_Engine")) (Term.Ref "Targets_2f_Wasm_2f_Link_2f_impl_3a_Patch")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Session_2f_Server_2f_core_3a_Live")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Server.session.qvvvvvvvv_3") (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_proofs_2f_after_3a_List.of» : Def :=
  ⟨"Session_2f_Server_2f_proofs_2f_after_3a_List.of",
    (Term.Typ (Term.Lab "Q2")),
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Book» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Book",
    (Term.Typ (Term.Lab "Q2")),
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Book.found» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Book.found",
    (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Book") (Term.Ref "Bool")),
    (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known.found") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Known.fresh") (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Var 0)))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Book.is__apart» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Book.is__apart",
    (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Book") (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Names") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or") (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Names.have") (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Def.name") (Term.Var 2))))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Names.are__in") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Def.names") (Term.Var 2))) (Term.Var 0)))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Book.is__apart") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Book.keeps» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Book.keeps",
    (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Names") (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Book") (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Book") (Term.Typ (Term.Lab "Q2"))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Eql (Term.App Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Book.found") (Term.Var 0)) (Term.App Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Book.found") (Term.Var 1)) (Term.Ref "Bool")))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q2")) (Term.Lab "Q2")) (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q0 (Term.Ref "Compiler_2f_Names_2f_impl_3a_Trie.get") (Term.Ref "Book_2f_impl_3a_Def")) (Term.Var 3)) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Defs.of") (Term.Var 0))) (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q0 (Term.Ref "Compiler_2f_Names_2f_impl_3a_Trie.get") (Term.Ref "Book_2f_impl_3a_Def")) (Term.Var 3)) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Defs.of") (Term.Var 1))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")))) (Term.Lam Quan.Q0 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Book.keeps") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)))))) Term.Efq))))) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Book.loaded» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Book.loaded",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Session_2f_Server_2f_spec_3a_Book")) (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Book") (Term.Ref "Session_2f_Server_2f_spec_3a_Book"))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 1)) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Book.takes» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Book.takes",
    (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Book") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Incremental_2f_impl_3a_DefDelta"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Incremental_2f_impl_3a_DefDelta.upsert") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Book.takes") (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Book.upserted» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Book.upserted",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q1")) (Term.Ref "Session_2f_Server_2f_spec_3a_Book")) (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Book") (Term.Ref "Session_2f_Server_2f_spec_3a_Book"))),
    (Term.Prj (Term.Mat "Some" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Incremental_2f_impl_3a_Book.apply__deltas") (Term.Var 0)) (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Book.takes") (Term.Var 1)))) Term.Efq))) (Term.Mat "None" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Bytes» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Bytes",
    (Term.Typ (Term.Lab "Q2")),
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Client.module» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Client.module",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")),
    (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Incremental_2f_Engine_2f_spec_3a_Host.join") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Client.pieces") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Client.pieces» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Client.pieces",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Targets_2f_Wasm_2f_Link_2f_impl_3a_Piece")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Targets_2f_Wasm_2f_Link_2f_impl_3a_Piece")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Client.pieces") (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Incremental_2f_Engine_2f_spec_3a_Host.pieces") (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Reply.pieces") (Term.Var 2))) (Term.Var 0)))) Term.Efq))))) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Cmd.book» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Cmd.book",
    (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Cmd") (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Book") (Term.Ref "Session_2f_Server_2f_spec_3a_Book"))),
    (Term.Prj (Term.Mat "Session_2f_Server_2f_core_3a_Cmd.load" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Book.loaded") (Term.App Quan.Q1 (Term.Ref "Book_2f_impl_3a_Book.read") (Term.Var 1))) (Term.Var 0))) Term.Efq))) (Term.Mat "Session_2f_Server_2f_core_3a_Cmd.upsert" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Book.upserted") (Term.App Quan.Q1 (Term.Ref "Book_2f_impl_3a_Book.read") (Term.Var 1))) (Term.Var 0))) Term.Efq))) (Term.Mat "Session_2f_Server_2f_core_3a_Cmd.remove" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Incremental_2f_impl_3a_Book.apply__deltas") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Incremental_2f_impl_3a_DefDelta.remove") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Var 0)))))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Cmd.is__compile» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Cmd.is__compile",
    (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Cmd") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Session_2f_Server_2f_core_3a_Cmd.compile" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Cmd.is__halt» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Cmd.is__halt",
    (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Cmd") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Session_2f_Server_2f_core_3a_Cmd.halt" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Cmd.is__quiet» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Cmd.is__quiet",
    (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Cmd") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Session_2f_Server_2f_core_3a_Cmd.next" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Mat "Session_2f_Server_2f_core_3a_Cmd.log" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Compile» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Compile",
    (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes"),
    (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Letter") (Term.Ref "U32.lit67")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Letter» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Letter",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Var 0))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Live.replies» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Live.replies",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_core_3a_Live") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Prj (Term.Mat "Session_2f_Server_2f_core_3a_Do" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Live.replies") (Term.Var 2)) (Term.App Quan.Q1 (Term.Var 0) (Term.Var 3))) (Term.Lab "()")))) Term.Efq))))) (Term.Mat "Session_2f_Server_2f_core_3a_End" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Live.replies") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Session_2f_Server_2f_core_3a_End") (Term.Lab "()"))) (Term.Lab "()")))) Term.Efq) Term.Efq))) Term.Efq))))) (Term.Mat "Nil" (Term.Mat "()" (Term.Prj (Term.Mat "Session_2f_Server_2f_core_3a_Do" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq))))) (Term.Mat "Session_2f_Server_2f_core_3a_End" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) Term.Efq) Term.Efq))) Term.Efq) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Log» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Log",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Letter") (Term.Ref "U32.lit71")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Letter") (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Side.letter") (Term.Var 1))) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Lab "()")))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Names» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Names",
    (Term.Typ (Term.Lab "Q2")),
    (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Names.are__in» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Names.are__in",
    (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Names") (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Names") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Names.have") (Term.Var 0)) (Term.Var 2))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Names.are__in") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Names.have» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Names.have",
    (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Names") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Name.is__eq") (Term.Var 2)) (Term.Var 0))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Names.have") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Next» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Next",
    (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes"),
    (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Letter") (Term.Ref "U32.lit78")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Number.of» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Number.of",
    (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.Ref "U32"))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.add") (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.to__u32") (Term.Var 3))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.add") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.shln") (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.to__u32") (Term.Var 2))) (Form.nat 8))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.add") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.shln") (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.to__u32") (Term.Var 1))) (Form.nat 16))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.shln") (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.to__u32") (Term.Var 0))) (Form.nat 24))))))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Pieces.read» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Pieces.read",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Targets_2f_Wasm_2f_Link_2f_impl_3a_Piece")))),
    (Term.Prj (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q2 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Let Quan.Q2 (Term.App Quan.Q1 (Term.Ref "U32.to__nat") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Number.of") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Targets_2f_Wasm_2f_Link_2f_impl_3a_Piece") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.to__u32") (Term.Var 10)) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Number.of") (Term.Var 9)) (Term.Var 8)) (Term.Var 7)) (Term.Var 6)) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.take") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 1)) (Term.Var 0)) (Term.Lab "()"))))) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Pieces.read") (Term.Var 11)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.drop") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 1)) (Term.Var 0))) (Term.Lab "()"))))) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq)))))))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))))) Term.Efq))) (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Program.has» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Program.has",
    (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home") (Term.All Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Object_2f_impl_3a_Obj") (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known") (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Book") (Term.Ref "Bool"))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Walk.has") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_shared_2f_walk_3a_Program.walk.qvvvv_1") (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Defs.of") (Term.Var 0))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Object_2f_impl_3a_Obj.homes") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Link_2f_impl_3a_Runtime.with") (Term.Var 2)) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Start.funs") (Term.Var 1)))) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Build_2f_impl_3a_Book") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Defs.of") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()")))))) (Term.Var 3)))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Replies.are__done» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Replies.are__done",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Reply.is__last") (Term.Var 0)) Term.Efq) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Mat "()" (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Replies.are__done") (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))) Term.Efq) Term.Efq))))) Term.Efq)))))) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Replies.are__small» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Replies.are__small",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Nat.fits") (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.length") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 1)))) (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Replies.are__small") (Term.Var 0))) Term.Efq))))) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Replies.last» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Replies.last",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")),
    (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.default") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.last") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Var 0))) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Reply.is__last» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Reply.is__last",
    (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes") (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.to__u32") (Term.Var 1))) (Term.Ref "U32.lit77")) Term.Efq))))) (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Reply.pieces» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Reply.pieces",
    (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Targets_2f_Wasm_2f_Link_2f_impl_3a_Piece"))),
    (Term.Prj (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Reply.pieces.if") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.to__u32") (Term.Var 1))) (Term.Ref "U32.lit84"))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.is__eq") (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.to__u32") (Term.Var 1))) (Term.Ref "U32.lit77")))) (Term.Var 0)) Term.Efq))))) (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Reply.pieces.if» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Reply.pieces.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Targets_2f_Wasm_2f_Link_2f_impl_3a_Piece")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Pieces.read") (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.length") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Var 0))) (Term.Var 0))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))) Term.Efq) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Requests.again» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Requests.again",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Compile") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Compile") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Work") (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))) (Term.Lab "()"))))) (Term.Lab "()"))))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Requests.are__quiet» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Requests.are__quiet",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Cmd.is__quiet") (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_impl_3a_Cmd.read") (Term.Var 1)))) (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.are__quiet") (Term.Var 0))) Term.Efq))))) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Requests.book» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Requests.book",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Book") (Term.Ref "Session_2f_Server_2f_spec_3a_Book"))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.book") (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Cmd.book") (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_impl_3a_Cmd.read") (Term.Var 2))) (Term.Var 0)))) Term.Efq))))) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Requests.have__compile» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Requests.have__compile",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or") (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Cmd.is__compile") (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_impl_3a_Cmd.read") (Term.Var 1)))) (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.have__compile") (Term.Var 0))) Term.Efq))))) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Requests.have__halt» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Requests.have__halt",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Ref "Bool")),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.or") (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Cmd.is__halt") (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_impl_3a_Cmd.read") (Term.Var 1)))) (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.have__halt") (Term.Var 0))) Term.Efq))))) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Requests.keep» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Requests.keep",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Names") (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Book") (Term.Typ (Term.Lab "Q2"))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Ref "Unit"))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Let Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_impl_3a_Cmd.read") (Term.Var 3)) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q2")) (Term.Lab "Q2")) (Term.Eql (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Cmd.is__halt") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Ref "Bool"))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q2")) (Term.Lab "Q2")) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Book.keeps") (Term.Var 3)) (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Cmd.book") (Term.Var 1)) (Term.Var 2)))) (Term.Lam Quan.Q0 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.keep") (Term.Var 5)) (Term.Var 4)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Cmd.book") (Term.Var 2)) (Term.Var 3)))))))))) Term.Efq))))) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Requests.log» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Requests.log",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Compile") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Log") (Term.Var 1)) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()"))))) (Term.Lab "()"))))))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Requests.whole» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Requests.whole",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q1 (Term.Ref "Nat") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Compile") (Term.Tup Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "List.replicate") (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Var 0)) (Term.Ref "Session_2f_Server_2f_spec_3a_Next")) (Term.Lab "()"))))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Server.replies» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Server.replies",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Own") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Live.replies") (Term.Var 0)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_impl_3a_Live.run") (Term.Var 4)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_impl_3a_Server.open") (Term.Var 3)) (Term.Var 2))) (Term.Var 1))) Term.Efq))))) Term.Efq)))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Server.serves» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Server.serves",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Own") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Server.replies") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.length") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Var 0))) (Term.Var 3))) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Side.letter» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Side.letter",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "U32")),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Ref "U32.lit118") Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Ref "U32.lit99") Term.Efq) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Side.of» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Side.of",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "Compiler_2f_Native_2f_impl_3a_Side")),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Side.value") (Term.Lab "()")) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Side.call") (Term.Lab "()")) Term.Efq) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Tells» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Tells",
    (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes") (Term.All Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Object_2f_impl_3a_Obj") (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known") (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Book") (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Side") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Typ (Term.Lab "Q2")))))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Either") (Term.Lab "Q2")) (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q2")) (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q2")) (Term.Lab "Q2")) (Term.Eql (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q0 (Term.Ref "Compiler_2f_Names_2f_impl_3a_Trie.get") (Term.Ref "Book_2f_impl_3a_Def")) (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Defs.of") (Term.Var 3))) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q2")) (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Compiler_2f_Drive_2f_impl_3a_Choice")))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q2")) (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_spec_3a_Log.Perm") (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Targets_2f_shared_2f_walk_3a_Out.log") (Term.Ref "Targets_2f_Wasm_2f_Object_2f_impl_3a_Obj")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Known.out") (Term.Var 6)) (Term.Var 4)) (Term.Var 2)))) (Term.Var 0))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q2")) (Term.Lab "Q2")) (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_spec_3a_Known.replay") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Known.fresh") (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Var 6))) (Term.Var 5)) (Term.Var 1)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Some") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Targets_2f_shared_2f_walk_3a_Out.obj") (Term.Ref "Targets_2f_Wasm_2f_Object_2f_impl_3a_Obj")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Known.out") (Term.Var 7)) (Term.Var 5)) (Term.Var 3))) (Term.Lab "()"))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe") (Term.Lab "Q2")) (Term.Ref "Targets_2f_Wasm_2f_Object_2f_impl_3a_Obj")))) (Term.Lam Quan.Q0 (Term.Eql (Term.Var 10) (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_impl_3a_Reply.put") (Term.Tup Quan.Q1 (Term.Lab "Session_2f_Server_2f_core_3a_Reply.log") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()")))) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes"))))))))))))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Sigma") (Term.Lab "Q2")) (Term.Lab "Q2")) (Term.Eql (Term.Var 5) (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_impl_3a_Reply.put") (Term.Tup Quan.Q1 (Term.Lab "Session_2f_Server_2f_core_3a_Reply.unknown") (Term.Lab "()"))) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes"))) (Term.Lam Quan.Q0 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Program.has") (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Home.def") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))) (Term.Var 5)) (Term.Var 4)) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Ref "Bool"))))))))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Used» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Used",
    (Term.All Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Object_2f_impl_3a_Obj") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Book") (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known")))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Used.if") (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Maybe.is__some") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Book.module") (Term.Var 2)) (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Defs.of") (Term.Var 0))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Known.fresh") (Term.Var 1)) (Term.Var 0))))) (Term.Var 1)) (Term.Var 0))))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Used.if» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Used.if",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Book") (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Known.fresh") (Term.Var 1)) (Term.Var 0)))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Known.fresh") (Term.Tup Quan.Q1 (Term.Lab "Zero") (Term.Lab "()"))) (Term.Var 0)))) Term.Efq) Term.Efq))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Walk.has» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Walk.has",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Targets_2f_shared_2f_walk_3a_Walk") (Term.Ref "Compiler_2f_Build_2f_impl_3a_Book")) (Term.Ref "Targets_2f_Wasm_2f_Object_2f_impl_3a_Obj")) (Term.All Quan.Q1 (Term.Ref "Compiler_2f_Native_2f_impl_3a_Home") (Term.Ref "Bool"))),
    (Term.Prj (Term.Mat "Targets_2f_shared_2f_walk_3a_Walk" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.Ref "Targets_2f_shared_2f_walk_3a_Homes.has") (Term.App Quan.Q0 (Term.Ref "Targets_2f_shared_2f_walk_3a_Seen") (Term.Ref "Targets_2f_Wasm_2f_Object_2f_impl_3a_Obj"))) (Term.Var 0)) (Term.Var 4))) Term.Efq))))))))))) Term.Efq)),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Work» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Work",
    (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes"),
    (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Letter") (Term.Ref "U32.lit87")) (Term.Tup Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")) (Term.Lab "()")))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_Work.is__new» : Def :=
  ⟨"Session_2f_Server_2f_spec_3a_Work.is__new",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_impl_3a_Made")) (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Names") (Term.All Quan.Q2 (Term.Ref "Targets_2f_Wasm_2f_Object_2f_impl_3a_Obj") (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known") (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Book") (Term.Ref "Bool")))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Prj (Term.Mat "Session_2f_Server_2f_impl_3a_Made" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q2 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.Lam Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q1 (Term.Ref "Bool.not") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Bool.and") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Names.have") (Term.Var 3)) (Term.Var 8))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Program.has") (Term.Tup Quan.Q1 (Term.Lab "Compiler_2f_Native_2f_impl_3a_Home.def") (Term.Tup Quan.Q1 (Term.Var 9) (Term.Tup Quan.Q1 (Term.Var 8) (Term.Lab "()"))))) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Work.is__new") (Term.Var 4)) (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0))))))) Term.Efq))) Term.Efq))))))))))) Term.Efq))) Term.Efq))),
    false⟩

def «serverVersion.Shared_2f_ctrl_3a_If.qv_3» : Def :=
  ⟨"Shared_2f_ctrl_3a_If.qv_3",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Session_2f_Server_2f_core_3a_Cmd")) (Term.All Quan.Q1 (Term.All Quan.Q1 (Term.Ref "Unit") (Term.Ref "Session_2f_Server_2f_core_3a_Cmd")) (Term.Ref "Session_2f_Server_2f_core_3a_Cmd")))),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Var 0) (Term.Tup Quan.Q1 (Term.Lab "Unit") (Term.Lab "()"))))) Term.Efq) Term.Efq))),
    false⟩

def «serverVersion.Shared_2f_shared_3a_Byte.to__u32» : Def :=
  ⟨"Shared_2f_shared_3a_Byte.to__u32",
    (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8)) (Term.Ref "U32")),
    (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Word.pad") (Form.nat 8)) (Form.nat 24)) (Term.Var 0)) (Term.Lab "()")))),
    false⟩

def «serverVersion.Shared_2f_shared_3a_Word.pad» : Def :=
  ⟨"Shared_2f_shared_3a_Word.pad",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word") (Term.Var 1)) (Term.App Quan.Q1 (Term.Ref "Word") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Nat.add") (Term.Var 2)) (Term.Var 1)))))),
    (Term.Prj (Term.Mat "Zero" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Word.zero") (Term.Var 1)))) Term.Efq) (Term.Mat "Succ" (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Prj (Term.Mat "WCon" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Tup Quan.Q1 (Term.Lab "WCon") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Word.pad") (Term.Var 3)) (Term.Var 2)) (Term.Var 0)) (Term.Lab "()")))) Term.Efq))))) Term.Efq))) Term.Efq))) Term.Efq))),
    false⟩

def «serverVersion.Shared_2f_wire_3a_Bool.byte» : Def :=
  ⟨"Shared_2f_wire_3a_Bool.byte",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.Ref "U32")),
    (Term.Prj (Term.Mat "True" (Term.Mat "()" (Term.Ref "U32.lit1") Term.Efq) (Term.Mat "False" (Term.Mat "()" (Term.Ref "U32.lit0") Term.Efq) Term.Efq))),
    false⟩

def «serverVersion.Shared_2f_wire_3a_Put» : Def :=
  ⟨"Shared_2f_wire_3a_Put",
    (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_shared_3a_Byte.from__u32") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))),
    false⟩

def «serverVersion.Shared_2f_wire_3a_Put.bool» : Def :=
  ⟨"Shared_2f_wire_3a_Put.bool",
    (Term.All Quan.Q1 (Term.Ref "Bool") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put") (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Bool.byte") (Term.Var 1))) (Term.Var 0)))),
    false⟩

def «serverVersion.Shared_2f_wire_3a_Put.lp» : Def :=
  ⟨"Shared_2f_wire_3a_Put.lp",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put.lp.fin") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put.lp.rev") (Term.Var 1)) (Term.Ref "U32.lit0")) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) (Term.Var 0)))),
    false⟩

def «serverVersion.Shared_2f_wire_3a_Put.lp.cat» : Def :=
  ⟨"Shared_2f_wire_3a_Put.lp.cat",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Var 0)) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put.lp.cat") (Term.Var 1)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq))))) Term.Efq))),
    false⟩

def «serverVersion.Shared_2f_wire_3a_Put.lp.fin» : Def :=
  ⟨"Shared_2f_wire_3a_Put.lp.fin",
    (Term.All Quan.Q1 (Term.Ref "Shared_2f_wire_3a_PutLp") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Prj (Term.Mat "Shared_2f_wire_3a_PutLp" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Shared_2f_wire_3a_Put.u32") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put.lp.cat") (Term.Var 1)) (Term.Var 0)))) Term.Efq))))) Term.Efq)),
    false⟩

def «serverVersion.Shared_2f_wire_3a_Put.lp.rev» : Def :=
  ⟨"Shared_2f_wire_3a_Put.lp.rev",
    (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.All Quan.Q1 (Term.Ref "U32") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Ref "Shared_2f_wire_3a_PutLp")))),
    (Term.Prj (Term.Mat "Nil" (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.Tup Quan.Q1 (Term.Lab "Shared_2f_wire_3a_PutLp") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))))) Term.Efq) (Term.Mat "Con" (Term.Prj (Term.Lam Quan.Q1 (Term.Prj (Term.Lam Quan.Q1 (Term.Mat "()" (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put.lp.rev") (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.add") (Term.Var 1)) (Term.Ref "U32.lit1"))) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()"))))))) Term.Efq))))) Term.Efq))),
    false⟩

def «serverVersion.Shared_2f_wire_3a_Put.u32» : Def :=
  ⟨"Shared_2f_wire_3a_Put.u32",
    (Term.All Quan.Q2 (Term.Ref "U32") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))))),
    (Term.Lam Quan.Q2 (Term.Lam Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put") (Term.Var 1)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.shrn") (Term.Var 1)) (Form.nat 8))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.shrn") (Term.Var 1)) (Form.nat 16))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_Put") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "U32.shrn") (Term.Var 1)) (Form.nat 24))) (Term.Var 0))))))),
    false⟩

def «serverVersion.Shared_2f_wire_3a_PutLp» : Def :=
  ⟨"Shared_2f_wire_3a_PutLp",
    (Term.Typ (Term.Lab "Q2")),
    (Term.Sig Quan.Q1 (Term.Enu ["Shared_2f_wire_3a_PutLp"]) (Term.App Quan.Q1 (Term.Ref "Shared_2f_wire_3a_PutLp.arms") (Term.Var 0))),
    false⟩

def «serverVersion.Shared_2f_wire_3a_PutLp.arms» : Def :=
  ⟨"Shared_2f_wire_3a_PutLp.arms",
    (Term.All Quan.Q1 (Term.Enu ["Shared_2f_wire_3a_PutLp"]) (Term.Typ (Term.Lab "Q2"))),
    (Term.Mat "Shared_2f_wire_3a_PutLp" (Term.Sig Quan.Q1 (Term.Ref "U32") (Term.Sig Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.Enu ["()"]))) Term.Efq),
    false⟩

def «serverVersion.Targets_2f_Wasm_2f_Build_2f_impl_3a_Known.fresh» : Def :=
  ⟨"Targets_2f_Wasm_2f_Build_2f_impl_3a_Known.fresh",
    (Term.All Quan.Q1 (Term.Ref "Nat") (Term.All Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Book_2f_impl_3a_Def")) (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known"))),
    (Term.Lam Quan.Q1 (Term.Lam Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Known.of.qv_1") (Term.Var 1)) (Term.Var 0)))),
    false⟩

def «serverVersion.U32.lit4294967295» : Def :=
  ⟨"U32.lit4294967295",
    (Term.Ref "U32"),
    (Term.Tup Quan.Q1 (Term.Lab "U32") (Term.Tup Quan.Q1 (bits 32 4294967295) (Term.Lab "()"))),
    false⟩

def «serverVersion.Session_2f_Server_2f_spec_3a_a__client__has__the__fresh__module» : String × Term :=
  ("Session_2f_Server_2f_spec_3a_a__client__has__the__fresh__module",
    (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Own") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.have__compile") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Replies.are__done") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Server.replies") (Term.Var 3)) (Term.Var 5)) (Term.Var 4)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Compile") (Term.Tup Quan.Q1 (Term.Var 1) (Term.Lab "()"))))))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Replies.are__small") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Server.replies") (Term.Var 4)) (Term.Var 6)) (Term.Var 5)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Var 3)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Compile") (Term.Tup Quan.Q1 (Term.Var 2) (Term.Lab "()"))))))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.Eql (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Client.module") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Server.replies") (Term.Var 5)) (Term.Var 7)) (Term.Var 6)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List.append") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Con") (Term.Tup Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Compile") (Term.Tup Quan.Q1 (Term.Var 3) (Term.Lab "()"))))))) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Book.build") (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Own.runtime") (Term.Var 7))) (Term.Var 6)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.book") (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")))))))))))

def «serverVersion.Session_2f_Server_2f_spec_3a_a__module__has__a__last__part» : String × Term :=
  ("Session_2f_Server_2f_spec_3a_a__module__has__a__last__part",
    (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Own") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.have__halt") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Ref "Bool")) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Exists") (Term.Ref "Nat")) (Term.Lam Quan.Q0 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Replies.are__done") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Server.serves") (Term.Var 3)) (Term.Var 5)) (Term.Var 4)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.whole") (Term.Var 2)) (Term.Var 0)))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool"))))))))))

def «serverVersion.Session_2f_Server_2f_spec_3a_the__server__tells__the__log» : String × Term :=
  ("Session_2f_Server_2f_spec_3a_the__server__tells__the__log",
    (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Own") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.have__halt") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.are__quiet") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.Ref "Bool") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.App Quan.Q1 (Term.Ref "Word") (Form.nat 8))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Tells") (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Replies.last") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Server.serves") (Term.Var 6)) (Term.Var 8)) (Term.Var 7)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.log") (Term.Var 5)) (Term.Var 3)) (Term.Var 1)) (Term.Var 0))))) (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Own.runtime") (Term.Var 8))) (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Used") (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Own.runtime") (Term.Var 8))) (Term.Var 7)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.book") (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.book") (Term.Var 5)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Side.of") (Term.Var 1))) (Term.Var 0))))))))))))

def «serverVersion.Session_2f_Server_2f_spec_3a_an__untouched__group__is__not__optimized__again» : String × Term :=
  ("Session_2f_Server_2f_spec_3a_an__untouched__group__is__not__optimized__again",
    (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Own") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.have__halt") (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "False") (Term.Lab "()")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_spec_3a_Names") (Term.All Quan.Q1 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Book.is__apart") (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.book") (Term.Var 2)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) (Term.Var 0)) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool")) (Term.All Quan.Q2 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Term.All Quan.Q1 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.keep") (Term.Var 0)) (Term.Var 2)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.book") (Term.Var 4)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Exists") (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "List") (Term.Lab "Q2")) (Term.Ref "Session_2f_Server_2f_impl_3a_Made"))) (Term.Lam Quan.Q0 (Term.App Quan.Q0 (Term.App Quan.Q0 (Term.Ref "Exists") (Term.Eql (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Replies.last") (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Server.serves") (Term.Var 7)) (Term.Var 9)) (Term.Var 8)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.again") (Term.Var 6)) (Term.Var 2)))) (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_impl_3a_Reply.put") (Term.Tup Quan.Q1 (Term.Lab "Session_2f_Server_2f_core_3a_Reply.made") (Term.Tup Quan.Q1 (Term.Var 0) (Term.Lab "()")))) (Term.Ref "Session_2f_Server_2f_spec_3a_Bytes"))) (Term.Lam Quan.Q0 (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Work.is__new") (Term.Var 1)) (Term.Var 5)) (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Own.runtime") (Term.Var 10))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Known.fresh") (Term.Var 9)) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.book") (Term.Var 7)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()"))))) (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Requests.book") (Term.Var 7)) (Term.Tup Quan.Q1 (Term.Lab "Nil") (Term.Lab "()")))) (Term.Tup Quan.Q1 (Term.Lab "True") (Term.Lab "()")) (Term.Ref "Bool"))))))))))))))))

def «serverVersion.Session_2f_Server_2f_proof_3a_serves.same» : String × Term :=
  ("Session_2f_Server_2f_proof_3a_serves.same",
    (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Compiler_2f_Build_2f_impl_3a_Own") (Term.All Quan.Q2 (Term.Ref "Nat") (Term.All Quan.Q2 (Term.Ref "Session_2f_Server_2f_proofs_2f_after_3a_List.of") (Term.Eql (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Server.serves") (Term.Var 4)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.App Quan.Q2 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.App Quan.Q1 (Term.Ref "Session_2f_Server_2f_spec_3a_Server.serves") (Term.Var 3)) (Term.Var 2)) (Term.Var 1)) (Term.Var 0)) (Term.Ref "Session_2f_Server_2f_proofs_2f_after_3a_List.of"))))))))

def serverVersion : List Def :=
  [«serverVersion.Compiler_2f_Native_2f_impl_3a_Nat.fits»,
   «serverVersion.Session_2f_Server_2f_core_3a_Choices.put»,
   «serverVersion.Session_2f_Server_2f_core_3a_Cmd»,
   «serverVersion.Session_2f_Server_2f_core_3a_Cmd.arms»,
   «serverVersion.Session_2f_Server_2f_core_3a_Cmd.log.read»,
   «serverVersion.Session_2f_Server_2f_core_3a_Cmd.of»,
   «serverVersion.Session_2f_Server_2f_core_3a_Cmd.read»,
   «serverVersion.Session_2f_Server_2f_core_3a_Live»,
   «serverVersion.Session_2f_Server_2f_core_3a_Live.arms»,
   «serverVersion.Session_2f_Server_2f_core_3a_Live.run.qvvvvv_1»,
   «serverVersion.Session_2f_Server_2f_core_3a_Made.put.fields»,
   «serverVersion.Session_2f_Server_2f_core_3a_Mades.put.qvv_2»,
   «serverVersion.Session_2f_Server_2f_core_3a_Reply»,
   «serverVersion.Session_2f_Server_2f_core_3a_Reply.arms»,
   «serverVersion.Session_2f_Server_2f_core_3a_Reply.put.qvv_2»,
   «serverVersion.Session_2f_Server_2f_core_3a_Side.byte»,
   «serverVersion.Session_2f_Server_2f_core_3a_Side.read»,
   «serverVersion.Session_2f_Server_2f_impl_3a_Cmd.read»,
   «serverVersion.Session_2f_Server_2f_impl_3a_Live.run»,
   «serverVersion.Session_2f_Server_2f_impl_3a_Made»,
   «serverVersion.Session_2f_Server_2f_impl_3a_Made.arms»,
   «serverVersion.Session_2f_Server_2f_impl_3a_Made.put»,
   «serverVersion.Session_2f_Server_2f_impl_3a_Mades.put»,
   «serverVersion.Session_2f_Server_2f_impl_3a_Reply.put»,
   «serverVersion.Session_2f_Server_2f_impl_3a_Server.session.qvvv_1»,
   «serverVersion.Session_2f_Server_2f_proofs_2f_after_3a_List.of»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Book»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Book.found»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Book.is__apart»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Book.keeps»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Book.loaded»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Book.takes»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Book.upserted»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Bytes»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Client.module»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Client.pieces»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Cmd.book»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Cmd.is__compile»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Cmd.is__halt»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Cmd.is__quiet»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Compile»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Letter»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Live.replies»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Log»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Names»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Names.are__in»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Names.have»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Next»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Number.of»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Pieces.read»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Program.has»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Replies.are__done»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Replies.are__small»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Replies.last»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Reply.is__last»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Reply.pieces»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Reply.pieces.if»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Requests.again»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Requests.are__quiet»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Requests.book»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Requests.have__compile»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Requests.have__halt»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Requests.keep»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Requests.log»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Requests.whole»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Server.replies»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Server.serves»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Side.letter»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Side.of»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Tells»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Used»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Used.if»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Walk.has»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Work»,
   «serverVersion.Session_2f_Server_2f_spec_3a_Work.is__new»,
   «serverVersion.Shared_2f_ctrl_3a_If.qv_3»,
   «serverVersion.Shared_2f_shared_3a_Byte.to__u32»,
   «serverVersion.Shared_2f_shared_3a_Word.pad»,
   «serverVersion.Shared_2f_wire_3a_Bool.byte»,
   «serverVersion.Shared_2f_wire_3a_Put»,
   «serverVersion.Shared_2f_wire_3a_Put.bool»,
   «serverVersion.Shared_2f_wire_3a_Put.lp»,
   «serverVersion.Shared_2f_wire_3a_Put.lp.cat»,
   «serverVersion.Shared_2f_wire_3a_Put.lp.fin»,
   «serverVersion.Shared_2f_wire_3a_Put.lp.rev»,
   «serverVersion.Shared_2f_wire_3a_Put.u32»,
   «serverVersion.Shared_2f_wire_3a_PutLp»,
   «serverVersion.Shared_2f_wire_3a_PutLp.arms»,
   «serverVersion.Targets_2f_Wasm_2f_Build_2f_impl_3a_Known.fresh»,
   «serverVersion.U32.lit4294967295»]
