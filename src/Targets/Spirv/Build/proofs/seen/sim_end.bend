# sim_end.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_end.bend as Own9
import ../lane/sim_spec.bend as Ss9Q

def Pt.run(+own9: Ow.Own, +gs: Cl.Funs(), x: Ss.Fix, +p: Sp.Pt, n: Nat, i: Nt.Ins) -> Nt.Res:
  Gv9.Leg.run(own9, n, i, Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs)

def Sim(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Fl.Code, +p: Sp.Pt) -> Data:
  Ss9Q.Ends(own9, gs, Sp.Pt.h(p), x, Own9.Code.steps(x), 1n, n, Own9.Pt.step(p, c), Pt.run(own9, gs, x, p, n, Own9.Pt.code(p, c)))

def Pt.goal(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, d: Fl.Code, +p: Sp.Pt, v: Fl.Val, i: Nt.Ins) -> Data:
  Ss9Q.Ends(own9, gs, Sp.Pt.h(p), x, Own9.Code.steps(x), 1n, n, Own9.Pt.next(p, d, v), Pt.run(own9, gs, x, p, n, i))

def Continue(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, n: Nat, d: Fl.Code, room: Nat) -> Type:
  @+q: Sp.Pt -> SpQ.At(own9, x, q, room) -> Sim(own9, gs, x, n, d, q)
