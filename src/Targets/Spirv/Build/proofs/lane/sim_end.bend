# sim_end.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as Ss9Q
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../shared/roles/proofs/any/sim_end.bend as Me9
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_end.bend as Own9
import ../../../../../Compiler/Select/proofs/alive/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/alive/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/alive/sim_end.bend as Own9Q

def ends.wrong(+gs: Cl.Funs(), -x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -s: Fl.State, -r: Nt.Res, e: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.wrong{} : Fl.Step}) -> Ss9Q.Ends(gs, x, b, k, n, Fl.Step.next{s}, r):
  Inl{(1n, e)}

def ends.stuck(+gs: Cl.Funs(), -x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -s: Fl.State, -r: Nt.Res, +t: Nt.State, e: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.stuck{} : Fl.Step},
  g: {r == Nt.Res.ret{Nt.Status.none(), t} : Nt.Res}) -> Ss9Q.Ends(gs, x, b, k, n, Fl.Step.next{s}, r):
  Inr{Inl{((1n, e), Inl{(t, g)})}}

def ends.more(+gs: Cl.Funs(), -x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -t: Fl.Step, -r: Nt.Res, g: {r == Nt.Res.more{} : Nt.Res}, l: Gc.Lt(n, b)) -> Ss9Q.Ends(gs, x, b, k, n, t, r):
  Inr{Inr{Inl{(g, l)}}}

def ends.step(+gs: Cl.Funs(), +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, +s: Fl.State, -r: Nt.Res, +l: Ph.Inner(s), h: Ss9Q.Ends(gs, x, b, k, n, Fl.State.step(Ss.Fix.bs(x), s), r)) -> Ss9Q.Ends(gs, x, b, k, n, Fl.Step.next{s}, r):
  match h:
    case Inl{(+i, e)}:
      Inl{(1n+i, e)}
    case Inr{Inl{((+i, e), g)}}:
      Inr{Inl{((1n+i, e), g)}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{(g, Inl{l})}}}}:
      Inr{Inr{Inr{Inl{(g, Inl{l})}}}}
    case Inr{Inr{Inr{Inl{(g, Inr{(+i, (+u, (e, l)))})}}}}:
      Inr{Inr{Inr{Inl{(g, Inr{(1n+i, (u, (e, l)))})}}}}
    case Inr{Inr{Inr{Inr{(+i, (+u, (+c, (+p, (e, g)))))}}}}:
      Inr{Inr{Inr{Inr{(1n+i, (u, (c, (p, (Ph.step(Ss.Fix.bs(x), i, s, u, l, e), g)))))}}}}

def ends.go(+gs: Cl.Funs(), +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, +s: Fl.State, +l: Ph.Inner(s), -t: Fl.Step, -r: Nt.Res, -q: Nt.Res, e: {Fl.State.step(Ss.Fix.bs(x), s) == t : Fl.Step}, g: {r == q : Nt.Res},
  h: Ss9Q.Ends(gs, x, b, k, n, t, q)) -> Ss9Q.Ends(gs, x, b, k, n, Fl.Step.next{s}, r):
  %Equal.sym(Nt.Res, r, q, g) : Ss9Q.Ends(gs, x, b, k, n, Fl.Step.next{s}, _)
  ends.step(gs, x, b, k, n, s, q, l, (%Equal.sym(Fl.Step, Fl.State.step(Ss.Fix.bs(x), s), t, e) : Ss9Q.Ends(gs, x, b, k, n, _, q); h))

def Sim(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Fl.Code, +p: Sp.Pt) -> Data:
  Ss9Q.Ends(gs, x, Own9.Code.steps(x), 1n, n, Own9.Pt.step(p, c), Me9.Pt.run(gs, x, p, n, Own9.Pt.code(p, c)))

def Pt.goal(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, d: Fl.Code, +p: Sp.Pt, v: Fl.Val, i: Nt.Ins) -> Data:
  Ss9Q.Ends(gs, x, Own9.Code.steps(x), 1n, n, Own9.Pt.next(p, d, v), Me9.Pt.run(gs, x, p, n, i))

def Continue(+gs: Cl.Funs(), +x: Ss.Fix, n: Nat, d: Fl.Code, room: Nat) -> Type:
  @+q: Sp.Pt -> SpQ.At(x, q, room) -> Sim(gs, x, n, d, q)
