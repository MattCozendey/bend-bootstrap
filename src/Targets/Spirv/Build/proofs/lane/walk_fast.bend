# walk_fast.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as Ss9Q
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../../Compiler/Select/proofs/walk_fast.bend as Own9
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ./sim_end.bend as Sn9Q
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../shared/roles/proofs/any/sim_spec.bend as Ss9
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/own/sim_end.bend as SnQ
import ../../../../../Compiler/Select/proofs/own/sim_node.bend as NdQ
import ../../../../../Compiler/Select/proofs/own/walk_fast.bend as Own9Q

def ends.back(+own9: Ow.Own, +gs: Cl.Funs(), +j: Nat, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, +t: Fl.Step, +d: Fl.Code, +w: Fl.Val, +js: List<&2, Fl.Frame>, -r: Nt.Res, +e: {Fl.State.run(j, Ss.Fix.bs(x), t) == Fl.Step.next{Fl.State{d, w, js}} : Fl.Step}, +up: Ss.Above(j, Ss.Fix.bs(x), t, Ss.Step.frames(t)),
  h: Ss9Q.Ends(own9, gs, x, b, k, n, Fl.Step.next{Fl.State{d, w, js}}, r)) -> Ss9Q.Ends(own9, gs, x, b, k, n, t, r):
  match h:
    case Inl{(+i, f)}:
      Inl{(Nat.add(j, i), Own9.run.back(j, i, Ss.Fix.bs(x), t, Fl.Step.next{Fl.State{d, w, js}}, Fl.Step.wrong{}, e, f))}
    case Inr{Inl{((+i, f), g)}}:
      Inr{Inl{((Nat.add(j, i), Own9.run.back(j, i, Ss.Fix.bs(x), t, Fl.Step.next{Fl.State{d, w, js}}, Fl.Step.stuck{}, e, f)), g)}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{(s, Inl{g})}}}}:
      Inr{Inr{Inr{Inl{(s, Inl{g})}}}}
    case Inr{Inr{Inr{Inl{(s, Inr{(+i, (+v, (f, g)))})}}}}:
      Inr{Inr{Inr{Inl{(s, Inr{(Nat.add(j, i), (v, (Own9.run.back(j, i, Ss.Fix.bs(x), t, Fl.Step.next{Fl.State{d, w, js}}, Fl.Step.next{v}, e, f), g)))})}}}}
    case Inr{Inr{Inr{Inr{(+i, (+s, (c, (p, (f, g)))))}}}}:
      Inr{Inr{Inr{Inr{(Nat.add(j, i), (s, (c, (p, (Ph.path.on(j, i, Ss.Fix.bs(x), t, d, w, js, s, e, up, f), g)))))}}}}

def more.end(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +t: Fl.Step, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, a: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, g: Ss.Ends.more(Nd.Enough(x), p, Ss9.Helper.run(gs, x, p, u, ws, h))) ->
  Ss9Q.Ends(own9, gs, x, Sn.Code.steps(x), 1n, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, Ss.Here.state(h), gs)):
  (r, l) = g
  Sn9Q.ends.more(own9, gs, x, Sn.Code.steps(x), 1n, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, Ss.Here.state(h), gs), Sr.run.call(p, u, es, d, ls, Ss.Here.state(h), gs, ws, Nt.Res.more{}, a, r), l)
