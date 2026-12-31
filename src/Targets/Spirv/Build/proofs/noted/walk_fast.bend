# walk_fast.bend, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py

import Base
import ./sim_spec.bend as Ss9Q0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/walk_fast.bend as Own9
import ../../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ./sim_end.bend as Sn9Q0
import ./proofs_leg_run.bend as Lr0
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../lane/sim_spec.bend as Ss9Q
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../lane_tops.bend as Tp
import ../../../../../Compiler/Native/proofs/checked.bend as Ck

def ends.back(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, +j: Nat, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, +t: Fl.Step, +d: Fl.Code, +w: Fl.Val, +js: List<&2, Fl.Frame>, -r: Nt.Res, +e: {Fl.State.run(j, Ss.Fix.bs(x), t) == Fl.Step.next{Fl.State{d, w, js}} : Fl.Step}, +up: Ss.Above(j, Ss.Fix.bs(x), t, Ss.Step.frames(t)),
  h: Ss9Q0.Ends(own9, top9, gs, h0, x, b, k, n, Fl.Step.next{Fl.State{d, w, js}}, r)) -> Ss9Q0.Ends(own9, top9, gs, h0, x, b, k, n, t, r):
  match h:
    case Inl{(+i, f)}:
      Inl{(Nat.add(j, i), Own9.run.back(j, i, Ss.Fix.bs(x), t, Fl.Step.next{Fl.State{d, w, js}}, Fl.Step.wrong{}, e, f))}
    case Inr{Inl{((+i, f), g)}}:
      Inr{Inl{((Nat.add(j, i), Own9.run.back(j, i, Ss.Fix.bs(x), t, Fl.Step.next{Fl.State{d, w, js}}, Fl.Step.stuck{}, e, f)), g)}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{(s, (Inl{g}, z9))}}}}:
      Inr{Inr{Inr{Inl{(s, (Inl{g}, z9))}}}}
    case Inr{Inr{Inr{Inl{(s, (Inr{(+i, (+v, (f, g)))}, z9))}}}}:
      Inr{Inr{Inr{Inl{(s, (Inr{(Nat.add(j, i), (v, (Own9.run.back(j, i, Ss.Fix.bs(x), t, Fl.Step.next{Fl.State{d, w, js}}, Fl.Step.next{v}, e, f), g)))}, z9))}}}}
    case Inr{Inr{Inr{Inr{(+i, (+s, (c, (p, (f, g)))))}}}}:
      Inr{Inr{Inr{Inr{(Nat.add(j, i), (s, (c, (p, (Ph.path.on(j, i, Ss.Fix.bs(x), t, d, w, js, s, e, up, f), g)))))}}}}

def more.end(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +t: Fl.Step, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, a: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, g: Ss.Ends.more(Nd.Enough(x), p, Ss9Q.Helper.run(own9, gs, x, p, u, ws, h)), +uq: {Ck.Among(Lg.Helpers(), u) == True{} : Bool}) ->
  Ss9Q0.Ends(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, 1n+p, t, Lg.run(1n+p, Nt.Ins.call{u, es, d}, ls, SsQ.Here.state(own9, h), gs)):
  (r, l) = g
  Sn9Q0.ends.more(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, 1n+p, t, Lg.run(1n+p, Nt.Ins.call{u, es, d}, ls, SsQ.Here.state(own9, h), gs), Lr0.run.call(p, u, es, d, ls, SsQ.Here.state(own9, h), gs, ws, Nt.Res.more{}, a, r, uq), l)
