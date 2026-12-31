# walk_fast.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./sim_spec.bend as Ss9Q0
import ./plain_leg_run.bend as Lr0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../lane/sim_end.bend as Sn9Q
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane/sim_spec.bend as Ss9Q
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def more.end(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +t: Fl.Step, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, a: {Gv9.State.exps(own9, SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, g: Ss.Ends.more(Nd.Enough(x), p, Ss9Q0.Helper.run(own9, gs, x, p, u, ws, h))) ->
  Ss9Q.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, 1n+p, t, Gv9.Leg.run(own9, 1n+p, Nt.Ins.call{u, es, d}, ls, SsQ.Here.state(own9, h), gs)):
  (r, l) = g
  Sn9Q.ends.more(own9, gs, h, x, Sn.Code.steps(x), 1n, 1n+p, t, Gv9.Leg.run(own9, 1n+p, Nt.Ins.call{u, es, d}, ls, SsQ.Here.state(own9, h), gs), Lr0.run.call(own9, p, u, es, d, ls, SsQ.Here.state(own9, h), gs, ws, Nt.Res.more{}, a, r), l)
