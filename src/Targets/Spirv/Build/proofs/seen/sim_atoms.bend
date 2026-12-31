# sim_atoms.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./sim_end.bend as Sn9Q0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./own_sim_heap.bend as ShQ0
import ./plain_leg_run.bend as Lr0
import ./since.bend as NwQ0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../lane/since.bend as NwQ
import ../lane/sim_end.bend as Sn9Q
import ../lane/sim_spec.bend as Ss9Q
import ../lane/sim_test.bend as St9Q

def bind.point(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(own9, x, pt, Nat.add(a, room)), +v: Fl.Val, +i: Ss.Here, live: SsQ.Here.live(own9, x, i), after: SsQ.Here.after(own9, a, Sp.Pt.h(pt), i), +w: Nt.Wd,
  +holds: SsQ.Here.holds(own9, i, Re.Tree.of(v), w), good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn9Q0.Continue(own9, gs, x, n, d, room)) -> Sn9Q0.Sim(own9, gs, x, n, d, Sp.Pt.value(Sp.Pt.local(pt, w, i), Sp.Pt.loc(pt), v)):
  +p1 = Sp.Pt.local(pt, w, i)
  ih(Sp.Pt.value(p1, Sp.Pt.loc(pt), v), SpQ.at.value(own9, x, room, p1, SpQ.at.local(own9, x, a, room, pt, at, w, i, live, after), Sp.Pt.loc(pt), v, SpQ.at.last(own9, x, Nat.add(a, room), pt, at, w, i, Re.Tree.of(v), holds), good))

def cell.use(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -y: Nat, -k: Nat, +n: Nat, -s: Fl.Step, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +here: SsQ.Here.live(own9, x, h), +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, -zs: Gc.Tree,
  exps: {Gv9.State.exps(own9, SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, made: ShQ0.Made.here(own9, x, h, t, ws, zs),
  go: @+w: Nt.Wd -> @+i: Ss.Here -> SsQ.Here.live(own9, x, i) -> SsQ.Here.after(own9, Nv.Wds.length(ws), h, i) -> SsQ.Here.holds(own9, i, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w) ->
    Ss9Q.Ends(own9, gs, i, x, y, k, n, s, Gv9.Leg.run(own9, n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs))) -> Ss9Q.Ends(own9, gs, h, x, y, k, n, s, Gv9.Leg.run(own9, n, Nt.Ins.cell{t, es, c}, ls, SsQ.Here.state(own9, h), fs)):
  match made:
    case Tuple{+w, Tuple{+i, Tuple{+g, Tuple{live, Tuple{+after, holds}}}}}:
      St9Q.ends.same(own9, gs, h, x, y, k, n, s, Gv9.Leg.run(own9, n, Nt.Ins.cell{t, es, c}, ls, SsQ.Here.state(own9, h), fs), Gv9.Leg.run(own9, n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs), Lr0.run.cell(own9, n, t, es, c, ls, SsQ.Here.state(own9, h), fs, ws, w, SsQ.Here.state(own9, i), exps, g), Sn9Q.ends.since(own9, gs, h, i, x, y, k, n, s, Gv9.Leg.run(own9, n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs), NwQ.one(own9, x, Nv.Wds.length(ws), h, i, after, NwQ0.cell(own9, x, fine, h, here, t, ws, w, i, g)), go(w, i, live, after, holds)))
