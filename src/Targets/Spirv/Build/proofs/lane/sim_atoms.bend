# sim_atoms.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ../../../../../Compiler/Select/proofs/alive/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/alive/sim_spec.bend as SsQ
import ./sim_end.bend as Sn9Q
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/alive/sim_heap.bend as ShQ
import ./sim_spec.bend as Ss9Q
import ./sim_test.bend as St9Q
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Native/proofs/view.bend as Nv

def bind.point(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, Nat.add(a, room)), +v: Fl.Val, +i: Ss.Here, live: SsQ.Here.live(x, i), after: Ss.Here.after(a, Sp.Pt.h(pt), i), +w: Nt.Wd,
  +holds: Ss.Here.holds(i, Re.Tree.of(v), w), good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn9Q.Continue(gs, x, n, d, room)) -> Sn9Q.Sim(gs, x, n, d, Sp.Pt.value(Sp.Pt.local(pt, w, i), Sp.Pt.loc(pt), v)):
  +p1 = Sp.Pt.local(pt, w, i)
  ih(Sp.Pt.value(p1, Sp.Pt.loc(pt), v), SpQ.at.value(x, room, p1, SpQ.at.local(x, a, room, pt, at, w, i, live, after), Sp.Pt.loc(pt), v, SpQ.at.last(x, Nat.add(a, room), pt, at, w, i, Re.Tree.of(v), holds), good))

def cell.use(+gs: Cl.Funs(), -x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, -s: Fl.Step, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, -zs: Gc.Tree,
  exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, made: ShQ.Made.here(x, h, t, ws, zs),
  go: @+w: Nt.Wd -> @+i: Ss.Here -> SsQ.Here.live(x, i) -> Ss.Here.after(Nv.Wds.length(ws), h, i) -> Ss.Here.holds(i, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w) ->
    Ss9Q.Ends(gs, x, y, k, n, s, Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(i), fs))) -> Ss9Q.Ends(gs, x, y, k, n, s, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), fs)):
  match made:
    case Tuple{+w, Tuple{+i, Tuple{g, Tuple{live, Tuple{after, holds}}}}}:
      St9Q.ends.same(gs, x, y, k, n, s, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(i), fs), Sr.run.cell(n, t, es, c, ls, Ss.Here.state(h), fs, ws, w, Ss.Here.state(i), exps, g), go(w, i, live, after, holds))
