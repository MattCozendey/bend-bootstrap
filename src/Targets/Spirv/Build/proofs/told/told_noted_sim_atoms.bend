# sim_atoms.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ./told_own_sim_spec.bend as SsQTz
import ./told_noted_sim_end.bend as Sn9Q0Tz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../lane_tops.bend as Tp
import ./told_own_sim_heap.bend as ShQTz
import ./told_noted_sim_spec.bend as Ss9Q0Tz
import ./told_noted_sim_test.bend as St9Q0Tz
import ./told_lane_since.bend as NwQTz
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../noted/proofs_leg_run.bend as Lr0
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../lane/since.bend as NwQ
import ./told_lane_new.bend as NwTz
import ../lanes_now.bend as N

def bind.point(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(a, room)), +v: Fl.Val, +i: Ss.Here, live: SsQTz.Here.live(own9, x, i), after: SsQ.Here.after(own9, a, Sp.Pt.h(pt), i), +w: Nt.Wd,
  +holds: SsQ.Here.holds(own9, i, Re.Tree.of(v), w), good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, Sp.Pt.value(Sp.Pt.local(pt, w, i), Sp.Pt.loc(pt), v)):
  +p1 = Sp.Pt.local(pt, w, i)
  ih(Sp.Pt.value(p1, Sp.Pt.loc(pt), v), SpQ0Tz.at.value(own9, top9, x, room, p1, SpQ0Tz.at.local(own9, top9, x, a, room, pt, at, w, i, live, after), Sp.Pt.loc(pt), v, SpQ0Tz.at.last(own9, top9, x, Nat.add(a, room), pt, at, w, i, Re.Tree.of(v), holds), good))

def cell.use(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -y: Nat, -k: Nat, +n: Nat, -s: Fl.Step, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +here: SsQTz.Here.live(own9, x, h), +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, -zs: Gc.Tree,
  exps: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, made: ShQTz.Made.here(own9, x, h, t, ws, zs),
  go: @+w: Nt.Wd -> @+i: Ss.Here -> SsQTz.Here.live(own9, x, i) -> SsQ.Here.after(own9, Nv.Wds.length(ws), h, i) -> SsQ.Here.holds(own9, i, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w) ->
    Ss9Q0Tz.Ends(own9, top9, gs, i, x, y, k, n, s, Lg.Log(t, w, Lg.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs)))) -> Ss9Q0Tz.Ends(own9, top9, gs, h, x, y, k, n, s, Lg.run(n, Nt.Ins.cell{t, es, c}, ls, SsQ.Here.state(own9, h), fs)):
  match made:
    case Tuple{+w, Tuple{+i, Tuple{+g, Tuple{live, Tuple{+after, holds}}}}}:
      St9Q0Tz.ends.same(own9, top9, gs, h, x, y, k, n, s, Lg.run(n, Nt.Ins.cell{t, es, c}, ls, SsQ.Here.state(own9, h), fs), Lg.Log(t, w, Lg.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs)), Lr0.run.cell(n, t, es, c, ls, SsQ.Here.state(own9, h), fs, ws, w, SsQ.Here.state(own9, i), exps, g), Sn9Q0Tz.ends.since(own9, top9, gs, h, i, x, y, k, n, s, Lg.Log(t, w, Lg.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs)), NwQ.one(own9, x, Nv.Wds.length(ws), h, i, after, NwQTz.cell(own9, x, fine, h, here, t, ws, w, i, g)), go(w, i, live, after, holds)))

def cell.frame(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -y: Nat, -k: Nat, +n: Nat, -s: Fl.Step, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +here: SsQTz.Here.live(own9, x, h), +fs: List<&2, Nt.Fun>, +h0: Nt.Wd, +wk: Nt.Wd, +rest: List<&2, Nt.Wd>, +zs: Gc.Tree, +f: Fl.Frame, +ff: List<&2, Fl.Frame>,
  +il: Tp.Is.lane(own9), +ek: {wk == Tp.Top.word(top9) : Nt.Wd}, +tree: {Gc.Tree.cell{Nt.Cell.frame{}, Nt.Cell.is_data(Nt.Cell.frame{}, Con{h0, Con{wk, rest}}), zs} == Re.Frames.tree(Con{f, ff}) : Gc.Tree},
  exps: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{Con{h0, Con{wk, rest}}} : Maybe<&2, List<&2, Nt.Wd>>}, made: ShQTz.Made.here(own9, x, h, Nt.Cell.frame{}, Con{h0, Con{wk, rest}}, zs),
  go: @+w: Nt.Wd -> @+i: Ss.Here -> SsQTz.Here.live(own9, x, i) -> SsQ.Here.after(own9, Nv.Wds.length(Con{h0, Con{wk, rest}}), h, i) -> SsQ.Here.holds(own9, i, Gc.Tree.cell{Nt.Cell.frame{}, Nt.Cell.is_data(Nt.Cell.frame{}, Con{h0, Con{wk, rest}}), zs}, w) ->
    Ss9Q0Tz.Ends(own9, Tp.Top{w, 1n+Tp.Top.len(top9)}, gs, i, x, y, k, n, s, Lg.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs))) -> Ss9Q0Tz.Ends(own9, top9, gs, h, x, y, k, n, s, Lg.run(n, Nt.Ins.cell{Nt.Cell.frame{}, es, c}, ls, SsQ.Here.state(own9, h), fs)):
  match made:
    case Tuple{+w, Tuple{+i, Tuple{+g, Tuple{+live, Tuple{+after, +holds}}}}}:
      +r = {Lg.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs) : Nt.Res}
      St9Q0Tz.ends.same(own9, top9, gs, h, x, y, k, n, s, Lg.run(n, Nt.Ins.cell{Nt.Cell.frame{}, es, c}, ls, SsQ.Here.state(own9, h), fs), Lg.Log(Nt.Cell.frame{}, w, r), Lr0.run.cell(n, Nt.Cell.frame{}, es, c, ls, SsQ.Here.state(own9, h), fs, Con{h0, Con{wk, rest}}, w, SsQ.Here.state(own9, i), exps, g),
        Sn9Q0Tz.note.ends(own9, top9, gs, h, i, x, y, k, n, s, r, w, NwQ.one(own9, x, Nv.Wds.length(Con{h0, Con{wk, rest}}), h, i, after, NwQTz.cell(own9, x, fine, h, here, Nt.Cell.frame{}, Con{h0, Con{wk, rest}}, w, i, g)), NwTz.cell(own9, x, h, i, Nt.Cell.frame{}, Con{h0, Con{wk, rest}}, w, {==}, here, live, g), f, ff, il, (%tree : SsQ.Here.holds(own9, i, _, w); holds), Equal.trans(Nt.Wd, N.Frame.next(Tp.Here.mem(i), w), wk, Tp.Top.word(top9), Tp.cell.next(own9, h, i, h0, wk, rest, w, g), ek), go(w)(i)(live)(after)(holds)))
