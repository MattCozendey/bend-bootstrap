# sim_atoms.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ./site_end.bend as Sn9
import ./sim_spec.bend as Ss9
import ./sim_test.bend as St9
import ./since.bend as Nw
import ../closed.bend as Cl
import ./site.bend as Kx
import ../../main.bend as Ma

def bind.point(+gs: Kx.Gs, +x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(a, room)), +v: Fl.Val, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(a, Sp.Pt.h(pt), i), +w: Nt.Wd, +holds: Ss.Here.holds(i, Re.Tree.of(v), w), good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn9.Continue(gs, x, n, d, room)) -> Sn9.Sim(gs, x, n, d, Sp.Pt.value(Sp.Pt.local(pt, w, i), Sp.Pt.loc(pt), v)):
  +p1 = Sp.Pt.local(pt, w, i)
  ih(Sp.Pt.value(p1, Sp.Pt.loc(pt), v), Kx.hs(gs), Kx.at.value(gs, x, room, p1, Kx.at.local(gs, x, a, room, pt, at, w, i, live, after), Sp.Pt.loc(pt), v, Sp.at.last(x, Nat.add(a, room), pt, Kx.at0(gs, x, pt, Nat.add(a, room), at), w, i, Re.Tree.of(v), holds), good))

def cell.use(+gs: Kx.Gs, +x: Ss.Fix, +fine: Ss.Fix.fine(x), -y: Nat, -k: Nat, +n: Nat, -s: Fl.Step, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +here: Ss.Here.live(x, h), +fs: Kx.Gs, +ws: List<&2, Nt.Wd>, -zs: Gc.Tree, exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, made: Sh.Made.here(x, h, t, ws, zs), go: @+w: Nt.Wd -> @+i: Ss.Here -> Ss.Here.live(x, i) -> Ss.Here.after(Nv.Wds.length(ws), h, i) -> Ss.Here.holds(i, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w) ->
    Kx.Ends(gs, i, x, y, k, n, s, Kx.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(i), fs)), no: {Kx.Found(fs, t, es) == None{} : Maybe<&2, Ma.Waiter>}) -> Kx.Ends(gs, h, x, y, k, n, s, Kx.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), fs)):
  match made:
    case Tuple{+w, Tuple{+i, Tuple{+g, Tuple{live, Tuple{+after, holds}}}}}:
      St9.ends.same(gs, h, x, y, k, n, s, Kx.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), fs), Kx.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(i), fs), Kx.run.cell(n, t, es, c, ls, Ss.Here.state(h), fs, ws, w, Ss.Here.state(i), exps, g, no), Sn9.ends.since(gs, h, i, x, y, k, n, s, Kx.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(i), fs), Nw.one(x, Nv.Wds.length(ws), h, i, after, Nw.cell(x, fine, h, here, t, ws, w, i, g)), go(w, i, live, after, holds)))


# the same for a frame, whose local can be one that waits
def cell.frame(+gs: Kx.Gs, +x: Ss.Fix, +fine: Ss.Fix.fine(x), -y: Nat, -k: Nat, +n: Nat, -s: Fl.Step, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +here: Ss.Here.live(x, h), +fs: Kx.Gs, +ws: List<&2, Nt.Wd>, -zs: Gc.Tree, exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, made: Sh.Made.here(x, h, t, ws, zs), go: @+w: Nt.Wd -> @+i: Ss.Here -> Ss.Here.live(x, i) -> Ss.Here.after(Nv.Wds.length(ws), h, i) -> Ss.Here.holds(i, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w) ->
    Kx.Ends(gs, i, x, y, k, n, s, Kx.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(i), Kx.Grown(fs, Kx.Len(ls), t, es)))) -> Kx.Ends(gs, h, x, y, k, n, s, Kx.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), fs)):
  match made:
    case Tuple{+w, Tuple{+i, Tuple{+g, Tuple{live, Tuple{+after, holds}}}}}:
      St9.ends.same(gs, h, x, y, k, n, s, Kx.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), fs), Kx.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(i), Kx.Grown(fs, Kx.Len(ls), t, es)), Kx.run.made(n, t, es, c, ls, Ss.Here.state(h), fs, ws, w, Ss.Here.state(i), exps, g), Sn9.ends.since(gs, h, i, x, y, k, n, s, Kx.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(i), Kx.Grown(fs, Kx.Len(ls), t, es)), Nw.one(x, Nv.Wds.length(ws), h, i, after, Nw.cell(x, fine, h, here, t, ws, w, i, g)), go(w, i, live, after, holds)))
