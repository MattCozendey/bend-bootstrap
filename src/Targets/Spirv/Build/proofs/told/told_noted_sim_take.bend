# sim_take.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ./told_own_sim_heap.bend as ShQTz
import ./told_lane_since.bend as NwQTz
import ./told_lane_new.bend as NwTz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../noted/proofs_leg_run.bend as Lr0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../lane_new.bend as Nw
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/own/sim_atoms.bend as SaQ
import ../../../../../Compiler/Select/proofs/own/sim_call.bend as ScQ
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../../Compiler/Select/proofs/sim_op.bend as So
import ../../../../../Compiler/Select/proofs/own/sim_op.bend as SoQ
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv

def cell.any(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +here: SsQTz.Here.live(own9, x, h), +ys: List<&2, Nt.Wd>, -zs: Gc.Tree, -p: Nt.Res -> Data, +some: Gc.Le(1n, List.length(&2, Nt.Wd, ys)), +exps: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ys} : Maybe<&2, List<&2, Nt.Wd>>}, made: ShQTz.Made.here(own9, x, h, t, ys, zs),
  go: @+w: Nt.Wd -> @+j: Ss.Here -> SsQTz.Here.live(own9, x, j) -> SsQ.Here.after(own9, List.length(&2, Nt.Wd, ys), h, j) -> NwQ.Since(own9, x, h, j) -> Nw.Fresh(own9, h, w) -> SsQ.Here.holds(own9, j, Gc.Tree.cell{t, Nt.Cell.is_data(t, ys), zs}, w) -> p(Lg.Log(t, w, Lg.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, j), gs)))) -> p(Lg.run(n, Nt.Ins.cell{t, es, c}, ls, SsQ.Here.state(own9, h), gs)):
  match made:
    case Tuple{+w, Tuple{+j, Tuple{+g, Tuple{+live, Tuple{+after, holds}}}}}:
      %Equal.sym(Nt.Res, Lg.run(n, Nt.Ins.cell{t, es, c}, ls, SsQ.Here.state(own9, h), gs), Lg.Log(t, w, Lg.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, j), gs)), Lr0.run.cell(n, t, es, c, ls, SsQ.Here.state(own9, h), gs, ys, w, SsQ.Here.state(own9, j), exps, g)) : p(_)
      go(w, j, live, after, NwQ.one(own9, x, List.length(&2, Nt.Wd, ys), h, j, after, NwQTz.cell(own9, x, fine, h, here, t, ys, w, j, g)), NwTz.cell(own9, x, h, j, t, ys, w, some, here, live, g), holds)

def frame(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 3n), +f: Nt.Fn, +k: Nt.Exp, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +fs: List<&2, Fl.Frame>, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +v: Fl.Val, +ea: Nt.Exp, +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), -p: Nt.Res -> Data,
  go: @+w: Nt.Wd -> @+j: Ss.Here -> SsQTz.Here.live(own9, x, j) -> SsQ.Here.after(own9, 3n, h, j) -> NwQ.Since(own9, x, h, j) -> Nw.Fresh(own9, h, w) -> SsQ.Here.holds(own9, j, Re.Frames.tree(Con{Fl.Frame{f, Fl.Val.con{v, Fl.Val.nil{}}}, fs}), w) -> p(Lg.Log(Nt.Cell.frame{}, w, Lg.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, j), gs)))) -> p(Lg.run(n, Rt.Frame(f, k, ea, c), ls, SsQ.Here.state(own9, h), gs)):
  cell.any(own9, gs, x, fine, n, Nt.Cell.frame{}, [Rt.W(Nt.Wd.hdr{3n, f}), k, ea], c, ls, h, live, [Nt.Wd.hdr{3n, f}, wk, Sv.Val.word(v, i)], Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{3n, f}}, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}}}, p, {==},
    ScQ.exps.con(own9, h, Rt.W(Nt.Wd.hdr{3n, f}), [k, ea], ls, Nt.Wd.hdr{3n, f}, [wk, Sv.Val.word(v, i)], SeQ.exp.imm(own9, h, Nt.Wd.hdr{3n, f}, ls), ScQ.exps.con(own9, h, k, [ea], ls, wk, [Sv.Val.word(v, i)], gk, ScQ.exps.one(own9, h, ea, ls, Sv.Val.word(v, i), g))),
    ShQTz.cell(own9, x, fine, h, live, Nt.Cell.frame{}, [Nt.Wd.hdr{3n, f}, wk, Sv.Val.word(v, i)], Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{3n, f}}, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}}},
      SaQ.all.con(own9, h, Gc.Tree.leaf{Nt.Wd.hdr{3n, f}}, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}}, Nt.Wd.hdr{3n, f}, [wk, Sv.Val.word(v, i)], SpQ.leaf.here(own9, h, Nt.Wd.hdr{3n, f}, {==}), SoQ.all.two(own9, h, Re.Frames.tree(fs), Re.Tree.of(v), wk, Sv.Val.word(v, i), hk, holds)), SgQ.fresh(own9, Gc.Tree.leaf{Nt.Wd.hdr{3n, f}}, Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}, fs, gf),
      So.frame.shape(3n, f, [wk, Sv.Val.word(v, i)], 3n, {==}, {==}, {==}, {==}), room), go)
