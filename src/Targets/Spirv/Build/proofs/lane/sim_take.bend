# sim_take.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/own/sim_atoms.bend as SaQ
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/own/sim_op.bend as SoQ
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_op.bend as So
import ../../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/own/sim_val.bend as SvQ
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ

def cell.any(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ys: List<&2, Nt.Wd>, -zs: Gc.Tree, -p: Nt.Res -> Data, +exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ys} : Maybe<&2, List<&2, Nt.Wd>>}, made: ShQ.Made.here(own9, x, h, t, ys, zs),
  go: @+w: Nt.Wd -> @+j: Ss.Here -> SsQ.Here.live(own9, x, j) -> SsQ.Here.after(own9, List.length(&2, Nt.Wd, ys), h, j) -> SsQ.Here.holds(own9, j, Gc.Tree.cell{t, Nt.Cell.is_data(t, ys), zs}, w) -> p(Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(j), gs))) -> p(Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), gs)):
  match made:
    case Tuple{+w, Tuple{+j, Tuple{g, Tuple{live, Tuple{after, holds}}}}}:
      %Equal.sym(Nt.Res, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), gs), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(j), gs), Sr.run.cell(n, t, es, c, ls, Ss.Here.state(h), gs, ys, w, Ss.Here.state(j), exps, g)) : p(_)
      go(w, j, live, after, holds)

def frame(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, 3n), +f: Nt.Fn, +k: Nt.Exp, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +fs: List<&2, Fl.Frame>, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +v: Fl.Val, +ea: Nt.Exp, +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), -p: Nt.Res -> Data,
  go: @+w: Nt.Wd -> @+j: Ss.Here -> SsQ.Here.live(own9, x, j) -> SsQ.Here.after(own9, 3n, h, j) -> SsQ.Here.holds(own9, j, Re.Frames.tree(Con{Fl.Frame{f, Fl.Val.con{v, Fl.Val.nil{}}}, fs}), w) -> p(Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(j), gs))) -> p(Nt.Ins.run(n, Rt.Frame(f, k, ea, c), ls, Ss.Here.state(h), gs)):
  cell.any(own9, gs, x, n, Nt.Cell.frame{}, [Rt.W(Nt.Wd.hdr{3n, f}), k, ea], c, ls, h, [Nt.Wd.hdr{3n, f}, wk, Sv.Val.word(v, i)], Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{3n, f}}, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}}}, p,
    Sc.exps.con(h, Rt.W(Nt.Wd.hdr{3n, f}), [k, ea], ls, Nt.Wd.hdr{3n, f}, [wk, Sv.Val.word(v, i)], Se.exp.imm(h, Nt.Wd.hdr{3n, f}, ls), Sc.exps.con(h, k, [ea], ls, wk, [Sv.Val.word(v, i)], gk, Sc.exps.one(h, ea, ls, Sv.Val.word(v, i), g))),
    ShQ.cell(own9, x, fine, h, live, Nt.Cell.frame{}, [Nt.Wd.hdr{3n, f}, wk, Sv.Val.word(v, i)], Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{3n, f}}, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}}},
      SaQ.all.con(own9, h, Gc.Tree.leaf{Nt.Wd.hdr{3n, f}}, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}}, Nt.Wd.hdr{3n, f}, [wk, Sv.Val.word(v, i)], SpQ.leaf.here(own9, h, Nt.Wd.hdr{3n, f}, {==}), SoQ.all.two(own9, h, Re.Frames.tree(fs), Re.Tree.of(v), wk, Sv.Val.word(v, i), hk, holds)),
      So.frame.shape(3n, f, [wk, Sv.Val.word(v, i)], 3n, {==}, {==}, {==}, {==}), room), go)
