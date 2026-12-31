# sim_take.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../../../Compiler/Select/proofs/sim_atoms.bend as Sa
import ../../../../../Compiler/Select/proofs/sim_op.bend as So
import ./since.bend as Nw
import ../closed.bend as Cl

def cell.any(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +here: Ss.Here.live(x, h), +ys: List<&2, Nt.Wd>, -zs: Gc.Tree, -p: Nt.Res -> Data, +exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ys} : Maybe<&2, List<&2, Nt.Wd>>}, made: Sh.Made.here(x, h, t, ys, zs),
  go: @+w: Nt.Wd -> @+j: Ss.Here -> Ss.Here.live(x, j) -> Ss.Here.after(List.length(&2, Nt.Wd, ys), h, j) -> Nw.Since(x, h, j) -> Ss.Here.holds(j, Gc.Tree.cell{t, Nt.Cell.is_data(t, ys), zs}, w) -> p(Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(j), gs))) -> p(Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), gs)):
  match made:
    case Tuple{+w, Tuple{+j, Tuple{+g, Tuple{live, Tuple{+after, holds}}}}}:
      %Equal.sym(Nt.Res, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), gs), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(j), gs), Sr.run.cell(n, t, es, c, ls, Ss.Here.state(h), gs, ys, w, Ss.Here.state(j), exps, g)) : p(_)
      go(w, j, live, after, Nw.one(x, List.length(&2, Nt.Wd, ys), h, j, after, Nw.cell(x, fine, h, here, t, ys, w, j, g)), holds)

def frame(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +f: Nt.Fn, +k: Nt.Exp, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +fs: List<&2, Fl.Frame>, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +v: Fl.Val, +ea: Nt.Exp, +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), -p: Nt.Res -> Data,
  go: @+w: Nt.Wd -> @+j: Ss.Here -> Ss.Here.live(x, j) -> Ss.Here.after(3n, h, j) -> Nw.Since(x, h, j) -> Ss.Here.holds(j, Re.Frames.tree(Con{Fl.Frame{f, Fl.Val.con{v, Fl.Val.nil{}}}, fs}), w) -> p(Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(j), gs))) -> p(Nt.Ins.run(n, Rt.Frame(f, k, ea, c), ls, Ss.Here.state(h), gs)):
  cell.any(gs, x, fine, n, Nt.Cell.frame{}, [Rt.W(Nt.Wd.hdr{3n, f}), k, ea], c, ls, h, live, [Nt.Wd.hdr{3n, f}, wk, Sv.Val.word(v, i)], Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{3n, f}}, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}}}, p,
    Sc.exps.con(h, Rt.W(Nt.Wd.hdr{3n, f}), [k, ea], ls, Nt.Wd.hdr{3n, f}, [wk, Sv.Val.word(v, i)], Se.exp.imm(h, Nt.Wd.hdr{3n, f}, ls), Sc.exps.con(h, k, [ea], ls, wk, [Sv.Val.word(v, i)], gk, Sc.exps.one(h, ea, ls, Sv.Val.word(v, i), g))),
    Sh.cell(x, fine, h, live, Nt.Cell.frame{}, [Nt.Wd.hdr{3n, f}, wk, Sv.Val.word(v, i)], Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{3n, f}}, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}}},
      Sa.all.con(h, Gc.Tree.leaf{Nt.Wd.hdr{3n, f}}, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}}, Nt.Wd.hdr{3n, f}, [wk, Sv.Val.word(v, i)], Sp.leaf.here(h, Nt.Wd.hdr{3n, f}, {==}), So.all.two(h, Re.Frames.tree(fs), Re.Tree.of(v), wk, Sv.Val.word(v, i), hk, holds)),
      So.frame.shape(3n, f, [wk, Sv.Val.word(v, i)], 3n, {==}, {==}, {==}, {==}), room), go)
