# rt_box.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ./rt_kit.bend as RkQ
import ../rt_box.bend as Me9
import ../../impl.bend as Sl
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../sim_env.bend as Se
import ../../../Native/proofs/view.bend as Nv
import ../rt_kit.bend as Rk
import ../../../../Shared/proofs/kit.bend as K
import ../sim_atoms.bend as Sa
import ./sim_env.bend as SeQ
import ./sim_atoms.bend as SaQ

def box.code(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +k: List<&2, Word(8n)>, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +n: Nat, +lw: {Nv.Wds.length(ws) == n : Nat}, +len: {Fl.Val.length(vs) == n : Nat},
  +few: Gc.And(Gc.Le(1n, n), Gc.Le(n, 15n)), +room: Ss.Here.room(h, n), +data: {Nt.Wd.all_data(ws) == Fl.Val.is_data.go(vs, True{}) : Bool}, +holds: Ss.Here.all(h, Re.Val.tree(vs, True{}), ws), +p: Nat) ->
  SsQ.Gives(x, n, h, Re.Tree.of(Fl.Val.ctor{k, vs}), Nt.Ins.run(p, Nt.Ins.cell{Nt.Cell.ctor{k, n}, Sl.Exp.locs(n, 0n, Nil{}), Nt.Ins.ret{Nt.Exp.loc{n}}}, ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  (some, most) = few
  +m = Nv.Wds.length(ws)
  +mn = Equal.sym(Nat, m, n, lw)
  %lw : SsQ.Gives(x, _, h, Re.Tree.of(Fl.Val.ctor{k, vs}), Nt.Ins.run(p, Nt.Ins.cell{Nt.Cell.ctor{k, _}, Sl.Exp.locs(_, 0n, Nil{}), Nt.Ins.ret{Nt.Exp.loc{_}}}, ws, Ss.Here.state(h), Ss.Fix.fs(x)))
  RkQ.cell.last(x, fine, p, Nt.Cell.ctor{k, m}, Sl.Exp.locs(m, 0n, Nil{}), m, ws, h, live, ws, Re.Val.tree(vs, True{}), Re.Tree.of(Fl.Val.ctor{k, vs}), Me9.locs.all(h, ws), holds,
    ({==}, ((%mn : Gc.Le(1n, _); some), (%mn : Gc.Le(_, 15n); most))), (%mn : Ss.Here.room(h, _); room),
    Me9.box.tree(k, vs, ws, m, Equal.trans(Nat, Fl.Val.length(vs), n, m, len, mn), (%mn : Gc.Le(1n, _); some), data), +w => Se.get.last(ws, w))

def SsQ.box(x, fine, h, live, k, vs, boxed, all, room, good, ws, holds, n):
  +s = Nt.Special.of(k)
  +m = Ss.Box.takes(s)
  +lw = Equal.trans(Nat, Nv.Wds.length(ws), Fl.Val.length(vs), m, Sa.all.length(h, vs, ws, Rk.held.of(vs, good), holds), all)
  %Equal.sym(Nat, Fl.Val.length(vs), m, all) : SsQ.Gives(x, _, h, Re.Tree.of(Fl.Val.ctor{k, vs}), Ss.Helper.run(x, n, Sl.Rt.box(s), ws, h))
  RkQ.gives.eq(x, m, h, Re.Tree.of(Fl.Val.ctor{k, vs}), Ss.Helper.run(x, n, Sl.Rt.box(s), ws, h), Nt.Ins.run(n, Nt.Ins.cell{Nt.Cell.ctor{k, m}, Sl.Exp.locs(m, 0n, Nil{}), Nt.Ins.ret{Nt.Exp.loc{m}}}, ws, Ss.Here.state(h), Ss.Fix.fs(x)),
    Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.box(s)}, m, Nt.Ins.cell{Nt.Cell.ctor{k, m}, Sl.Exp.locs(m, 0n, Nil{}), Nt.Ins.ret{Nt.Exp.loc{m}}}, ws, Ss.Here.state(h), Ss.Fix.fs(x), Me9.box.fun(x, k, s, Me9.box.name(k, boxed), boxed),
      (%Equal.sym(Nat, Nv.Wds.length(ws), m, lw) : Ss.T(Nat.is_eq(m, _)); K.eq.refl(m))),
    box.code(x, fine, h, live, k, vs, ws, m, lw, all, Me9.takes.few(s), (%all : Ss.Here.room(h, _); room), Sa.all.data(h, vs, ws, good, holds), holds, n))
