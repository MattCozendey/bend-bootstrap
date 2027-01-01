# rt_box.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ./told_own_rt_kit.bend as RkQTz
import ../../../../../Compiler/Select/proofs/own/rt_box.bend as MeTz
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/rt_box.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../../Compiler/Select/proofs/own/sim_atoms.bend as SaQ

def box.code(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +k: List<&2, Word(8n)>, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +n: Nat, +lw: {Nv.Wds.length(ws) == n : Nat}, +len: {Fl.Val.length(vs) == n : Nat},
  +few: Gc.And(Gc.Le(1n, n), Gc.Le(n, 15n)), +room: Ss.Here.room(h, n), +data: {Nt.Wd.all_data(ws) == Fl.Val.is_data.go(vs, True{}) : Bool}, +holds: SsQ.Here.all(own9, h, Re.Val.tree(vs, True{}), ws), +p: Nat) ->
  SsQTz.Gives(own9, x, n, h, Re.Tree.of(Fl.Val.ctor{k, vs}), Nt.Ins.run(p, Nt.Ins.cell{Nt.Cell.ctor{k, n}, Sl.Exp.locs(n, 0n, Nil{}), Nt.Ins.ret{Nt.Exp.loc{n}}}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x))):
  (some, most) = few
  +m = Nv.Wds.length(ws)
  +mn = Equal.sym(Nat, m, n, lw)
  %lw : SsQTz.Gives(own9, x, _, h, Re.Tree.of(Fl.Val.ctor{k, vs}), Nt.Ins.run(p, Nt.Ins.cell{Nt.Cell.ctor{k, _}, Sl.Exp.locs(_, 0n, Nil{}), Nt.Ins.ret{Nt.Exp.loc{_}}}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x)))
  RkQTz.cell.last(own9, x, fine, p, Nt.Cell.ctor{k, m}, Sl.Exp.locs(m, 0n, Nil{}), m, ws, h, live, ws, Re.Val.tree(vs, True{}), Re.Tree.of(Fl.Val.ctor{k, vs}), MeTz.locs.all(own9, h, ws), holds, Unit{},
    ({==}, ((%mn : Gc.Le(1n, _); some), (%mn : Gc.Le(_, 15n); most))), (%mn : Ss.Here.room(h, _); room),
    Me9.box.tree(k, vs, ws, m, Equal.trans(Nat, Fl.Val.length(vs), n, m, len, mn), (%mn : Gc.Le(1n, _); some), data), +w => Se.get.last(ws, w))

def SsQTz.box(own9, x, fine, h, live, k, vs, boxed, all, room, good, ws, holds, n):
  +s = Nt.Special.of(k)
  +m = Ss.Box.takes(s)
  +lw = Equal.trans(Nat, Nv.Wds.length(ws), Fl.Val.length(vs), m, SaQ.all.length(own9, h, vs, ws, Rk.held.of(vs, good), holds), all)
  %Equal.sym(Nat, Fl.Val.length(vs), m, all) : SsQTz.Gives(own9, x, _, h, Re.Tree.of(Fl.Val.ctor{k, vs}), SsQ.Helper.run(own9, x, n, Sl.Rt.box(s), ws, h))
  RkQTz.gives.eq(own9, x, m, h, Re.Tree.of(Fl.Val.ctor{k, vs}), SsQ.Helper.run(own9, x, n, Sl.Rt.box(s), ws, h), Nt.Ins.run(n, Nt.Ins.cell{Nt.Cell.ctor{k, m}, Sl.Exp.locs(m, 0n, Nil{}), Nt.Ins.ret{Nt.Exp.loc{m}}}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x)),
    Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.box(s)}, m, Nt.Ins.cell{Nt.Cell.ctor{k, m}, Sl.Exp.locs(m, 0n, Nil{}), Nt.Ins.ret{Nt.Exp.loc{m}}}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), Me9.box.fun(x, k, s, Me9.box.name(k, boxed), boxed),
      (%Equal.sym(Nat, Nv.Wds.length(ws), m, lw) : Ss.T(Nat.is_eq(m, _)); K.eq.refl(m))),
    box.code(own9, x, fine, h, live, k, vs, ws, m, lw, all, Me9.takes.few(s), (%all : Ss.Here.room(h, _); room), SaQ.all.data(own9, h, vs, ws, good, holds), holds, n))
