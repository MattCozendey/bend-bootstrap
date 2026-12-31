# rt_min.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ../rt_min.bend as Me9
import ./rt_kit.bend as RkQ
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../sim_pt.bend as Sp
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../../../../Eval/impl.bend as El
import ../../../../Book/impl.bend as Bk
import ../../impl.bend as Sl
import ../../../Runtime/impl.bend as Rt
import ../rt_kit.bend as Rk
import ../sim_val.bend as Sv
import ./sim_pt.bend as SpQ

def min.gives(p: Maybe<Bk.Quan>, q: Maybe<Bk.Quan>, +x: Ss.Fix, +h: Ss.Here, +live: SsQ.Here.live(x, h)) -> SsQ.Gives.maybe(x, 0n, h, Me9.Meet.val(p, q), Nt.Res.ret{Me9.Meet.word(p, q), Ss.Here.state(h)}):
  match p q:
    case Some{+a} Some{+b}:
      +k = El.Quan.name(El.Quan.min(a, b))
      RkQ.gives.old(x, 0n, h, Re.Tree.of(Fl.Val.lab{k}), Nt.Wd.lab{k}, live, Sp.flat.holds(Fl.Val.lab{k}, h, {==}))
    case Some{_} None{}:
      (Ss.Here.state(h), {==})
    case None{} _:
      (Ss.Here.state(h), {==})

def SsQ.min(x, fine, h, live, a, b, one, two, v, w, ha, hb, n):
  +e = Equal.trans(Nt.Res, Ss.Helper.run(x, n, Sl.Rt.min(), [v, w], h), Nt.Ins.run(n, Rt.Min.of(Rt.Quans()), [v, w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.ret{Me9.Meet.word(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans())), Ss.Here.state(h)},
    Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.min()}, 2n, Rt.Min.of(Rt.Quans()), [v, w], Ss.Here.state(h), Ss.Fix.fs(x), Me9.min.found(x), {==}),
    Me9.of.run(Rt.Quans(), n, a, b, v, w, h, Ss.Fix.fs(x), Me9.tested(Rt.Quans(), a, v, one, Sv.tree.word(Re.Tree.of(a), h, v, Sp.tree.value(a), ha)), Me9.tested(Rt.Quans(), b, w, two, Sv.tree.word(Re.Tree.of(b), h, w, Sp.tree.value(b), hb))))
  %Equal.sym(Maybe<&2, Fl.Val>, Ss.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})), Me9.Meet.val(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans())), Me9.flow.min(a, b)) : SsQ.Gives.maybe(x, 0n, h, _, Ss.Helper.run(x, n, Sl.Rt.min(), [v, w], h))
  %Equal.sym(Nt.Res, Ss.Helper.run(x, n, Sl.Rt.min(), [v, w], h), Nt.Res.ret{Me9.Meet.word(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans())), Ss.Here.state(h)}, e) : SsQ.Gives.maybe(x, 0n, h, Me9.Meet.val(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans())), _)
  min.gives(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans()), x, h, live)
