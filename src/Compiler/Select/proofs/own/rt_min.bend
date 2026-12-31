# rt_min.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../rt_min.bend as Me9
import ./rt_kit.bend as RkQ
import ./sim_pt.bend as SpQ
import ../../../../Eval/impl.bend as El
import ../../../Flow/impl.bend as Fl
import ../../../Native/impl.bend as Nt
import ../../../../Book/impl.bend as Bk
import ../rel.bend as Re
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_val.bend as SvQ
import ../sim_pt.bend as Sp
import ../rt_kit.bend as Rk
import ../../impl.bend as Sl
import ../../../Runtime/impl.bend as Rt

def min.gives(+own9: Ow.Own, p: Maybe<Bk.Quan>, q: Maybe<Bk.Quan>, +x: Ss.Fix, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h)) -> SsQ.Gives.maybe(own9, x, 0n, h, Me9.Meet.val(p, q), Nt.Res.ret{Me9.Meet.word(p, q), Ss.Here.state(h)}):
  match p q:
    case Some{+a} Some{+b}:
      +k = El.Quan.name(El.Quan.min(a, b))
      RkQ.gives.old(own9, x, 0n, h, Re.Tree.of(Fl.Val.lab{k}), Nt.Wd.lab{k}, live, SpQ.flat.holds(own9, Fl.Val.lab{k}, h, {==}))
    case Some{_} None{}:
      (Ss.Here.state(h), {==})
    case None{} _:
      (Ss.Here.state(h), {==})

def SsQ.min(own9, x, fine, h, live, a, b, one, two, v, w, ha, hb, n):
  +e = Equal.trans(Nt.Res, Ss.Helper.run(x, n, Sl.Rt.min(), [v, w], h), Nt.Ins.run(n, Rt.Min.of(Rt.Quans()), [v, w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.ret{Me9.Meet.word(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans())), Ss.Here.state(h)},
    Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.min()}, 2n, Rt.Min.of(Rt.Quans()), [v, w], Ss.Here.state(h), Ss.Fix.fs(x), Me9.min.found(x), {==}),
    Me9.of.run(Rt.Quans(), n, a, b, v, w, h, Ss.Fix.fs(x), Me9.tested(Rt.Quans(), a, v, one, SvQ.tree.word(own9, Re.Tree.of(a), h, v, Sp.tree.value(a), ha)), Me9.tested(Rt.Quans(), b, w, two, SvQ.tree.word(own9, Re.Tree.of(b), h, w, Sp.tree.value(b), hb))))
  %Equal.sym(Maybe<&2, Fl.Val>, Ss.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})), Me9.Meet.val(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans())), Me9.flow.min(a, b)) : SsQ.Gives.maybe(own9, x, 0n, h, _, Ss.Helper.run(x, n, Sl.Rt.min(), [v, w], h))
  %Equal.sym(Nt.Res, Ss.Helper.run(x, n, Sl.Rt.min(), [v, w], h), Nt.Res.ret{Me9.Meet.word(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans())), Ss.Here.state(h)}, e) : SsQ.Gives.maybe(own9, x, 0n, h, Me9.Meet.val(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans())), _)
  min.gives(own9, Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans()), x, h, live)
