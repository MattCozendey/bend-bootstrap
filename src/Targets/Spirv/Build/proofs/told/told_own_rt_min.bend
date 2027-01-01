# rt_min.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ./told_own_rt_kit.bend as RkQTz
import ../../../../../Book/impl.bend as Bk
import ../../../../../Eval/impl.bend as El
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/rt_min.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/own/rt_min.bend as MeTz
import ../../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_val.bend as SvQ

def min.gives(+own9: Ow.Own, p: Maybe<Bk.Quan>, q: Maybe<Bk.Quan>, +x: Ss.Fix, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h)) -> SsQTz.Gives.maybe(own9, x, 0n, h, Me9.Meet.val(p, q), Nt.Res.ret{Me9.Meet.word(p, q), SsQ.Here.state(own9, h)}):
  match p q:
    case Some{+a} Some{+b}:
      +k = El.Quan.name(El.Quan.min(a, b))
      RkQTz.gives.old(own9, x, 0n, h, Re.Tree.of(Fl.Val.lab{k}), Nt.Wd.lab{k}, live, SpQ.flat.holds(own9, Fl.Val.lab{k}, h, {==}))
    case Some{_} None{}:
      (SsQ.Here.state(own9, h), {==})
    case None{} _:
      (SsQ.Here.state(own9, h), {==})

def SsQTz.min(own9, x, fine, h, live, a, b, one, two, v, w, ha, hb, n):
  +e = Equal.trans(Nt.Res, SsQ.Helper.run(own9, x, n, Sl.Rt.min(), [v, w], h), Nt.Ins.run(n, Rt.Min.of(Rt.Quans()), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Res.ret{Me9.Meet.word(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans())), SsQ.Here.state(own9, h)},
    Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.min()}, 2n, Rt.Min.of(Rt.Quans()), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), Me9.min.found(x), {==}),
    MeTz.of.run(own9, Rt.Quans(), n, a, b, v, w, h, Ss.Fix.fs(x), Me9.tested(Rt.Quans(), a, v, one, SvQ.tree.word(own9, Re.Tree.of(a), h, v, Sp.tree.value(a), ha)), Me9.tested(Rt.Quans(), b, w, two, SvQ.tree.word(own9, Re.Tree.of(b), h, w, Sp.tree.value(b), hb))))
  %Equal.sym(Maybe<&2, Fl.Val>, Ss.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})), Me9.Meet.val(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans())), Me9.flow.min(a, b)) : SsQTz.Gives.maybe(own9, x, 0n, h, _, SsQ.Helper.run(own9, x, n, Sl.Rt.min(), [v, w], h))
  %Equal.sym(Nt.Res, SsQ.Helper.run(own9, x, n, Sl.Rt.min(), [v, w], h), Nt.Res.ret{Me9.Meet.word(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans())), SsQ.Here.state(own9, h)}, e) : SsQTz.Gives.maybe(own9, x, 0n, h, Me9.Meet.val(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans())), _)
  min.gives(own9, Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans()), x, h, live)
