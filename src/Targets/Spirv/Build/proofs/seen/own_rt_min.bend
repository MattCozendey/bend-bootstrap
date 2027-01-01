# rt_min.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./plain_sim_run.bend as Sr0
import ./own_rt_kit.bend as RkQ0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Book/impl.bend as Bk
import ../../../../../Eval/impl.bend as El
import ../../../../../Compiler/Select/proofs/rt_min.bend as Me9
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ./own_sim_spec.bend as SsQ0
import ./plain_rt_kit.bend as Rk0
import ../../../../../Compiler/Select/proofs/own/rt_min.bend as Me0
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_val.bend as SvQ

def ret.imm(+own9: Ow.Own, +n: Nat, +w: Nt.Wd, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>) -> {Gv9.Ins.run(own9, n, Rt.Ret(w), ls, SsQ.Here.state(own9, h), fs) == Nt.Res.ret{w, SsQ.Here.state(own9, h)} : Nt.Res}:
  Sr0.run.ret(own9, n, Nt.Exp.imm{w}, ls, SsQ.Here.state(own9, h), fs, w, RkQ0.exp.imm(own9, h, w, ls))

def with.if(+own9: Ow.Own, b0: Bool, +n: Nat, +p: Bk.Quan, +q: Bk.Quan, +rest: List<&2, Bk.Quan>, -mq: Maybe<Bk.Quan>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, more: {Gv9.Ins.run(own9, n, Rt.Min.with(p, rest), ls, SsQ.Here.state(own9, h), fs) == Nt.Res.ret{Me9.Meet.word(Some{p}, mq), SsQ.Here.state(own9, h)} : Nt.Res}) ->
  {Gv9.Ins.run(own9, n, Sr.Pick(b0, Rt.Ret(Nt.Wd.lab{El.Quan.name(El.Quan.min(p, q))}), Rt.Min.with(p, rest)), ls, SsQ.Here.state(own9, h), fs) == Nt.Res.ret{Me9.Meet.word(Some{p}, El.Quan.read.if(b0, q, mq)), SsQ.Here.state(own9, h)} : Nt.Res}:
  match b0:
    case True{}:
      ret.imm(own9, n, Nt.Wd.lab{El.Quan.name(El.Quan.min(p, q))}, ls, h, fs)
    case False{}:
      more

def with.run(+own9: Ow.Own, qs: List<&2, Bk.Quan>, +n: Nat, +p: Bk.Quan, +b: Fl.Val, +v: Nt.Wd, +w: Nt.Wd, +h: Ss.Here, +fs: List<&2, Nt.Fun>, tb: Me9.Tested(b, w, qs)) ->
  {Gv9.Ins.run(own9, n, Rt.Min.with(p, qs), [v, w], SsQ.Here.state(own9, h), fs) == Nt.Res.ret{Me9.Meet.word(Some{p}, Me9.Find(b, qs)), SsQ.Here.state(own9, h)} : Nt.Res}:
  match qs tb:
    case Nil{} _:
      ret.imm(own9, n, Nt.Wd.none{}, [v, w], h, fs)
    case Con{+q, +rest} Tuple{t, more}:
      +hit = Sv.Is.lab(b, El.Quan.name(q))
      +yes = Rt.Ret(Nt.Wd.lab{El.Quan.name(El.Quan.min(p, q))})
      Equal.trans(Nt.Res, Gv9.Ins.run(own9, n, Rt.Min.with(p, Con{q, rest}), [v, w], SsQ.Here.state(own9, h), fs), Gv9.Ins.run(own9, n, Sr.Pick(hit, yes, Rt.Min.with(p, rest)), [v, w], SsQ.Here.state(own9, h), fs), Nt.Res.ret{Me9.Meet.word(Some{p}, Me9.Find(b, Con{q, rest})), SsQ.Here.state(own9, h)},
        Sr0.run.if(own9, n, hit, Nt.Test.lab{El.Quan.name(q)}, Rt.L(1n), Sl.Exp.any(), yes, Rt.Min.with(p, rest), [v, w], SsQ.Here.state(own9, h), fs, RkQ0.test.one(own9, h, Nt.Test.lab{El.Quan.name(q)}, Rt.L(1n), [v, w], w, hit, RkQ0.exp.loc(own9, h, 1n, [v, w], w, {==}), t)),
        with.if(own9, hit, n, p, q, rest, Me9.Find(b, rest), [v, w], h, fs, with.run(own9, rest, n, p, b, v, w, h, fs, more)))

def of.if(+own9: Ow.Own, a0: Bool, +n: Nat, +p: Bk.Quan, +rest: List<&2, Bk.Quan>, -mp: Maybe<Bk.Quan>, -mq: Maybe<Bk.Quan>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, here: {Gv9.Ins.run(own9, n, Rt.Min.with(p, Rt.Quans()), ls, SsQ.Here.state(own9, h), fs) == Nt.Res.ret{Me9.Meet.word(Some{p}, mq), SsQ.Here.state(own9, h)} : Nt.Res},
  more: {Gv9.Ins.run(own9, n, Rt.Min.of(rest), ls, SsQ.Here.state(own9, h), fs) == Nt.Res.ret{Me9.Meet.word(mp, mq), SsQ.Here.state(own9, h)} : Nt.Res}) -> {Gv9.Ins.run(own9, n, Sr.Pick(a0, Rt.Min.with(p, Rt.Quans()), Rt.Min.of(rest)), ls, SsQ.Here.state(own9, h), fs) == Nt.Res.ret{Me9.Meet.word(El.Quan.read.if(a0, p, mp), mq), SsQ.Here.state(own9, h)} : Nt.Res}:
  match a0:
    case True{}:
      here
    case False{}:
      more

def of.run(+own9: Ow.Own, ps: List<&2, Bk.Quan>, +n: Nat, +a: Fl.Val, +b: Fl.Val, +v: Nt.Wd, +w: Nt.Wd, +h: Ss.Here, +fs: List<&2, Nt.Fun>, ta: Me9.Tested(a, v, ps), +tb: Me9.Tested(b, w, Rt.Quans())) ->
  {Gv9.Ins.run(own9, n, Rt.Min.of(ps), [v, w], SsQ.Here.state(own9, h), fs) == Nt.Res.ret{Me9.Meet.word(Me9.Find(a, ps), Me9.Find(b, Rt.Quans())), SsQ.Here.state(own9, h)} : Nt.Res}:
  match ps ta:
    case Nil{} _:
      ret.imm(own9, n, Nt.Wd.none{}, [v, w], h, fs)
    case Con{+p, +rest} Tuple{t, more}:
      +hit = Sv.Is.lab(a, El.Quan.name(p))
      Equal.trans(Nt.Res, Gv9.Ins.run(own9, n, Rt.Min.of(Con{p, rest}), [v, w], SsQ.Here.state(own9, h), fs), Gv9.Ins.run(own9, n, Sr.Pick(hit, Rt.Min.with(p, Rt.Quans()), Rt.Min.of(rest)), [v, w], SsQ.Here.state(own9, h), fs), Nt.Res.ret{Me9.Meet.word(Me9.Find(a, Con{p, rest}), Me9.Find(b, Rt.Quans())), SsQ.Here.state(own9, h)},
        Sr0.run.if(own9, n, hit, Nt.Test.lab{El.Quan.name(p)}, Rt.L(0n), Sl.Exp.any(), Rt.Min.with(p, Rt.Quans()), Rt.Min.of(rest), [v, w], SsQ.Here.state(own9, h), fs, RkQ0.test.one(own9, h, Nt.Test.lab{El.Quan.name(p)}, Rt.L(0n), [v, w], v, hit, RkQ0.exp.loc(own9, h, 0n, [v, w], v, {==}), t)),
        of.if(own9, hit, n, p, rest, Me9.Find(a, rest), Me9.Find(b, Rt.Quans()), [v, w], h, fs, with.run(own9, Rt.Quans(), n, p, b, v, w, h, fs, tb), of.run(own9, rest, n, a, b, v, w, h, fs, more, tb)))

def SsQ0.min(own9, x, fine, h, live, a, b, one, two, v, w, ha, hb, n):
  +e = Equal.trans(Nt.Res, SsQ0.Helper.run(own9, x, n, Sl.Rt.min(), [v, w], h), Gv9.Ins.run(own9, n, Rt.Min.of(Rt.Quans()), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Res.ret{Me9.Meet.word(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans())), SsQ.Here.state(own9, h)},
    Rk0.free.run(own9, n, Nt.Fn.rt{Sl.Rt.min()}, 2n, Rt.Min.of(Rt.Quans()), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), Me9.min.found(x), {==}, {==}),
    of.run(own9, Rt.Quans(), n, a, b, v, w, h, Ss.Fix.fs(x), Me9.tested(Rt.Quans(), a, v, one, SvQ.tree.word(own9, Re.Tree.of(a), h, v, Sp.tree.value(a), ha)), Me9.tested(Rt.Quans(), b, w, two, SvQ.tree.word(own9, Re.Tree.of(b), h, w, Sp.tree.value(b), hb))))
  %Equal.sym(Maybe<&2, Fl.Val>, Ss.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})), Me9.Meet.val(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans())), Me9.flow.min(a, b)) : SsQ.Gives.maybe(own9, x, 0n, h, _, SsQ0.Helper.run(own9, x, n, Sl.Rt.min(), [v, w], h))
  %Equal.sym(Nt.Res, SsQ0.Helper.run(own9, x, n, Sl.Rt.min(), [v, w], h), Nt.Res.ret{Me9.Meet.word(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans())), SsQ.Here.state(own9, h)}, e) : SsQ.Gives.maybe(own9, x, 0n, h, Me9.Meet.val(Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans())), _)
  Me0.min.gives(own9, Me9.Find(a, Rt.Quans()), Me9.Find(b, Rt.Quans()), x, h, live)
