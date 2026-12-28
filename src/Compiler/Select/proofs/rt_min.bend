# selection: Rt.min
# =================
#
# The code tests the first word for each quantity's label, then the second one.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_pt.bend as Sp
import ./rt_kit.bend as Rk

# What the tests find
# -------------------

# the first of the quantities qs whose label v is
def Find(+v: Fl.Val, qs: List<&2, Bk.Quan>) -> Maybe<Bk.Quan>:
  match qs:
    case Nil{}:
      None{}
    case Con{+q, rest}:
      El.Quan.read.if(Sv.Is.lab(v, El.Quan.name(q)), q, Find(v, rest))

def Meet.word(p: Maybe<Bk.Quan>, q: Maybe<Bk.Quan>) -> Nt.Wd:
  match p q:
    case Some{a} Some{b}:
      Nt.Wd.lab{El.Quan.name(El.Quan.min(a, b))}
    case _ _:
      Nt.Wd.none{}

def Meet.val(p: Maybe<Bk.Quan>, q: Maybe<Bk.Quan>) -> Maybe<&2, Fl.Val>:
  match p q:
    case Some{a} Some{b}:
      Some{Fl.Val.lab{El.Quan.name(El.Quan.min(a, b))}}
    case _ _:
      None{}

# each test of the word w of v says whether v is the label of this quantity
def Tested(+v: Fl.Val, +w: Nt.Wd, qs: List<&2, Bk.Quan>) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{+q, rest}:
      Gc.And({Nt.Test.run(Nt.Test.lab{El.Quan.name(q)}, w, Nt.Wd.none{}) == Some{Sv.Is.lab(v, El.Quan.name(q))} : Maybe<&2, Bool>}, Tested(v, w, rest))

def tested.at(qs: List<&2, Bk.Quan>, +v: Fl.Val, +j: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v))) -> Tested(v, Sv.Tree.word(Re.Tree.of(v), j), qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{+q, +rest}:
      (Sv.test.lab(v, El.Quan.name(q), j, Nt.Wd.none{}, term), tested.at(rest, v, j, term))

def tested(+qs: List<&2, Bk.Quan>, +v: Fl.Val, +w: Nt.Wd, +term: Ss.T(Fl.Val.is_term(v)), e: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd})) -> Tested(v, w, qs):
  (+j, ew) = e
  %Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(v), j), ew) : Tested(v, _, qs)
  tested.at(qs, v, j, term)

# The run
# -------

def ret.imm(+n: Nat, +w: Nt.Wd, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>) -> {Nt.Ins.run(n, Rt.Ret(w), ls, Ss.Here.state(h), fs) == Nt.Res.ret{w, Ss.Here.state(h)} : Nt.Res}:
  Sr.run.ret(n, Nt.Exp.imm{w}, ls, Ss.Here.state(h), fs, w, Rk.exp.imm(h, w, ls))

# the second word: b0 says whether it is the label of q
def with.if(b0: Bool, +n: Nat, +p: Bk.Quan, +q: Bk.Quan, +rest: List<&2, Bk.Quan>, -mq: Maybe<Bk.Quan>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, more: {Nt.Ins.run(n, Rt.Min.with(p, rest), ls, Ss.Here.state(h), fs) == Nt.Res.ret{Meet.word(Some{p}, mq), Ss.Here.state(h)} : Nt.Res}) ->
  {Nt.Ins.run(n, Sr.Pick(b0, Rt.Ret(Nt.Wd.lab{El.Quan.name(El.Quan.min(p, q))}), Rt.Min.with(p, rest)), ls, Ss.Here.state(h), fs) == Nt.Res.ret{Meet.word(Some{p}, El.Quan.read.if(b0, q, mq)), Ss.Here.state(h)} : Nt.Res}:
  match b0:
    case True{}:
      ret.imm(n, Nt.Wd.lab{El.Quan.name(El.Quan.min(p, q))}, ls, h, fs)
    case False{}:
      more

def with.run(qs: List<&2, Bk.Quan>, +n: Nat, +p: Bk.Quan, +b: Fl.Val, +v: Nt.Wd, +w: Nt.Wd, +h: Ss.Here, +fs: List<&2, Nt.Fun>, tb: Tested(b, w, qs)) ->
  {Nt.Ins.run(n, Rt.Min.with(p, qs), [v, w], Ss.Here.state(h), fs) == Nt.Res.ret{Meet.word(Some{p}, Find(b, qs)), Ss.Here.state(h)} : Nt.Res}:
  match qs tb:
    case Nil{} _:
      ret.imm(n, Nt.Wd.none{}, [v, w], h, fs)
    case Con{+q, +rest} Tuple{t, more}:
      +hit = Sv.Is.lab(b, El.Quan.name(q))
      +yes = Rt.Ret(Nt.Wd.lab{El.Quan.name(El.Quan.min(p, q))})
      Equal.trans(Nt.Res, Nt.Ins.run(n, Rt.Min.with(p, Con{q, rest}), [v, w], Ss.Here.state(h), fs), Nt.Ins.run(n, Sr.Pick(hit, yes, Rt.Min.with(p, rest)), [v, w], Ss.Here.state(h), fs), Nt.Res.ret{Meet.word(Some{p}, Find(b, Con{q, rest})), Ss.Here.state(h)},
        Sr.run.if(n, hit, Nt.Test.lab{El.Quan.name(q)}, Rt.L(1n), Sl.Exp.any(), yes, Rt.Min.with(p, rest), [v, w], Ss.Here.state(h), fs, Rk.test.one(h, Nt.Test.lab{El.Quan.name(q)}, Rt.L(1n), [v, w], w, hit, Rk.exp.loc(h, 1n, [v, w], w, {==}), t)),
        with.if(hit, n, p, q, rest, Find(b, rest), [v, w], h, fs, with.run(rest, n, p, b, v, w, h, fs, more)))

# the first word: a0 says whether it is the label of p
def of.if(a0: Bool, +n: Nat, +p: Bk.Quan, +rest: List<&2, Bk.Quan>, -mp: Maybe<Bk.Quan>, -mq: Maybe<Bk.Quan>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, here: {Nt.Ins.run(n, Rt.Min.with(p, Rt.Quans()), ls, Ss.Here.state(h), fs) == Nt.Res.ret{Meet.word(Some{p}, mq), Ss.Here.state(h)} : Nt.Res},
  more: {Nt.Ins.run(n, Rt.Min.of(rest), ls, Ss.Here.state(h), fs) == Nt.Res.ret{Meet.word(mp, mq), Ss.Here.state(h)} : Nt.Res}) -> {Nt.Ins.run(n, Sr.Pick(a0, Rt.Min.with(p, Rt.Quans()), Rt.Min.of(rest)), ls, Ss.Here.state(h), fs) == Nt.Res.ret{Meet.word(El.Quan.read.if(a0, p, mp), mq), Ss.Here.state(h)} : Nt.Res}:
  match a0:
    case True{}:
      here
    case False{}:
      more

def of.run(ps: List<&2, Bk.Quan>, +n: Nat, +a: Fl.Val, +b: Fl.Val, +v: Nt.Wd, +w: Nt.Wd, +h: Ss.Here, +fs: List<&2, Nt.Fun>, ta: Tested(a, v, ps), +tb: Tested(b, w, Rt.Quans())) ->
  {Nt.Ins.run(n, Rt.Min.of(ps), [v, w], Ss.Here.state(h), fs) == Nt.Res.ret{Meet.word(Find(a, ps), Find(b, Rt.Quans())), Ss.Here.state(h)} : Nt.Res}:
  match ps ta:
    case Nil{} _:
      ret.imm(n, Nt.Wd.none{}, [v, w], h, fs)
    case Con{+p, +rest} Tuple{t, more}:
      +hit = Sv.Is.lab(a, El.Quan.name(p))
      Equal.trans(Nt.Res, Nt.Ins.run(n, Rt.Min.of(Con{p, rest}), [v, w], Ss.Here.state(h), fs), Nt.Ins.run(n, Sr.Pick(hit, Rt.Min.with(p, Rt.Quans()), Rt.Min.of(rest)), [v, w], Ss.Here.state(h), fs), Nt.Res.ret{Meet.word(Find(a, Con{p, rest}), Find(b, Rt.Quans())), Ss.Here.state(h)},
        Sr.run.if(n, hit, Nt.Test.lab{El.Quan.name(p)}, Rt.L(0n), Sl.Exp.any(), Rt.Min.with(p, Rt.Quans()), Rt.Min.of(rest), [v, w], Ss.Here.state(h), fs, Rk.test.one(h, Nt.Test.lab{El.Quan.name(p)}, Rt.L(0n), [v, w], v, hit, Rk.exp.loc(h, 0n, [v, w], v, {==}), t)),
        of.if(hit, n, p, rest, Find(a, rest), Find(b, Rt.Quans()), [v, w], h, fs, with.run(Rt.Quans(), n, p, b, v, w, h, fs, tb), of.run(rest, n, a, b, v, w, h, fs, more, tb)))

# What Flow says
# --------------

def meet.of(p: Maybe<Bk.Quan>, q: Maybe<Bk.Quan>) -> {Ss.Min.val(Fl.Step.min.of(El.Eval.meet.of(p, q), Nil{}, Nil{})) == Meet.val(p, q) : Maybe<&2, Fl.Val>}:
  match p q:
    case Some{_} Some{_}:
      {==}
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

def meet.no(p: Maybe<Bk.Quan>) -> {None{} == Meet.val(p, None{}) : Maybe<&2, Fl.Val>}:
  match p:
    case Some{_}:
      {==}
    case None{}:
      {==}

def flow.min(a: Fl.Val, b: Fl.Val) -> {Ss.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})) == Meet.val(Find(a, Rt.Quans()), Find(b, Rt.Quans())) : Maybe<&2, Fl.Val>}:
  match a b:
    case Fl.Val.lab{+i} Fl.Val.lab{+j}:
      meet.of(El.Quan.read(i), El.Quan.read(j))
    case Fl.Val.lab{+i} Fl.Val.rfl{}:
      meet.no(El.Quan.read(i))
    case Fl.Val.lab{+i} Fl.Val.opq{}:
      meet.no(El.Quan.read(i))
    case Fl.Val.lab{+i} Fl.Val.tup{_, _, _}:
      meet.no(El.Quan.read(i))
    case Fl.Val.lab{+i} Fl.Val.ctor{_, _}:
      meet.no(El.Quan.read(i))
    case Fl.Val.lab{+i} Fl.Val.nat{_}:
      meet.no(El.Quan.read(i))
    case Fl.Val.lab{+i} Fl.Val.u32{_}:
      meet.no(El.Quan.read(i))
    case Fl.Val.lab{+i} Fl.Val.word{_, _}:
      meet.no(El.Quan.read(i))
    case Fl.Val.lab{+i} Fl.Val.odd{_}:
      meet.no(El.Quan.read(i))
    case Fl.Val.lab{+i} Fl.Val.fun{_, _}:
      meet.no(El.Quan.read(i))
    case Fl.Val.lab{+i} Fl.Val.exp{_, _}:
      meet.no(El.Quan.read(i))
    case Fl.Val.lab{+i} Fl.Val.nil{}:
      meet.no(El.Quan.read(i))
    case Fl.Val.lab{+i} Fl.Val.con{_, _}:
      meet.no(El.Quan.read(i))
    case Fl.Val.rfl{} _:
      {==}
    case Fl.Val.opq{} _:
      {==}
    case Fl.Val.tup{_, _, _} _:
      {==}
    case Fl.Val.ctor{_, _} _:
      {==}
    case Fl.Val.nat{_} _:
      {==}
    case Fl.Val.u32{_} _:
      {==}
    case Fl.Val.word{_, _} _:
      {==}
    case Fl.Val.odd{_} _:
      {==}
    case Fl.Val.fun{_, _} _:
      {==}
    case Fl.Val.exp{_, _} _:
      {==}
    case Fl.Val.nil{} _:
      {==}
    case Fl.Val.con{_, _} _:
      {==}

# The law
# -------

def min.gives(p: Maybe<Bk.Quan>, q: Maybe<Bk.Quan>, +x: Ss.Fix, +h: Ss.Here, +live: Ss.Here.live(x, h)) -> Ss.Gives.maybe(x, 0n, h, Meet.val(p, q), Nt.Res.ret{Meet.word(p, q), Ss.Here.state(h)}):
  match p q:
    case Some{+a} Some{+b}:
      +k = El.Quan.name(El.Quan.min(a, b))
      Rk.gives.old(x, 0n, h, Re.Tree.of(Fl.Val.lab{k}), Nt.Wd.lab{k}, live, Sp.flat.holds(Fl.Val.lab{k}, h, {==}))
    case Some{_} None{}:
      (Ss.Here.state(h), {==})
    case None{} _:
      (Ss.Here.state(h), {==})

def min.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.min()}) == Some{Rt.Fun.min()} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

def Ss.min(x, fine, h, live, a, b, one, two, v, w, ha, hb, n):
  +e = Equal.trans(Nt.Res, Ss.Helper.run(x, n, Sl.Rt.min(), [v, w], h), Nt.Ins.run(n, Rt.Min.of(Rt.Quans()), [v, w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.ret{Meet.word(Find(a, Rt.Quans()), Find(b, Rt.Quans())), Ss.Here.state(h)},
    Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.min()}, 2n, Rt.Min.of(Rt.Quans()), [v, w], Ss.Here.state(h), Ss.Fix.fs(x), min.found(x), {==}),
    of.run(Rt.Quans(), n, a, b, v, w, h, Ss.Fix.fs(x), tested(Rt.Quans(), a, v, one, Sv.tree.word(Re.Tree.of(a), h, v, Sp.tree.value(a), ha)), tested(Rt.Quans(), b, w, two, Sv.tree.word(Re.Tree.of(b), h, w, Sp.tree.value(b), hb))))
  %Equal.sym(Maybe<&2, Fl.Val>, Ss.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})), Meet.val(Find(a, Rt.Quans()), Find(b, Rt.Quans())), flow.min(a, b)) : Ss.Gives.maybe(x, 0n, h, _, Ss.Helper.run(x, n, Sl.Rt.min(), [v, w], h))
  %Equal.sym(Nt.Res, Ss.Helper.run(x, n, Sl.Rt.min(), [v, w], h), Nt.Res.ret{Meet.word(Find(a, Rt.Quans()), Find(b, Rt.Quans())), Ss.Here.state(h)}, e) : Ss.Gives.maybe(x, 0n, h, Meet.val(Find(a, Rt.Quans()), Find(b, Rt.Quans())), _)
  min.gives(Find(a, Rt.Quans()), Find(b, Rt.Quans()), x, h, live)
