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
import ../../../Shared/proofs/split.bend as By
import ./sim_env.bend as Ssim_en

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

def tested.at(qs: List<&2, Bk.Quan>, +v: Fl.Val, +j: Sv.Ad, +term: K.Yes(Fl.Val.is_term(v))) -> Tested(v, Sv.word.of(v, j), qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{+q, +rest}:
      (Sv.test.lab(v, El.Quan.name(q), j, Nt.Wd.none{}, term), tested.at(rest, v, j, term))

def tested(+qs: List<&2, Bk.Quan>, +v: Fl.Val, +w: Nt.Wd, +term: K.Yes(Fl.Val.is_term(v)), e: Hp.Ex(Sv.Ad, j => {w == Sv.word.of(v, j) : Nt.Wd})) -> Tested(v, w, qs):
  (+j, ew) = e
  %Equal.sym(Nt.Wd, w, Sv.word.of(v, j), ew) : Tested(v, _, qs)
  tested.at(qs, v, j, term)

# The run
# -------

def ret.imm(+n: Nat, +w: Nt.Wd, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>) -> {Nt.Ins.run(n, Rt.Ret(w), ls, Ss.Here.state(h), fs) == Ss.ret.state(w, h) : Nt.Res}:
  Sr.run.ret(n, Nt.Exp.imm{w}, ls, Ss.Here.state(h), fs, w, Ssim_en.exp.imm(h, w, ls))

def with.run(qs: List<&2, Bk.Quan>, +n: Nat, +p: Bk.Quan, +b: Fl.Val, +v: Nt.Wd, +w: Nt.Wd, +h: Ss.Here, +fs: List<&2, Nt.Fun>, tb: Tested(b, w, qs)) ->
  {Nt.Ins.run(n, Rt.Min.with(p, qs), [v, w], Ss.Here.state(h), fs) == Nt.Res.ret{Meet.word(Some{p}, Find(b, qs)), Ss.Here.state(h)} : Nt.Res}:
  match qs tb:
    case Nil{} _:
      ret.imm(n, Nt.Wd.none{}, [v, w], h, fs)
    case Con{+q, +rest} Tuple{t, more}:
      +t2 = Ss.Here.state(h)
      +t1: Nt.Wd = Nt.Wd.lab{El.Quan.name(El.Quan.min(p, q))}
      +hit = Sv.Is.lab(b, El.Quan.name(q))
      +yes = Rt.Ret(t1)
      %By.bool(hit, b0 => {Nt.Ins.run(n, Sr.Pick(b0, Rt.Ret(t1), Rt.Min.with(p, rest)), [v, w], t2, fs) == Nt.Res.ret{Meet.word(Some{p}, El.Quan.read.if(b0, q, Find(b, rest))), t2} : Nt.Res}, ret.imm(n, t1, [v, w], h, fs), with.run(rest, n, p, b, v, w, h, fs, more)) : {Nt.Ins.run(n, Rt.Min.with(p, qs), [v, w], t2, fs) == _ : Nt.Res}
      Sr.run.if(n, hit, Nt.Test.lab{El.Quan.name(q)}, Rt.L(1n), Sl.Exp.any(), yes, Rt.Min.with(p, rest), [v, w], t2, fs, Rk.test.one(h, Nt.Test.lab{El.Quan.name(q)}, Rt.L(1n), [v, w], w, hit, Rk.exp.loc(h, 1n, [v, w], w, {==}), t))

def of.run(ps: List<&2, Bk.Quan>, +n: Nat, +a: Fl.Val, +b: Fl.Val, +v: Nt.Wd, +w: Nt.Wd, +h: Ss.Here, +fs: List<&2, Nt.Fun>, ta: Tested(a, v, ps), +tb: Tested(b, w, Rt.Quans())) ->
  {Nt.Ins.run(n, Rt.Min.of(ps), [v, w], Ss.Here.state(h), fs) == Nt.Res.ret{Meet.word(Find(a, ps), Find(b, Rt.Quans())), Ss.Here.state(h)} : Nt.Res}:
  match ps ta:
    case Nil{} _:
      ret.imm(n, Nt.Wd.none{}, [v, w], h, fs)
    case Con{+p, +rest} Tuple{t, more}:
      +t1 = Ss.Here.state(h)
      +hit = Sv.Is.lab(a, El.Quan.name(p))
      %By.bool(hit, a0 => {Nt.Ins.run(n, Sr.Pick(a0, Rt.Min.with(p, Rt.Quans()), Rt.Min.of(rest)), [v, w], t1, fs) == Nt.Res.ret{Meet.word(El.Quan.read.if(a0, p, Find(a, rest)), Find(b, Rt.Quans())), t1} : Nt.Res}, with.run(Rt.Quans(), n, p, b, v, w, h, fs, tb), of.run(rest, n, a, b, v, w, h, fs, more, tb)) : {Nt.Ins.run(n, Rt.Min.of(ps), [v, w], t1, fs) == _ : Nt.Res}
      Sr.run.if(n, hit, Nt.Test.lab{El.Quan.name(p)}, Rt.L(0n), Sl.Exp.any(), Rt.Min.with(p, Rt.Quans()), Rt.Min.of(rest), [v, w], t1, fs, Rk.test.one(h, Nt.Test.lab{El.Quan.name(p)}, Rt.L(0n), [v, w], v, hit, Rk.exp.loc(h, 0n, [v, w], v, {==}), t))

def meet.no(p: Maybe<Bk.Quan>) -> {None{} == Meet.val(p, None{}) : Maybe<&2, Fl.Val>}:
  match p:
    case Some{_}:
      {==}
    case None{}:
      {==}

def flow.min(a: Fl.Val, b: Fl.Val) -> {Ss.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})) == Meet.val(Find(a, Rt.Quans()), Find(b, Rt.Quans())) : Maybe<&2, Fl.Val>}:
  match a b:
    case Fl.Val.lab{+i} Fl.Val.lab{+j}:
      {\{Some: _ => \{Some: _ => {==}; \{None: {==}; \{}}}; \{None: _ => {==}; \{}}} : @p2: Maybe<Bk.Quan> -> @q2: Maybe<Bk.Quan> -> {Ss.Min.val(Fl.Step.min.of(El.Eval.meet.of(p2, q2), Nil{}, Nil{})) == Meet.val(p2, q2) : Maybe<&2, Fl.Val>}}(El.Quan.read(i), El.Quan.read(j))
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
    Sr.fn.run(n, Nt.Fn.rt{Sl.Rt.min()}, 2n, Rt.Min.of(Rt.Quans()), [v, w], Ss.Here.state(h), Ss.Fix.fs(x), min.found(x), {==}),
    of.run(Rt.Quans(), n, a, b, v, w, h, Ss.Fix.fs(x), tested(Rt.Quans(), a, v, one, Sv.tree.word(Re.Tree.of(a), h, v, Sp.tree.value(a), ha)), tested(Rt.Quans(), b, w, two, Sv.tree.word(Re.Tree.of(b), h, w, Sp.tree.value(b), hb))))
  %Equal.sym(Maybe<&2, Fl.Val>, Ss.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})), Meet.val(Find(a, Rt.Quans()), Find(b, Rt.Quans())), flow.min(a, b)) : Ss.Gives.maybe(x, 0n, h, _, Ss.Helper.run(x, n, Sl.Rt.min(), [v, w], h))
  %Equal.sym(Nt.Res, Ss.Helper.run(x, n, Sl.Rt.min(), [v, w], h), Nt.Res.ret{Meet.word(Find(a, Rt.Quans()), Find(b, Rt.Quans())), Ss.Here.state(h)}, e) : Ss.Gives.maybe(x, 0n, h, Meet.val(Find(a, Rt.Quans()), Find(b, Rt.Quans())), _)
  min.gives(Find(a, Rt.Quans()), Find(b, Rt.Quans()), x, h, live)
