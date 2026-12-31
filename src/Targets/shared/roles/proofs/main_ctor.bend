# Reading a constructor, in a main
# ================================
#
# ctor_open.bend for the functions gs of a main. LEMMA open.run: the words l stay too

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../Compiler/Select/proofs/sim_seen.bend as Sk
import ../../../../Compiler/Select/proofs/sim_arm.bend as Sm
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/rt_fields.bend as Rf
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/done_read.bend as Dr
import ../../../../Compiler/Select/proofs/strict_fields.bend as Sf
import ../../../../Compiler/Select/proofs/strict.bend as St
import ../../../../Compiler/Flow/proofs/view.bend as Fv
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Select/proofs/ctor_open.bend as Own
import ./closed.bend as Cl
import ./any/sim_spec.bend as Ss9
import ./main_run.bend as Mr

# the run r, of n steps, takes more of them, or it goes on with d after the constructor u in a
# new local
def Goes(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +l: Mr.Lw, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +u: Fl.Val, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(1n+Ss.Helper.steps(x), n, r), Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(Nt.Wd, w => Gc.And({r == Mr.Runs(gs, n, d, Nt.Wds.snoc(ls, w), Ds.Here.with(h, m)) : Nt.Res}, Gc.And(Gc.And(Ds.Here.keeps(h, m, a, k), Mr.Stay(h, Ds.Here.with(h, m), l)), Own.Opened(Ds.Here.with(h, m), u, w))))))

# the value v is a constructor itself
def own.goes(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +l: Mr.Lw, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +w: Nt.Wd, +r: Nt.Res, +e: {r == Mr.Runs(gs, n, d, Nt.Wds.snoc(ls, w), h) : Nt.Res}, +o: Own.Opened(h, v, w), s: Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({Ds.Here.with(h, m) == h : Ss.Here}, Ds.Here.keeps(h, m, a, k)))) ->
  Goes(gs, x, h, a, k, l, n, d, ls, v, r):
  (+m, (+eh, keeps)) = s
  Inr{(m, (w, ((%Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : {r == Mr.Runs(gs, n, d, Nt.Wds.snoc(ls, w), _) : Nt.Res}; e : {r == Mr.Runs(gs, n, d, Nt.Wds.snoc(ls, w), Ds.Here.with(h, m)) : Nt.Res}),
    ((keeps, Mr.with.stays(h, l, m, eh)), (%Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : Own.Opened(_, v, w); o : Own.Opened(Ds.Here.with(h, m), v, w))))))}

# the code after Rt.strict, whose run is r1
def Next(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +r1: Nt.Res) -> Nt.Res:
  Nt.Res.need(r1, w => s2 => Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), s2, gs))

def strict.goes(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +a: Nat, +k: Nat, +l: Mr.Lw, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +r1: Nt.Res, s: St.Says(Sf.Given{h, a, k}, Ds.Val.strict(v), Ss.Helper.steps(x), n, r1), t: St.Says(Sf.Given{h, Mr.Lw.at(l), Mr.Lw.count(l)}, Ds.Val.strict(v), Ss.Helper.steps(x), n, r1)) ->
  Goes(gs, x, h, a, k, l, 1n+n, d, ls, Ds.Val.strict(v), Next(gs, x, 1n+n, d, ls, r1)):
  match s t:
    case Inl{Tuple{e, lt}} _:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Goes(gs, x, h, a, k, l, 1n+n, d, ls, Ds.Val.strict(v), Next(gs, x, 1n+n, d, ls, _))
      Inl{({==}, lt)}
    case Inr{_} Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Goes(gs, x, h, a, k, l, 1n+n, d, ls, Ds.Val.strict(v), Next(gs, x, 1n+n, d, ls, _))
      Inl{({==}, lt)}
    case Inr{Tuple{+m, Tuple{+e, Tuple{+keeps, fields}}}} Inr{Tuple{+m2, Tuple{+e2, Tuple{+keeps2, _}}}}:
      +u = Ds.Val.strict(v)
      +w = Sv.Val.cell(u, Rt.Strict.fields(), False{})
      +shape = Own.strict.shape(v, good)
      +stay = Mr.with.one(h, l, r1, w, m, m2, e, e2, keeps2)
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{w, Ss.Here.state(Ds.Here.with(h, m))}, e) : Goes(gs, x, h, a, k, l, 1n+n, d, ls, u, Next(gs, x, 1n+n, d, ls, _))
      Inr{(m, (w, (Sr.need.some(w, Ss.Here.state(Ds.Here.with(h, m)), w => s2 => Nt.Ins.run(1n+n, d, Nt.Wds.snoc(ls, w), s2, gs), Own.made.some(u, Rt.Strict.fields(), shape)),
        ((keeps, stay), Inr{(Rt.Strict.fields(), ({==}, Own.made.of(u, h, m, Own.end.low(x, fine, h, live, spare), shape, fields)))}))))}

def ctor.none(+gs: Cl.Funs(), n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +l: Mr.Lw, +bl: Mr.Below(h, l), +ag: Mr.Same.funs(gs, x), +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +test: {Nt.State.test(Ss.Here.state(h), Nt.Test.is_ctor{}, e, Sl.Exp.any(), ls) == Some{False{}} : Maybe<&2, Bool>}) -> Goes(gs, x, h, a, k, l, n, d, ls, Ds.Val.strict(v), Mr.Runs(gs, n, Rt.Ctor(e, d), ls, h)):
  match n:
    case 0n:
      Inl{(Sr.res.fix(Nt.State.test(Ss.Here.state(h), Nt.Test.is_ctor{}, e, Sl.Exp.any(), ls), False{}, Nt.State.exp(Ss.Here.state(h), e, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), Ss.Here.state(h), gs), u => Nt.Res.more{}, test), {==})}
    case 1n+(+p):
      +r1 = St.Strict(x, p, w, h)
      +one = Sr.run.fix.call(p, Nt.Test.is_ctor{}, e, Sl.Exp.any(), e, Rt.Rt.strict(), [e], d, ls, Ss.Here.state(h), gs, [w], r1, test, Rk.exps.con(h, e, Nil{}, ls, w, Nil{}, ev, Rk.exps.nil(h, ls)), Mr.helper(gs, x, ag, p, Rt.Rt.strict(), [w], Ss.Here.state(h), {==}))
      %Equal.sym(Nt.Res, Mr.Runs(gs, 1n+p, Rt.Ctor(e, d), ls, h), Next(gs, x, 1n+p, d, ls, r1), one) : Goes(gs, x, h, a, k, l, 1n+p, d, ls, Ds.Val.strict(v), _)
      strict.goes(gs, x, fine, h, live, spare, a, k, l, p, d, ls, v, good, r1, St.strict.apart(x, fine, h, live, spare, v, term, good, other, w, holds, a, k, past, p),
        St.strict.apart(x, fine, h, live, spare, v, term, good, other, w, holds, Mr.Lw.at(l), Mr.Lw.count(l), Mr.below.apart(h, l, bl), p))

# b: v is a constructor itself
def ctor.if(+gs: Cl.Funs(), b: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == b : Bool}, +j: Sv.Ad, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, j)), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +l: Mr.Lw, +bl: Mr.Below(h, l), +ag: Mr.Same.funs(gs, x), +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +test: {Nt.State.test(Ss.Here.state(h), Nt.Test.is_ctor{}, e, Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}) -> Goes(gs, x, h, a, k, l, n, d, ls, Bool.pick(Fl.Val, b, v, Ds.Val.strict(v)), Mr.Runs(gs, n, Rt.Ctor(e, d), ls, h)):
  match b:
    case True{}:
      +w = Sv.Val.word(v, j)
      own.goes(gs, x, h, a, k, l, n, d, ls, v, w, Mr.Runs(gs, n, Rt.Ctor(e, d), ls, h), Sr.run.fix.has(n, Nt.Test.is_ctor{}, e, Sl.Exp.any(), e, Rt.Rt.strict(), [e], d, ls, Ss.Here.state(h), gs, w, test, ev), Inl{(j, ({==}, (term, (good, holds))))}, Own.with.self(x, h, live, a, k))
    case False{}:
      ctor.none(gs, n, x, fine, h, live, spare, v, term, good, other, Sv.Val.word(v, j), holds, a, k, past, l, bl, ag, e, d, ls, ev, test)

def open.word(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +l: Mr.Lw, +bl: Mr.Below(h, l), +ag: Mr.Same.funs(gs, x), +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, o: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd})) -> Goes(gs, x, h, a, k, l, n, d, ls, Dr.Val.read(v), Mr.Runs(gs, n, Rt.Ctor(e, d), ls, h)):
  (+j, ew1) = o
  +ew = {ew1 : {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd}}
  +b = Maybe.is_some(&2, Fl.View, Fl.Val.view(v))
  +hj = {(%ew : Ss.Here.holds(h, Re.Tree.of(v), _); holds) : Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, j))}
  +ej = {(%ew : {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; ev) : {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}}
  +same = Equal.trans(Bool, Sv.Is.ctor(v), Rf.Is.some(Fl.Val.view(v)), b, Rf.ctor.view(v, term), Equal.sym(Bool, b, Rf.Is.some(Fl.Val.view(v)), Own.some.is(Fl.Val.view(v))))
  ctor.if(gs, b, x, fine, h, live, spare, v, term, good, {==}, j, hj, a, k, past, l, bl, ag, n, e, d, ls, ej,
    Rk.test.one(h, Nt.Test.is_ctor{}, e, ls, Sv.Val.word(v, j), b, ej, Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, j), Nt.Wd.none{}), Some{Sv.Is.ctor(v)}, Some{b}, Sv.test.is_ctor(v, j, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sv.Is.ctor(v), b, same))))

# LEMMA: Rt.Ctor(e, d) runs d with the constructor that is read in v, the value of e, in a new local
def open.run(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +l: Mr.Lw, +bl: Mr.Below(h, l), +ag: Mr.Same.funs(gs, x), +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> Goes(gs, x, h, a, k, l, n, d, ls, Dr.Val.read(v), Mr.Runs(gs, n, Rt.Ctor(e, d), ls, h)):
  open.word(gs, x, fine, h, live, spare, v, term, good, w, holds, a, k, past, l, bl, ag, n, e, d, ls, ev, Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds))
