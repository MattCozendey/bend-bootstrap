# walk_new.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./walk_fast.bend as FaQ
import ../walk_new.bend as Me9
import ./walk_test.bend as WxQ
import ../../../../Shared/proofs/kit.bend as K
import ../../../Flow/impl.bend as Fl
import ../sim_val.bend as Sv
import ../../../../Shared/proofs/nums.bend as Nu
import ../sim_spec.bend as Ss
import ../walk_test.bend as Wx
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ./sim_spec.bend as SsQ
import ./sim_call.bend as ScQ
import ./sim_array.bend as ArQ
import ./sim_heap.bend as ShQ
import ./sim_pt.bend as SpQ
import ./sim_val.bend as SvQ
import ./sim_end.bend as SnQ
import ./sim_test.bend as StQ
import ./sim_flat.bend as SfQ
import ./sim_node.bend as NdQ
import ./walk_runs.bend as RnQ
import ./walk_row.bend as RwQ

def new.nat(+own9: Ow.Own, +h: Ss.Here, +n: Fl.Val, +v: Fl.Val, +w1: Nt.Wd, +w2: Nt.Wd, +v2: FaQ.Has(own9, h, v, w2), +tv: Ss.T(Fl.Val.is_term(v)), +b2: Sv.Ad, +e2: {w2 == Sv.Val.word(v, b2) : Nt.Wd}, +j: Nat, +en: {n == Fl.Val.nat{j} : Fl.Val}, +ew: {w1 == Nt.Wd.nat{j} : Nt.Wd}) ->
  Wx.Says(Wx.When(Wx.T2(Nt.Rel.lt{}, w1, Some{Nt.Wd.nat{Nu.n24()}}), Wx.Keep(w2, Me9.Rfl1())), Me9.Rfl1(), Me9.Newly(n, v, w1, w2)):
  Wx.when(Nat.is_lt(j, Nu.n24()), Wx.T2(Nt.Rel.lt{}, w1, Some{Nt.Wd.nat{Nu.n24()}}), Wx.Keep(w2, Me9.Rfl1()), Me9.Rfl1(), Me9.Newly(n, v, w1, w2), (%Equal.sym(Nt.Wd, w1, Nt.Wd.nat{j}, ew) : {Wx.T2(Nt.Rel.lt{}, _, Some{Nt.Wd.nat{Nu.n24()}}) == Some{Nat.is_lt(j, Nu.n24())} : Maybe<&2, Bool>}; Me9.new.lt(j, Nat.is_lt(j, Nu.n24()), {==})), +l =>
    Me9.says.map(Wx.Keep(w2, Me9.Rfl1()), Me9.Rfl1(), Wx.Kept(v, w2), Me9.Newly(n, v, w1, w2), +kp => (j, (en, (ew, (K.lt.le(j, Nu.n24(), l), kp)))), WxQ.keep(own9, v, w2, h, b2, e2, FaQ.has.holds(own9, h, v, w2, v2), tv, FaQ.has.good(own9, h, v, w2, v2), Me9.Rfl1())))

def new.nat.of(+own9: Ow.Own, +h: Ss.Here, +n: Fl.Val, +v: Fl.Val, +w1: Nt.Wd, +w2: Nt.Wd, +v2: FaQ.Has(own9, h, v, w2), +tv: Ss.T(Fl.Val.is_term(v)), +b1: Sv.Ad, +e1: {w1 == Sv.Val.word(n, b1) : Nt.Wd}, +b2: Sv.Ad, +e2: {w2 == Sv.Val.word(v, b2) : Nt.Wd}, i: Wx.Is.nat(n)) ->
  Wx.Says(Wx.When(Wx.T2(Nt.Rel.lt{}, w1, Some{Nt.Wd.nat{Nu.n24()}}), Wx.Keep(w2, Me9.Rfl1())), Me9.Rfl1(), Me9.Newly(n, v, w1, w2)):
  match i:
    case Tuple{+j, en}:
      +en2 = {en : {n == Fl.Val.nat{j} : Fl.Val}}
      new.nat(own9, h, n, v, w1, w2, v2, tv, b2, e2, j, en2, Equal.trans(Nt.Wd, w1, Sv.Val.word(n, b1), Nt.Wd.nat{j}, e1, Me9.nat.word(n, j, b1, en2)))

def new.says.of(+own9: Ow.Own, +h: Ss.Here, +n: Fl.Val, +v: Fl.Val, +w1: Nt.Wd, +w2: Nt.Wd, +v2: FaQ.Has(own9, h, v, w2), +tn: Ss.T(Fl.Val.is_term(n)), +tv: Ss.T(Fl.Val.is_term(v)), +b1: Sv.Ad, +e1: {w1 == Sv.Val.word(n, b1) : Nt.Wd}, +b2: Sv.Ad, +e2: {w2 == Sv.Val.word(v, b2) : Nt.Wd}) ->
  Wx.Says(Me9.New.word(w1, w2), Me9.Rfl1(), Me9.Newly(n, v, w1, w2)):
  Wx.when(Fl.Val.is_num(Nt.Num.nat{}, n), Wx.T1(Nt.Test.num{Nt.Num.nat{}}, w1), Wx.When(Wx.T2(Nt.Rel.lt{}, w1, Some{Nt.Wd.nat{Nu.n24()}}), Wx.Keep(w2, Me9.Rfl1())), Me9.Rfl1(), Me9.Newly(n, v, w1, w2),
    (%Equal.sym(Nt.Wd, w1, Sv.Val.word(n, b1), e1) : {Wx.T1(Nt.Test.num{Nt.Num.nat{}}, _) == Some{Fl.Val.is_num(Nt.Num.nat{}, n)} : Maybe<&2, Bool>}; Sv.test.num(n, Nt.Num.nat{}, b1, Nt.Wd.none{}, tn)), +g => new.nat.of(own9, h, n, v, w1, w2, v2, tv, b1, e1, b2, e2, Wx.nat.of(n, g)))

def new.says(+own9: Ow.Own, +h: Ss.Here, +n: Fl.Val, +v: Fl.Val, +w1: Nt.Wd, +w2: Nt.Wd, +v2: FaQ.Has(own9, h, v, w2), +tn: Ss.T(Fl.Val.is_term(n)), +tv: Ss.T(Fl.Val.is_term(v)), i1: Hp.Ex(Sv.Ad, b => {w1 == Sv.Val.word(n, b) : Nt.Wd}), i2: Hp.Ex(Sv.Ad, b => {w2 == Sv.Val.word(v, b) : Nt.Wd})) ->
  Wx.Says(Me9.New.word(w1, w2), Me9.Rfl1(), Me9.Newly(n, v, w1, w2)):
  match i1 i2:
    case Tuple{+b1, e1} Tuple{+b2, e2}:
      new.says.of(own9, h, n, v, w1, w2, v2, tn, tv, b1, e1, b2, e2)

def tight.of(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, live: SsQ.Here.live(own9, x, h), room: Ss.Here.room(h, 0n)) -> SsQ.Here.tight(own9, x, h):
  (live, room)

def new.exps(+own9: Ow.Own, +h: Ss.Here, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd) -> {Nt.State.exps(SsQ.Here.state(own9, h), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], [w0, w1, w2, wk]) == Some{[w1, w2]} : Maybe<&2, List<&2, Nt.Wd>>}:
  ScQ.exps.con(own9, h, Nt.Exp.loc{1n}, [Nt.Exp.loc{2n}], [w0, w1, w2, wk], w1, [w2], ArQ.loc.exp(own9, h, 1n, [w0, w1, w2, wk], w1, {==}), ScQ.exps.one(own9, h, Nt.Exp.loc{2n}, [w0, w1, w2, wk], w2, ArQ.loc.exp(own9, h, 2n, [w0, w1, w2, wk], w2, {==})))
