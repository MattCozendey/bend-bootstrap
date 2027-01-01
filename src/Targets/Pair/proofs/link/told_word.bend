# One word of a message
# =====================
#
# When a word only changes calls: the state after it, and what the others see. Then the end of a call: with a value, without one, or because nobody needs it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./tables.bend as Tb
import ./opens.bend as Op
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./over.bend as Ov
import ./ended.bend as En
import ./ends.bend as Ed
import ./sees.bend as Se0
import ./needs.bend as Nd
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./talk_says.bend as Sa
import ./talk_rows.bend as Rt
import ./waits.bend as Wt
import ./rows.bend as R
import ./line.bend as Ln
import ./row_shut.bend as Rh
import ./row_cancel.bend as Rc
import ./told_sees.bend as Se
import ./told_over.bend as To
import ./told_law.bend as Tl
import ./told_state.bend as S

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def fst(-A: Data, -B: Data, h: K.P2(A, B)) -> A:
  match h:
    case Tuple{a, _}:
      a

def snd(-A: Data, -B: Data, h: K.P2(A, B)) -> B:
  match h:
    case Tuple{_, b}:
      b

# the state with another link and another talk
def with(+y: R.Fix, m: L.Link, v: Ro.Talk) -> R.Fix:
  R.Fix{R.Fix.r(y), R.Fix.main(y), v, m, R.Fix.w(y), R.Fix.d(y), R.Fix.g(y), R.Fix.h(y), R.Fix.a(y), R.Fix.ns(y), R.Fix.names(y), R.Fix.b(y)}

def Done(+y: R.Fix, +m: L.Link, +v: Ro.Talk) -> Data:
  K.P2(S.Now(with(y, m, v)), S.Since(y, with(y, m, v)))

def side(+l: L.Link, +m: L.Link, +w: L.Who, e: {Tc.calm(m) == Tc.calm(l) : Tc.Calm}) -> {Tc.calm.side(L.Link.side(m, w)) == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}:
  %Ed.side.calm(m, w) : {_ == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}
  %Ed.side.calm(l, w) : {Ed.calm.at(Tc.calm(m), w) == _ : Tc.CalmSide}
  Equal.cong(Tc.Calm, Tc.CalmSide, z => Ed.calm.at(z, w), Tc.calm(m), Tc.calm(l), e)

# LAW: after a word that ends calls
def done(+y: R.Fix, +m: L.Link, +v: Ro.Talk, n: S.Now(y), fl: St.Fine(m, S.mid(y), Nil{}, 0n, 0n), +e: {Tc.calm(m) == Tc.calm(R.Fix.l0(y)) : Tc.Calm}, o: Ta.Others(R.Fix.d(y), R.Fix.l0(y), m, R.Fix.w(y)), +q: R.Older(R.Fix.l0(y), m), ht: Ta.Talks(m, R.Fix.d(y), R.Fix.w(y), v), k: S.Kin(R.Fix.t(y), v)) -> Done(y, m, v):
  match n:
    case Tuple{_, Tuple{+hb, Tuple{_, aw}}}:
      +l = {R.Fix.l0(y) : L.Link}
      +w = {R.Fix.w(y) : L.Who}
      +kp = {S.keep.calm(l, m, w, e) : S.Keep(l, m, w)}
      Tuple{Tuple{fl, Tuple{Bl.fewer(l, m, R.mean(y), R.fewer.calm(l, m, e), hb), Tuple{ht, R.awake.side(l, m, w, side(l, m, w, e), aw)}}},
        Tuple{S.beside.calls(w, R.Fix.d(y), l, R.Fix.b(y), m, kp, o, q), Tuple{S.keep.own(l, m, w, kp), k}}}

# As the rows know it
# -------------------

type Fix1 is Data:
  Fix1{d: I.Items(), l: L.Link, v: L.Who}

def none.know(q: Fix1) -> Data:
  Unit

def none.goal(q: Fix1, +k: U32) -> Data:
  match q:
    case Fix1{+d, +l, +v}:
      Ta.Same.at(d, l, l, v, k)

def none.each(+q: Fix1, +h: Unit, +k: U32) -> none.goal(q, k):
  match q:
    case Fix1{+d, +l, +v}:
      {==}

def others.self(+d: I.Items(), +l: L.Link, +w: L.Who) -> Ta.Others(d, l, l, w):
  W.Three{S.unless(L.Who.is_same(w, L.Who.one{}), Ev.Every(k => Ta.Same.at(d, l, l, L.Who.one{}, k)), Ev.in(~Fix1, ~none.know, ~none.goal, ~none.each, Fix1{d, l, L.Who.one{}}, Unit{})),
    S.unless(L.Who.is_same(w, L.Who.two{}), Ev.Every(k => Ta.Same.at(d, l, l, L.Who.two{}, k)), Ev.in(~Fix1, ~none.know, ~none.goal, ~none.each, Fix1{d, l, L.Who.two{}}, Unit{})),
    S.unless(L.Who.is_same(w, L.Who.out{}), Ev.Every(k => Ta.Same.at(d, l, l, L.Who.out{}, k)), Ev.in(~Fix1, ~none.know, ~none.goal, ~none.each, Fix1{d, l, L.Who.out{}}, Unit{}))}

def keeps(+y: R.Fix, n: S.Now(y)) -> R.Keeps(y, R.Fix.l0(y), True{}, S.row(R.Fix.w(y))):
  match n:
    case Tuple{f, Tuple{hb, Tuple{_, aw}}}:
      Tuple{f, Tuple{others.self(R.Fix.d(y), R.Fix.l0(y), R.Fix.w(y)), Tuple{hb, Tuple{Tuple{{==}, R.older.calls(R.Fix.l0(y), R.Fix.l0(y), {==})}, aw}}}}

def now.fine(+y: R.Fix, n: S.Now(y)) -> S.Fine(y):
  match n:
    case Tuple{f, _}:
      f

def now.spots(+y: R.Fix, n: S.Now(y)) -> St.Spots(R.Fix.l0(y), S.mid(y), Nil{}):
  Fr.fine.spots(R.Fix.l0(y), S.mid(y), Nil{}, 0n, 0n, now.fine(y, n))

def now.talks(+y: R.Fix, n: S.Now(y)) -> Ta.Talks(R.Fix.l0(y), R.Fix.d(y), R.Fix.w(y), R.Fix.t(y)):
  match n:
    case Tuple{_, Tuple{_, Tuple{t, _}}}:
      t

def now.blocks(+y: R.Fix, n: S.Now(y)) -> Bl.Blocks(R.Fix.l0(y), R.mean(y)):
  match n:
    case Tuple{_, Tuple{b, _}}:
      b

def now.awake(+y: R.Fix, n: S.Now(y)) -> R.Awake(R.Fix.l0(y), R.Fix.w(y)):
  match n:
    case Tuple{_, Tuple{_, Tuple{_, a}}}:
      a

# what may be wrong for the time being: w waits for nothing
def X0(+y: R.Fix) -> I.X:
  St.Mid.x(S.mid(y), Nil{})

# The word that a call is dropped
# -------------------------------

def dropped(+u: Ro.Talk, +j: U32) -> Ro.Talk:
  Sa.ended(u, j, Ro.Talk.got(u))

def dropped.kin(u: Ro.Talk, -j: U32) -> S.Kin(u, dropped(u, j)):
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def stopped.kin(u: Ro.Talk, -c: U32) -> S.Kin(u, Sa.stopped(u, c)):
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def Dropped(+y: R.Fix, +m: L.Link, +j: U32) -> Type:
  Tk.Tokens(R.Fix.r(y), m, R.Fix.d(y)) & Done(y, m, dropped(R.Fix.t(y), j))

def keeps.others(+y: R.Fix, +z: L.Link, k: R.Keeps(y, z, True{}, S.row(R.Fix.w(y)))) -> Ta.Others(R.Fix.d(y), R.Fix.l0(y), z, R.Fix.w(y)):
  match k:
    case Tuple{_, Tuple{o, _}}:
      o

def drop.done(+y: R.Fix, +z: L.Link, +c: U32, +j: U32, +n: S.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)), r: K.P2(Ln.Facts(y, z, True{}, Nil{}, S.row(R.Fix.w(y)), dropped(R.Fix.t(y), j)), Tc.Turn(R.Fix.l0(y), z, [c], Nil{}))) -> Dropped(y, z, j):
  match r:
    case Tuple{Tuple{+k, Tuple{ht, _}}, +t}:
      +l = {R.Fix.l0(y) : L.Link}
      Tuple{Tk.turn(R.Fix.r(y), l, z, R.Fix.d(y), [c], Nil{}, t, tk), done(y, z, dropped(R.Fix.t(y), j), n, R.keeps.fine(y, z, True{}, S.row(R.Fix.w(y)), k), R.turn.calm(False{}, l, z, [c], Nil{}, t), keeps.others(y, z, k), R.older.turn(False{}, l, z, [c], Nil{}, t), ht, dropped.kin(R.Fix.t(y), j))}

def drop.call(m: Maybe<&2, L.Call>, +y: R.Fix, +c: U32, +j: U32, +hx: {I.call(R.Fix.l0(y), c) == m : Maybe<&2, L.Call>}, +ho: So(Se0.is_of(I.by(L.Call, Tc.Opn, m, Tc.Call.opn), R.Fix.w(y), j)), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(y), L.Who.out{}))), +hq: {W.wait(R.Fix.t(y)) == Ro.Wait.none{} : Ro.Wait}, +n: S.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y))) -> Dropped(y, L.Link.close(R.Fix.l0(y), c), j):
  match m:
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, +runs, +ans, +parts, +away}}:
      +l = {R.Fix.l0(y) : L.Link}
      +w = {R.Fix.w(y) : L.Who}
      +u = {R.Fix.t(y) : Ro.Talk}
      +z = {L.Link.close(l, c) : L.Link}
      +ew = {Se0.who.is(w1, w, Se0.and.l(L.Who.is_same(w1, w), U32.is_eq(t0, j), ho)) : {w1 == w : L.Who}}
      +ej = {Q.eq.of(t0, j, Se0.and.r(L.Who.is_same(w1, w), U32.is_eq(t0, j), ho)) : {t0 == j : U32}}
      +hy = {(%ew : {I.call(l, c) == Some{L.Call{node, _, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}; %ej : {I.call(l, c) == Some{L.Call{node, w1, _, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}; hx) : {I.call(l, c) == Some{L.Call{node, w, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}}
      +r = {Rh.shut(y, l, S.row(w), u, c, node, j, under, root, runs, ans, parts, away, Nil{}, hy, hw, keeps(y, n), now.talks(y, n), (%Equal.sym(Ro.Wait, W.wait(u), Ro.Wait.none{}, hq) : So(Ro.Wait.is_over(_, Ro.Table.del(~Ro.Open, W.open(u), j))); {==})) : K.P2(Ln.Facts(y, z, True{}, Nil{}, S.row(w), dropped(u, j)), Tc.Turn(l, z, [c], Nil{}))}
      drop.done(y, z, c, j, n, tk, r)
    case Some{L.Call{+node, +w1, +t0, +under, +root, False{}, +runs, +ans, +parts, +away}}:
      K.ff(Dropped(y, L.Link.close(R.Fix.l0(y), c), j), ho)
    case None{}:
      K.ff(Dropped(y, L.Link.close(R.Fix.l0(y), c), j), ho)

def drop.at(m: Maybe<&2, U32>, +y: R.Fix, +j: U32, +hm: {L.Link.by_ticket(R.Fix.l0(y), R.Fix.w(y), j) == m : Maybe<&2, U32>}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(y), L.Who.out{}))), +hq: {W.wait(R.Fix.t(y)) == Ro.Wait.none{} : Ro.Wait}, +n: S.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)), hj: So(Maybe.is_some(&2, Ro.Open, I.role.open(R.Fix.d(y), R.Fix.l0(y), R.Fix.w(y), j)))) -> Dropped(y, L.Link.drop(R.Fix.l0(y), m), j):
  match m:
    case Some{+c}:
      drop.call(I.call(R.Fix.l0(y), c), y, c, j, {==}, Se0.names(R.Fix.l0(y), R.Fix.d(y), R.Fix.g(y), St.Mid.x(S.mid(y), Nil{}), now.spots(y, n), R.Fix.w(y), j, c, hm), hw, hq, n, tk)
    case None{}:
      K.ff(Dropped(y, L.Link.drop(R.Fix.l0(y), None{}), j), (%hm : So(Maybe.is_some(&2, Ro.Open, I.by(U32, Ro.Open, _, c => I.by(L.Call, Ro.Open, I.call(R.Fix.l0(y), c), (+x) => I.opened(L.Call.under(x), I.offer(R.Fix.d(y), x)))))); hj))

# LAW: w drops its offer with the ticket j
def drop(+y: R.Fix, +j: U32, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(y), L.Who.out{}))), +hq: {W.wait(R.Fix.t(y)) == Ro.Wait.none{} : Ro.Wait}, +n: S.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)), hj: So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, W.open(R.Fix.t(y)), j)))) -> Dropped(y, L.Link.drop(R.Fix.l0(y), L.Link.by_ticket(R.Fix.l0(y), R.Fix.w(y), j)), j):
  drop.at(L.Link.by_ticket(R.Fix.l0(y), R.Fix.w(y), j), y, j, {==}, hw, hq, n, tk, (%Rh.open.at(R.Fix.l0(y), R.Fix.d(y), R.Fix.w(y), R.Fix.t(y), now.talks(y, n), j) : So(Maybe.is_some(&2, Ro.Open, _)); hj))
