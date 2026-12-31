# Main waits for an offer that has no answer yet
# ==============================================
#
# Pend is Due of due.bend, before the answer: main waits for its open call v, and nobody gave the answer.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./tables.bend as Tb
import ./keys.bend as Ks
import ./marks.bend as Ma
import ./goes.bend as G
import ./goes_start.bend as S
import ./goes_main.bend as M
import ./goes_wake.bend as Wk
import ./due.bend as D0
import ./silent.bend as Si

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Pend(+v: U32, +l: L.Link) -> Data:
  K.P2(Wk.Loud(False{}, l), K.P2(Si.Got(l, v), K.P2(D0.Tab(v, L.Link.calls(l)), D0.Opens(v, D0.open2(l)))))

def loud(-v: U32, -l: L.Link, h: Pend(v, l)) -> Wk.Loud(False{}, l):
  match h:
    case Tuple{a, _}:
      a

def got(-v: U32, -l: L.Link, h: Pend(v, l)) -> Si.Got(l, v):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def tab(-v: U32, -l: L.Link, h: Pend(v, l)) -> D0.Tab(v, L.Link.calls(l)):
  match h:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def opens(-v: U32, -l: L.Link, h: Pend(v, l)) -> D0.Opens(v, D0.open2(l)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, a}}}:
      a

# each call has its parts without v
def calm(+v: U32, +l: L.Link, +d: U32, h: Pend(v, l)) -> D0.Calm(v, L.Link.call(l, d)):
  D0.there(v, I.call(l, d), Ev.out(k => D0.Opt(v, Tr.Tree.get(~L.Call, L.Link.calls(l), k)), tab(v, l, h), d))

def opened(+v: U32, +l: L.Link, +m: L.Link, h: Pend(v, l), e: {D0.open2(m) == D0.open2(l) : L.Dict(U32)}) -> D0.Opens(v, D0.open2(m)):
  %Equal.sym(L.Dict(U32), D0.open2(m), D0.open2(l), e) : D0.Opens(v, _)
  opens(v, l, h)

def set(+v: U32, +l: L.Link, +w: L.Who, +s: L.Side, +h: Pend(v, l), a: Wk.Keeps(w, False{}, l, s), b: Si.Keeps(w, l, s, v), c: D0.Opens(v, D0.open2(L.Link.set(l, w, s)))) -> Pend(v, L.Link.set(l, w, s)):
  Tuple{Wk.set(False{}, l, w, s, loud(v, l, h), a), Tuple{Si.set(l, w, s, v, got(v, l, h), b),
    Tuple{(%Equal.sym(Ma.Calls(), L.Link.calls(L.Link.set(l, w, s)), L.Link.calls(l), At.set.calls(l, w, s)) : D0.Tab(v, _); tab(v, l, h)), c}}}

def put(+v: U32, +l: L.Link, +d: U32, +y: L.Call, +h: Pend(v, l), a: D0.Calm(v, y), n: No(L.Runs.is_new(L.Call.runs(y), L.Who.one{})), g: So(Si.got(L.Link.call(l, d))) -> So(Si.got(y))) -> Pend(v, L.Link.put(l, d, y)):
  Tuple{Wk.put(False{}, l, d, y, loud(v, l, h), n), Tuple{Si.put(l, d, y, v, g, got(v, l, h)),
    Tuple{(%Equal.sym(Ma.Calls(), L.Link.calls(L.Link.put(l, d, y)), Tr.Tree.add(~L.Call, L.Link.calls(l), d, y), At.put.calls(l, d, y)) : D0.Tab(v, _); D0.tab.put(v, L.Link.calls(l), d, y, tab(v, l, h), a)), opened(v, l, L.Link.put(l, d, y), h, Equal.cong(L.Side, L.Dict(U32), z => L.Side.open(z), L.Link.side(L.Link.put(l, d, y), L.Who.two{}), L.Link.side(l, L.Who.two{}), At.put.side(l, d, y, L.Who.two{})))}}}

def got.pick(b: Bool, +l: L.Link, +d: U32, +v: U32, e: {U32.is_eq(d, v) == b : Bool}, n: No(Si.got(L.Link.call(l, d))), h: So(I.of(l, v, Si.got))) -> So(Tt.pick(b, False{}, I.of(l, v, Si.got))):
  match b:
    case True{}:
      K.ft(So(False{}), Equal.trans(Bool, True{}, Si.got(L.Link.call(l, d)), False{}, Equal.sym(Bool, Si.got(L.Link.call(l, d)), True{}, (%Equal.sym(U32, d, v, Q.eq.of(d, v, e)) : So(Si.got(L.Link.call(l, _))); Si.there(I.call(l, v), h))), n))
    case False{}:
      h

def loud.same(+l: L.Link, +m: L.Link, a: Wk.Loud(False{}, l), s: D0.Alike(l, m), f: S.NoNew(l, L.Who.one{}) -> S.NoNew(m, L.Who.one{})) -> Wk.Loud(False{}, m):
  match a s:
    case Tuple{a1, Tuple{a2, a3}} Tuple{e1, Tuple{e2, _}}:
      Tuple{Equal.trans(Bool, L.Link.main(m), L.Link.main(l), True{}, e1, a1), Tuple{(%Equal.sym(L.Side, G.one(m), G.one(l), e2) : Wk.Fine(False{}, _); a2), f(a3)}}

def got.same(+l: L.Link, +m: L.Link, +v: U32, a: Si.Got(l, v), s: D0.Alike(l, m), f: So(I.of(l, v, Si.got)) -> So(I.of(m, v, Si.got))) -> Si.Got(m, v):
  match a s:
    case Tuple{a1, a2} Tuple{_, Tuple{e, _}}:
      Tuple{f(a1), (%Equal.sym(L.Side, G.one(m), G.one(l), e) : So(Wk.waits(_, v)); a2)}

# a call that goes, and is not v
def del(+v: U32, +l: L.Link, +m: L.Link, +d: U32, +h: Pend(v, l), +s: D0.Alike(l, m), +e: {L.Link.calls(m) == Tr.Tree.del(~L.Call, L.Link.calls(l), d) : Ma.Calls()}, n: No(Si.got(L.Link.call(l, d)))) -> Pend(v, m):
  Tuple{loud.same(l, m, loud(v, l, h), s, k => D0.new.del(l, m, d, e, k)), Tuple{
    got.same(l, m, v, got(v, l, h), s, k => (%Equal.sym(Bool, I.of(m, v, Si.got), Tt.pick(U32.is_eq(d, v), False{}, I.of(l, v, Si.got)), D0.of.del(l, m, d, v, Si.got, e)) : So(_); got.pick(U32.is_eq(d, v), l, d, v, {==}, n, k))),
    Tuple{(%Equal.sym(Ma.Calls(), L.Link.calls(m), Tr.Tree.del(~L.Call, L.Link.calls(l), d), e) : D0.Tab(v, _); D0.tab.del(v, L.Link.calls(l), d, tab(v, l, h))), opened(v, l, m, h, D0.alike.open(l, m, s))}}}

# the same for main, and the same calls
def same(+v: U32, +l: L.Link, +m: L.Link, +h: Pend(v, l), s: D0.Same(l, m)) -> Pend(v, m):
  match s:
    case Tuple{+e, +s}:
      Tuple{loud.same(l, m, loud(v, l, h), s, k => Wk.same.new(l, m, e, k)), Tuple{
        got.same(l, m, v, got(v, l, h), s, k => (%At.of.eq(l, m, v, Si.got, e) : So(_); k)),
        Tuple{(%Equal.sym(Ma.Calls(), L.Link.calls(m), L.Link.calls(l), e) : D0.Tab(v, _); tab(v, l, h)), opened(v, l, m, h, D0.alike.open(l, m, s))}}}

def core.fine(+s: L.Side, h: Wk.Fine(False{}, D0.core(s))) -> Wk.Fine(False{}, s):
  match h:
    case Tuple{a, Tuple{b, c}}:
      Tuple{(%D0.core.idle(s) : So(_); a), Tuple{(%D0.core.hears(s) : So(Tt.so(False{}, _)); b), D0.core.first(s, c)}}

def fine.core(+s: L.Side, h: Wk.Fine(False{}, s)) -> Wk.Fine(False{}, D0.core(s)):
  match h:
    case Tuple{a, Tuple{b, c}}:
      Tuple{(%Equal.sym(Bool, L.Side.is_idle(D0.core(s)), L.Side.is_idle(s), D0.core.idle(s)) : So(_); a), Tuple{(%Equal.sym(Bool, L.Side.hears(D0.core(s)), L.Side.hears(s), D0.core.hears(s)) : So(Tt.so(False{}, _)); b), D0.first.core(s, c)}}

def core.holds(s: L.Side, -v: U32) -> {Wk.waits(D0.core(s), v) == Wk.waits(s, v) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def fine.keeps(w: L.Who, +l: L.Link, +s: L.Side, h: Wk.Fine(False{}, G.one(l)), e: {D0.core(s) == D0.core(L.Link.side(l, w)) : L.Side}) -> Wk.Keeps(w, False{}, l, s):
  match w:
    case L.Who.one{}:
      core.fine(s, (%Equal.sym(L.Side, D0.core(s), D0.core(G.one(l)), e) : Wk.Fine(False{}, _); fine.core(G.one(l), h)))
    case L.Who.two{}:
      Unit{}
    case L.Who.out{}:
      Unit{}

def holds.keeps(w: L.Who, +l: L.Link, +s: L.Side, -v: U32, h: So(Wk.waits(G.one(l), v)), e: {D0.core(s) == D0.core(L.Link.side(l, w)) : L.Side}) -> Si.Keeps(w, l, s, v):
  match w:
    case L.Who.one{}:
      %core.holds(s, v) : So(_)
      %Equal.sym(L.Side, D0.core(s), D0.core(G.one(l)), e) : So(Wk.waits(_, v))
      %Equal.sym(Bool, Wk.waits(D0.core(G.one(l)), v), Wk.waits(G.one(l), v), core.holds(G.one(l), v)) : So(_)
      h
    case L.Who.two{}:
      Unit{}
    case L.Who.out{}:
      Unit{}

def side(+v: U32, +l: L.Link, +w: L.Who, +s: L.Side, +h: Pend(v, l), +e: {D0.core(s) == D0.core(L.Link.side(l, w)) : L.Side}, f: {L.Side.open(s) == L.Side.open(L.Link.side(l, w)) : L.Dict(U32)}) -> Pend(v, L.Link.set(l, w, s)):
  set(v, l, w, s, h, fine.keeps(w, l, s, Wk.loud.fine(False{}, l, loud(v, l, h)), e), holds.keeps(w, l, s, v, Si.side(l, v, got(v, l, h)), e), opened(v, l, L.Link.set(l, w, s), h, D0.open.set(l, w, s, f)))

# the side of the other role
def two(+v: U32, +l: L.Link, +s: L.Side, +h: Pend(v, l), e: {L.Side.open(s) == D0.open2(l) : L.Dict(U32)}) -> Pend(v, L.Link.set(l, L.Who.two{}, s)):
  set(v, l, L.Who.two{}, s, h, Unit{}, Unit{}, opened(v, l, L.Link.set(l, L.Who.two{}, s), h, D0.open.set(l, L.Who.two{}, s, e)))

def far(+v: U32, +l: L.Link, +w: L.Who, +d: U32, +h: Pend(v, l)) -> Pend(v, L.Link.far(l, w, d)):
  Tuple{Wk.far(False{}, l, w, d, loud(v, l, h)), Tuple{Si.far(l, w, d, v, got(v, l, h)), Tuple{(%Equal.sym(Ma.Calls(), L.Link.calls(L.Link.far(l, w, d)), L.Link.calls(l), At.set.calls(l, w, L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), d)))) : D0.Tab(v, _); tab(v, l, h)), opened(v, l, L.Link.far(l, w, d), h, D0.open.set(l, w, L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), d)), D0.near.open(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), d))))}}}

def del_work(+v: U32, +l: L.Link, +w: L.Who, +d: U32, +h: Pend(v, l)) -> Pend(v, L.Link.del_work(l, w, d)):
  Tuple{Wk.del_work(False{}, l, w, d, loud(v, l, h)), Tuple{Si.del_work(l, w, d, v, got(v, l, h)), Tuple{(%Equal.sym(Ma.Calls(), L.Link.calls(L.Link.del_work(l, w, d)), L.Link.calls(l), At.set.calls(l, w, L.Side.del_work(L.Link.side(l, w), d))) : D0.Tab(v, _); tab(v, l, h)), opened(v, l, L.Link.del_work(l, w, d), h, D0.open.set(l, w, L.Side.del_work(L.Link.side(l, w), d), D0.worked.open(L.Dict.has(~Unit, L.Side.work(L.Link.side(l, w)), d), L.Link.side(l, w), d)))}}}

def push(+v: U32, +l: L.Link, +w: L.Who, +f: Bool, +x: L.What, +d: U32, +h: Pend(v, l), a: So(Tt.so(f, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(l, w)), d)))) -> Pend(v, L.Link.push(l, w, f, x, d)):
  Tuple{Wk.push(False{}, l, w, f, x, d, loud(v, l, h), a), Tuple{Si.push(l, w, f, x, d, v, got(v, l, h)), Tuple{(%Equal.sym(Ma.Calls(), L.Link.calls(L.Link.push(l, w, f, x, d)), L.Link.calls(l), At.push.calls(l, w, f, x, d)) : D0.Tab(v, _); tab(v, l, h)), opened(v, l, L.Link.push(l, w, f, x, d), h, D0.push.open(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), f, x, d), D0.pushed.open(L.Link.side(l, w), f, x, d)))}}}

def unopen(+v: U32, +l: L.Link, +w: L.Who, +t: U32, +h: Pend(v, l)) -> Pend(v, L.Link.unopen(l, w, t)):
  +s = {L.Link.side(l, w) : L.Side}
  +o = {Tr.Tree.del(~U32, L.Side.open(s), t) : L.Dict(U32)}
  +u = {L.Side.with_open(s, o) : L.Side}
  set(v, l, w, u, h, fine.keeps(w, l, u, Wk.loud.fine(False{}, l, loud(v, l, h)), D0.open.core(s, o)), holds.keeps(w, l, u, v, Si.side(l, v, got(v, l, h)), D0.open.core(s, o)), D0.unopen.open(l, w, t, z => D0.Opens(v, z), opens(v, l, h), D0.opens.del(v, D0.open2(l), t, opens(v, l, h))))
