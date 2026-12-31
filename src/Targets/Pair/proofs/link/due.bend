# The answer that main waits for stays until main starts
# ======================================================
#
# Due: main waits, its call v is open and has an answer, and main looks for it there. What the other role hears, a clean, or a cell that goes does not change this.
# v is a part of no call, so nothing that ends with a call of the other role ends v.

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
import ./goes_due.bend as Gd

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# v is no part of y
def Calm(+v: U32, +y: L.Call) -> Data:
  K.P2(No(L.Dict.has(~Unit, L.Call.parts(y), v)), Ks.Fit(Unit, L.Call.parts(y)))

def Opt(+v: U32, m: Maybe<&2, L.Call>) -> Data:
  match m:
    case Some{+y}:
      Calm(v, y)
    case None{}:
      Unit

def Tab(+v: U32, +cs: Ma.Calls()) -> Data:
  Ev.Every(k => Opt(v, Tr.Tree.get(~L.Call, cs, k)))

def Due(+v: U32, +l: L.Link) -> Data:
  K.P2(Wk.Loud(True{}, l), K.P2(Gd.Got(l, v), Tab(v, L.Link.calls(l))))

def loud(-v: U32, -l: L.Link, h: Due(v, l)) -> Wk.Loud(True{}, l):
  match h:
    case Tuple{a, _}:
      a

def got(-v: U32, -l: L.Link, h: Due(v, l)) -> Gd.Got(l, v):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def tab(-v: U32, -l: L.Link, h: Due(v, l)) -> Tab(v, L.Link.calls(l)):
  match h:
    case Tuple{_, Tuple{_, a}}:
      a

# LAW: main goes on
def runs(+v: U32, +l: L.Link, h: Due(v, l)) -> So(L.Side.runs(G.one(G.Launch.link(L.Link.launch(l, L.Who.one{}))))):
  match h:
    case Tuple{a, Tuple{b, _}}:
      Gd.runs.on(l, v, a, b)

# The tables
# ----------

type Q3 is Data:
  Q3{v: U32, cs: Ma.Calls(), d: U32, y: L.Call}

def put.know(q: Q3) -> Data:
  match q:
    case Q3{+v, +cs, _, +y}:
      K.P2(Tab(v, cs), Calm(v, y))

def put.goal(q: Q3, +k: U32) -> Data:
  match q:
    case Q3{+v, +cs, +d, +y}:
      Opt(v, Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, cs, d, y), k))

def put.pick(b: Bool, -v: U32, -y: L.Call, -m: Maybe<&2, L.Call>, a: Calm(v, y), h: Opt(v, m)) -> Opt(v, Tb.pick(L.Call, b, Some{y}, m)):
  match b:
    case True{}:
      a
    case False{}:
      h

def put.each(+q: Q3, +hs: put.know(q), +k: U32) -> put.goal(q, k):
  match q hs:
    case Q3{+v, +cs, +d, +y} Tuple{+h, +a}:
      %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, cs, d, y), k), Tb.pick(L.Call, U32.is_eq(d, k), Some{y}, Tr.Tree.get(~L.Call, cs, k)), Tb.dict.add(~L.Call, cs, d, y, k)) : Opt(v, _)
      put.pick(U32.is_eq(d, k), v, y, Tr.Tree.get(~L.Call, cs, k), a, Ev.out(j => Opt(v, Tr.Tree.get(~L.Call, cs, j)), h, k))

def tab.put(+v: U32, +cs: Ma.Calls(), +d: U32, +y: L.Call, h: Tab(v, cs), a: Calm(v, y)) -> Tab(v, Tr.Tree.add(~L.Call, cs, d, y)):
  Ev.in(~Q3, ~put.know, ~put.goal, ~put.each, Q3{v, cs, d, y}, Tuple{h, a})

def del.know(q: Q3) -> Data:
  match q:
    case Q3{+v, +cs, _, _}:
      Tab(v, cs)

def del.goal(q: Q3, +k: U32) -> Data:
  match q:
    case Q3{+v, +cs, +d, _}:
      Opt(v, Tr.Tree.get(~L.Call, Tr.Tree.del(~L.Call, cs, d), k))

def del.pick(b: Bool, -v: U32, -m: Maybe<&2, L.Call>, h: Opt(v, m)) -> Opt(v, Tb.pick(L.Call, b, None{}, m)):
  match b:
    case True{}:
      Unit{}
    case False{}:
      h

def del.each(+q: Q3, +h: del.know(q), +k: U32) -> del.goal(q, k):
  match q:
    case Q3{+v, +cs, +d, _}:
      %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.del(~L.Call, cs, d), k), Tb.pick(L.Call, U32.is_eq(d, k), None{}, Tr.Tree.get(~L.Call, cs, k)), Tb.dict.del(~L.Call, cs, d, k)) : Opt(v, _)
      del.pick(U32.is_eq(d, k), v, Tr.Tree.get(~L.Call, cs, k), Ev.out(j => Opt(v, Tr.Tree.get(~L.Call, cs, j)), h, k))

def tab.del(+v: U32, +cs: Ma.Calls(), +d: U32, h: Tab(v, cs)) -> Tab(v, Tr.Tree.del(~L.Call, cs, d)):
  Ev.in(~Q3, ~del.know, ~del.goal, ~del.each, Q3{v, cs, d, L.Call.none()}, h)

def there(-v: U32, m: Maybe<&2, L.Call>, h: Opt(v, m)) -> Calm(v, Maybe.default(&2, L.Call, m, L.Call.none())):
  match m:
    case Some{_}:
      h
    case None{}:
      Tuple{{==}, Unit{}}

# each call has its parts without v
def calm(+v: U32, +l: L.Link, +d: U32, h: Due(v, l)) -> Calm(v, L.Link.call(l, d)):
  there(v, I.call(l, d), Ev.out(k => Opt(v, Tr.Tree.get(~L.Call, L.Link.calls(l), k)), tab(v, l, h), d))

# Steps
# -----

# another side, with the calls as they are
def set(+v: U32, +l: L.Link, +w: L.Who, +s: L.Side, +h: Due(v, l), a: Wk.Keeps(w, True{}, l, s), b: Gd.Keeps(w, l, s, v)) -> Due(v, L.Link.set(l, w, s)):
  Tuple{Wk.set(True{}, l, w, s, loud(v, l, h), a), Tuple{Gd.set(l, w, s, v, got(v, l, h), b),
    (%Equal.sym(Ma.Calls(), L.Link.calls(L.Link.set(l, w, s)), L.Link.calls(l), At.set.calls(l, w, s)) : Tab(v, _); tab(v, l, h))}}

def put(+v: U32, +l: L.Link, +d: U32, +y: L.Call, +h: Due(v, l), a: Calm(v, y), n: No(L.Runs.is_new(L.Call.runs(y), L.Who.one{})), g: So(Gd.got(L.Link.call(l, d))) -> So(Gd.got(y))) -> Due(v, L.Link.put(l, d, y)):
  Tuple{Wk.put(True{}, l, d, y, loud(v, l, h), n), Tuple{Gd.put(l, d, y, v, g, got(v, l, h)),
    (%Equal.sym(Ma.Calls(), L.Link.calls(L.Link.put(l, d, y)), Tr.Tree.add(~L.Call, L.Link.calls(l), d, y), At.put.calls(l, d, y)) : Tab(v, _); tab.put(v, L.Link.calls(l), d, y, tab(v, l, h), a))}}

# what looks the same for main
def Alike(-l: L.Link, -m: L.Link) -> Data:
  K.P2({L.Link.main(m) == L.Link.main(l) : Bool}, {G.one(m) == G.one(l) : L.Side})

def of.del(+l: L.Link, +m: L.Link, +d: U32, +k: U32, -p: L.Call -> Bool, e: {L.Link.calls(m) == Tr.Tree.del(~L.Call, L.Link.calls(l), d) : Ma.Calls()}) -> {I.of(m, k, p) == Tt.pick(U32.is_eq(d, k), False{}, I.of(l, k, p)) : Bool}:
  %Equal.sym(Ma.Calls(), L.Link.calls(m), Tr.Tree.del(~L.Call, L.Link.calls(l), d), e) : {I.there(L.Call, Tr.Tree.get(~L.Call, _, k), p) == Tt.pick(U32.is_eq(d, k), False{}, I.of(l, k, p)) : Bool}
  %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.del(~L.Call, L.Link.calls(l), d), k), Tb.pick(L.Call, U32.is_eq(d, k), None{}, I.call(l, k)), Tb.dict.del(~L.Call, L.Link.calls(l), d, k)) : {I.there(L.Call, _, p) == Tt.pick(U32.is_eq(d, k), False{}, I.of(l, k, p)) : Bool}
  Ma.none.pick(U32.is_eq(d, k), I.call(l, k), p)

type Q4 is Data:
  Q4{l: L.Link, m: L.Link, d: U32}

def new.know(q: Q4) -> Data:
  match q:
    case Q4{+l, +m, +d}:
      K.P2({L.Link.calls(m) == Tr.Tree.del(~L.Call, L.Link.calls(l), d) : Ma.Calls()}, S.NoNew(l, L.Who.one{}))

def new.goal(q: Q4, +k: U32) -> Data:
  match q:
    case Q4{_, +m, _}:
      So(Bool.not(I.c.new(m, k, L.Who.one{})))

def new.pick(b: Bool, -x: Bool, h: So(Bool.not(x))) -> So(Bool.not(Tt.pick(b, False{}, x))):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def new.each(+q: Q4, +hs: new.know(q), +k: U32) -> new.goal(q, k):
  match q hs:
    case Q4{+l, +m, +d} Tuple{e, +h}:
      %Equal.sym(Bool, I.c.new(m, k, L.Who.one{}), Tt.pick(U32.is_eq(d, k), False{}, I.c.new(l, k, L.Who.one{})), of.del(l, m, d, k, x => L.Runs.is_new(L.Call.runs(x), L.Who.one{}), e)) : So(Bool.not(_))
      new.pick(U32.is_eq(d, k), I.c.new(l, k, L.Who.one{}), Ev.out(j => So(Bool.not(I.c.new(l, j, L.Who.one{}))), h, k))

def new.del(+l: L.Link, +m: L.Link, +d: U32, +e: {L.Link.calls(m) == Tr.Tree.del(~L.Call, L.Link.calls(l), d) : Ma.Calls()}, +h: S.NoNew(l, L.Who.one{})) -> S.NoNew(m, L.Who.one{}):
  Ev.in(~Q4, ~new.know, ~new.goal, ~new.each, Q4{l, m, d}, Tuple{e, h})

def got.pick(b: Bool, +l: L.Link, +d: U32, +v: U32, e: {U32.is_eq(d, v) == b : Bool}, n: No(Gd.got(L.Link.call(l, d))), h: So(I.of(l, v, Gd.got))) -> So(Tt.pick(b, False{}, I.of(l, v, Gd.got))):
  match b:
    case True{}:
      K.ft(So(False{}), Equal.trans(Bool, True{}, Gd.got(L.Link.call(l, d)), False{}, Equal.sym(Bool, Gd.got(L.Link.call(l, d)), True{}, (%Equal.sym(U32, d, v, Q.eq.of(d, v, e)) : So(Gd.got(L.Link.call(l, _))); Gd.there(I.call(l, v), h))), n))
    case False{}:
      h

def loud.same(+l: L.Link, +m: L.Link, a: Wk.Loud(True{}, l), s: Alike(l, m), f: S.NoNew(l, L.Who.one{}) -> S.NoNew(m, L.Who.one{})) -> Wk.Loud(True{}, m):
  match a s:
    case Tuple{a1, Tuple{a2, a3}} Tuple{e1, e2}:
      Tuple{Equal.trans(Bool, L.Link.main(m), L.Link.main(l), True{}, e1, a1), Tuple{(%Equal.sym(L.Side, G.one(m), G.one(l), e2) : Wk.Fine(True{}, _); a2), f(a3)}}

def got.same(+l: L.Link, +m: L.Link, +v: U32, a: Gd.Got(l, v), s: Alike(l, m), f: So(I.of(l, v, Gd.got)) -> So(I.of(m, v, Gd.got))) -> Gd.Got(m, v):
  match a s:
    case Tuple{a1, a2} Tuple{_, e}:
      Tuple{f(a1), (%Equal.sym(L.Side, G.one(m), G.one(l), e) : So(Gd.holds(_, v)); a2)}

# a call that goes, and is not v
def del(+v: U32, +l: L.Link, +m: L.Link, +d: U32, +h: Due(v, l), +s: Alike(l, m), +e: {L.Link.calls(m) == Tr.Tree.del(~L.Call, L.Link.calls(l), d) : Ma.Calls()}, n: No(Gd.got(L.Link.call(l, d)))) -> Due(v, m):
  Tuple{loud.same(l, m, loud(v, l, h), s, k => new.del(l, m, d, e, k)), Tuple{
    got.same(l, m, v, got(v, l, h), s, k => (%Equal.sym(Bool, I.of(m, v, Gd.got), Tt.pick(U32.is_eq(d, v), False{}, I.of(l, v, Gd.got)), of.del(l, m, d, v, Gd.got, e)) : So(_); got.pick(U32.is_eq(d, v), l, d, v, {==}, n, k))),
    (%Equal.sym(Ma.Calls(), L.Link.calls(m), Tr.Tree.del(~L.Call, L.Link.calls(l), d), e) : Tab(v, _); tab.del(v, L.Link.calls(l), d, tab(v, l, h)))}}

# the same for main, and the same calls
def Same(-l: L.Link, -m: L.Link) -> Data:
  K.P2({L.Link.calls(m) == L.Link.calls(l) : Ma.Calls()}, Alike(l, m))

def same(+v: U32, +l: L.Link, +m: L.Link, +h: Due(v, l), s: Same(l, m)) -> Due(v, m):
  match s:
    case Tuple{+e, +s}:
      Tuple{loud.same(l, m, loud(v, l, h), s, k => Wk.same.new(l, m, e, k)), Tuple{
        got.same(l, m, v, got(v, l, h), s, k => (%At.of.eq(l, m, v, Gd.got, e) : So(_); k)),
        (%Equal.sym(Ma.Calls(), L.Link.calls(m), L.Link.calls(l), e) : Tab(v, _); tab(v, l, h))}}

# Sides
# -----

# the same for main in its own side
def core(s: L.Side) -> L.Side:
  match s:
    case L.Side{_, _, _, _, _, wait, awaits, _, _, user, first, news, runs, is_dead}:
      L.Side{L.View{Tr.Tree.none{}, Tr.Tree.none{}, L.Supply.new()}, Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}, 0n, wait, awaits, Tr.Tree.none{}, Nil{}, user, first, news, runs, is_dead}

def core.idle(s: L.Side) -> {L.Side.is_idle(core(s)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}

def core.hears(s: L.Side) -> {L.Side.hears(core(s)) == L.Side.hears(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, L.Wait.none{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.user{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.any{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, _, _, _, _}:
      {==}

def core.first(s: L.Side, h: M.Each(L.Side.first(core(s)), core(s))) -> M.Each(L.Side.first(s), s):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def first.core(s: L.Side, h: M.Each(L.Side.first(s), s)) -> M.Each(L.Side.first(core(s)), core(s)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def core.fine(+s: L.Side, h: Wk.Fine(True{}, core(s))) -> Wk.Fine(True{}, s):
  match h:
    case Tuple{a, Tuple{b, c}}:
      Tuple{(%core.idle(s) : So(_); a), Tuple{(%core.hears(s) : So(Tt.so(True{}, _)); b), core.first(s, c)}}

def fine.core(+s: L.Side, h: Wk.Fine(True{}, s)) -> Wk.Fine(True{}, core(s)):
  match h:
    case Tuple{a, Tuple{b, c}}:
      Tuple{(%Equal.sym(Bool, L.Side.is_idle(core(s)), L.Side.is_idle(s), core.idle(s)) : So(_); a), Tuple{(%Equal.sym(Bool, L.Side.hears(core(s)), L.Side.hears(s), core.hears(s)) : So(Tt.so(True{}, _)); b), first.core(s, c)}}

def core.holds(s: L.Side, -v: U32) -> {Gd.holds(core(s), v) == Gd.holds(s, v) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def fine.keeps(w: L.Who, +l: L.Link, +s: L.Side, h: Wk.Fine(True{}, G.one(l)), e: {core(s) == core(L.Link.side(l, w)) : L.Side}) -> Wk.Keeps(w, True{}, l, s):
  match w:
    case L.Who.one{}:
      core.fine(s, (%Equal.sym(L.Side, core(s), core(G.one(l)), e) : Wk.Fine(True{}, _); fine.core(G.one(l), h)))
    case L.Who.two{}:
      Unit{}
    case L.Who.out{}:
      Unit{}

def holds.keeps(w: L.Who, +l: L.Link, +s: L.Side, -v: U32, h: So(Gd.holds(G.one(l), v)), e: {core(s) == core(L.Link.side(l, w)) : L.Side}) -> Gd.Keeps(w, l, s, v):
  match w:
    case L.Who.one{}:
      %core.holds(s, v) : So(_)
      %Equal.sym(L.Side, core(s), core(G.one(l)), e) : So(Gd.holds(_, v))
      %Equal.sym(Bool, Gd.holds(core(G.one(l)), v), Gd.holds(G.one(l), v), core.holds(G.one(l), v)) : So(_)
      h
    case L.Who.two{}:
      Unit{}
    case L.Who.out{}:
      Unit{}

def side(+v: U32, +l: L.Link, +w: L.Who, +s: L.Side, +h: Due(v, l), +e: {core(s) == core(L.Link.side(l, w)) : L.Side}) -> Due(v, L.Link.set(l, w, s)):
  set(v, l, w, s, h, fine.keeps(w, l, s, Wk.loud.fine(True{}, l, loud(v, l, h)), e), holds.keeps(w, l, s, v, Gd.side(l, v, got(v, l, h)), e))

# the side of the other role
def two(+v: U32, +l: L.Link, +s: L.Side, h: Due(v, l)) -> Due(v, L.Link.set(l, L.Who.two{}, s)):
  set(v, l, L.Who.two{}, s, h, Unit{}, Unit{})

def open.core(s: L.Side, -x: L.Dict(U32)) -> {core(L.Side.with_open(s, x)) == core(s) : L.Side}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def view.core(s: L.Side, -x: L.View) -> {core(L.Side.with_view(s, x)) == core(s) : L.Side}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def drops.core(s: L.Side, -x: L.Us()) -> {core(L.Side.with_drops(s, x)) == core(s) : L.Side}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def far(+v: U32, +l: L.Link, +w: L.Who, +d: U32, +h: Due(v, l)) -> Due(v, L.Link.far(l, w, d)):
  Tuple{Wk.far(True{}, l, w, d, loud(v, l, h)), Tuple{Gd.far(l, w, d, v, got(v, l, h)), (%Equal.sym(Ma.Calls(), L.Link.calls(L.Link.far(l, w, d)), L.Link.calls(l), At.set.calls(l, w, L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), d)))) : Tab(v, _); tab(v, l, h))}}

def del_work(+v: U32, +l: L.Link, +w: L.Who, +d: U32, +h: Due(v, l)) -> Due(v, L.Link.del_work(l, w, d)):
  Tuple{Wk.del_work(True{}, l, w, d, loud(v, l, h)), Tuple{Gd.del_work(l, w, d, v, got(v, l, h)), (%Equal.sym(Ma.Calls(), L.Link.calls(L.Link.del_work(l, w, d)), L.Link.calls(l), At.set.calls(l, w, L.Side.del_work(L.Link.side(l, w), d))) : Tab(v, _); tab(v, l, h))}}

def push(+v: U32, +l: L.Link, +w: L.Who, +f: Bool, +x: L.What, +d: U32, +h: Due(v, l), a: So(Tt.so(f, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(l, w)), d)))) -> Due(v, L.Link.push(l, w, f, x, d)):
  Tuple{Wk.push(True{}, l, w, f, x, d, loud(v, l, h), a), Tuple{Gd.push(l, w, f, x, d, v, got(v, l, h)), (%Equal.sym(Ma.Calls(), L.Link.calls(L.Link.push(l, w, f, x, d)), L.Link.calls(l), At.push.calls(l, w, f, x, d)) : Tab(v, _); tab(v, l, h))}}

def unopen(+v: U32, +l: L.Link, +w: L.Who, +t: U32, +h: Due(v, l)) -> Due(v, L.Link.unopen(l, w, t)):
  +s = {L.Link.side(l, w) : L.Side}
  +o = {Tr.Tree.del(~U32, L.Side.open(s), t) : L.Dict(U32)}
  side(v, l, w, L.Side.with_open(s, o), h, open.core(s, o))
