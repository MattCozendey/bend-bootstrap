# A mark in Side.near is an open offer of that side without an answer
# ===================================================================
#
# The clause near of inv.bend has the other direction. With this one a wake never hits an offer that is gone. It is an invariant of its own: each step keeps it, without the others.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./tables.bend as Tb
import ./keys.bend as Ks

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Calls() -> Data:
  L.Dict(L.Call)

def live(+v: L.Who, x: L.Call) -> Bool:
  match x:
    case L.Call{_, from, _, _, _, is_open, _, answer, _, _}:
      is_open && (L.Who.is_same(from, v) && L.Answer.is_none(answer))

def lives(+v: L.Who, +cs: Calls(), +c: U32) -> Bool:
  I.there(L.Call, Tr.Tree.get(~L.Call, cs, c), x => live(v, x))

def At(+v: L.Who, +cs: Calls(), +ms: L.Marks(), +k: U32) -> Data:
  So(Tt.so(L.Dict.has(~Unit, ms, k), lives(v, cs, k)))

def Table(+v: L.Who, +cs: Calls(), +ms: L.Marks()) -> Data:
  Ev.Every(k => At(v, cs, ms, k))

def near(l: L.Link, v: L.Who) -> L.Marks():
  L.Side.near(L.Link.side(l, v))

# LAW: what holds between the steps, for each side v. The tree of the marks has no number that is too long, so its first number is a mark
def Marks(+v: L.Who, +l: L.Link) -> Data:
  K.P2(Table(v, L.Link.calls(l), near(l, v)), Ks.Fit(Unit, near(l, v)))

def table(-v: L.Who, -l: L.Link, h: Marks(v, l)) -> Table(v, L.Link.calls(l), near(l, v)):
  match h:
    case Tuple{a, _}:
      a

def fit(-v: L.Who, -l: L.Link, h: Marks(v, l)) -> Ks.Fit(Unit, near(l, v)):
  match h:
    case Tuple{_, a}:
      a

# The tables
# ----------

type Tab is Data:
  Tab{v: L.Who, cs: Calls(), ms: L.Marks(), c: U32, y: L.Call}

def pick.so(b: Bool, +h: Bool, x: Bool, y: Bool, a: So(Tt.so(h, x)), g: {b == True{} : Bool} -> So(Tt.so(h, y))) -> So(Tt.so(h, Tt.pick(b, y, x))):
  match b:
    case True{}:
      g({==})
    case False{}:
      a

def lives.add(+v: L.Who, +cs: Calls(), +c: U32, +y: L.Call, +k: U32) -> {lives(v, Tr.Tree.add(~L.Call, cs, c, y), k) == Tt.pick(U32.is_eq(c, k), live(v, y), lives(v, cs, k)) : Bool}:
  %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, cs, c, y), k), Tb.pick(L.Call, U32.is_eq(c, k), Some{y}, Tr.Tree.get(~L.Call, cs, k)), Tb.dict.add(~L.Call, cs, c, y, k)) :
    {I.there(L.Call, _, x => live(v, x)) == Tt.pick(U32.is_eq(c, k), live(v, y), lives(v, cs, k)) : Bool}
  At.there.pick(U32.is_eq(c, k), y, Tr.Tree.get(~L.Call, cs, k), x => live(v, x))

def none.pick(b: Bool, -m: Maybe<&2, L.Call>, -p: L.Call -> Bool) -> {I.there(L.Call, Tb.pick(L.Call, b, None{}, m), p) == Tt.pick(b, False{}, I.there(L.Call, m, p)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def lives.del(+v: L.Who, +cs: Calls(), +c: U32, +k: U32) -> {lives(v, Tr.Tree.del(~L.Call, cs, c), k) == Tt.pick(U32.is_eq(c, k), False{}, lives(v, cs, k)) : Bool}:
  %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.del(~L.Call, cs, c), k), Tb.pick(L.Call, U32.is_eq(c, k), None{}, Tr.Tree.get(~L.Call, cs, k)), Tb.dict.del(~L.Call, cs, c, k)) :
    {I.there(L.Call, _, x => live(v, x)) == Tt.pick(U32.is_eq(c, k), False{}, lives(v, cs, k)) : Bool}
  none.pick(U32.is_eq(c, k), Tr.Tree.get(~L.Call, cs, k), x => live(v, x))

def so.then(a: Bool, b: Bool, -c: Bool, h: So(Tt.so(a, b)), g: So(Tt.so(b, c))) -> So(Tt.so(a, c)):
  match a b:
    case True{} True{}:
      g
    case True{} False{}:
      K.ff(So(Tt.so(True{}, c)), h)
    case False{} _:
      {==}

# a mark at c says that c lives
def moved(+v: L.Who, +cs: Calls(), +ms: L.Marks(), +c: U32, +k: U32, -z: Bool, h: At(v, cs, ms, k), g: So(Tt.so(lives(v, cs, c), z)), e: {U32.is_eq(c, k) == True{} : Bool}) -> So(Tt.so(L.Dict.has(~Unit, ms, k), z)):
  so.then(L.Dict.has(~Unit, ms, k), lives(v, cs, k), z, h, (%Q.eq.of(c, k, e) : So(Tt.so(lives(v, cs, _), z)); g))

def put.know(q: Tab) -> Data:
  match q:
    case Tab{+v, +cs, +ms, +c, +y}:
      K.P2(Table(v, cs, ms), So(Tt.so(L.Dict.has(~Unit, ms, c), live(v, y))))

def put.goal(q: Tab, +k: U32) -> Data:
  match q:
    case Tab{+v, +cs, +ms, +c, +y}:
      At(v, Tr.Tree.add(~L.Call, cs, c, y), ms, k)

def put.each(+q: Tab, +hs: put.know(q), +k: U32) -> put.goal(q, k):
  match q hs:
    case Tab{+v, +cs, +ms, +c, +y} Tuple{+h, +g}:
      %Equal.sym(Bool, lives(v, Tr.Tree.add(~L.Call, cs, c, y), k), Tt.pick(U32.is_eq(c, k), live(v, y), lives(v, cs, k)), lives.add(v, cs, c, y, k)) : So(Tt.so(L.Dict.has(~Unit, ms, k), _))
      pick.so(U32.is_eq(c, k), L.Dict.has(~Unit, ms, k), lives(v, cs, k), live(v, y), Ev.out(j => At(v, cs, ms, j), h, k), e => (%Q.eq.of(c, k, e) : So(Tt.so(L.Dict.has(~Unit, ms, _), live(v, y))); g))

# another call at c, that lives when there is a mark
def table.put(+v: L.Who, +cs: Calls(), +ms: L.Marks(), +c: U32, +y: L.Call, +h: Table(v, cs, ms), +g: So(Tt.so(L.Dict.has(~Unit, ms, c), live(v, y)))) -> Table(v, Tr.Tree.add(~L.Call, cs, c, y), ms):
  Ev.in(~Tab, ~put.know, ~put.goal, ~put.each, Tab{v, cs, ms, c, y}, Tuple{h, g})

def cut.know(q: Tab) -> Data:
  match q:
    case Tab{+v, +cs, +ms, _, _}:
      Table(v, cs, ms)

def cut.goal(q: Tab, +k: U32) -> Data:
  match q:
    case Tab{+v, +cs, +ms, +c, +y}:
      At(v, Tr.Tree.add(~L.Call, cs, c, y), Tr.Tree.del(~Unit, ms, c), k)

def cut.pick(b: Bool, -h: Bool, -x: Bool, -y: Bool, a: So(Tt.so(h, x))) -> So(Tt.so(Tt.pick(b, False{}, h), Tt.pick(b, y, x))):
  match b:
    case True{}:
      {==}
    case False{}:
      a

def cut.each(+q: Tab, +h: cut.know(q), +k: U32) -> cut.goal(q, k):
  match q:
    case Tab{+v, +cs, +ms, +c, +y}:
      %Equal.sym(Bool, lives(v, Tr.Tree.add(~L.Call, cs, c, y), k), Tt.pick(U32.is_eq(c, k), live(v, y), lives(v, cs, k)), lives.add(v, cs, c, y, k)) : So(Tt.so(L.Dict.has(~Unit, Tr.Tree.del(~Unit, ms, c), k), _))
      %Equal.sym(Bool, L.Dict.has(~Unit, Tr.Tree.del(~Unit, ms, c), k), Tt.pick(U32.is_eq(c, k), False{}, L.Dict.has(~Unit, ms, k)), At.has.del(~Unit, ms, c, k)) : So(Tt.so(_, Tt.pick(U32.is_eq(c, k), live(v, y), lives(v, cs, k))))
      cut.pick(U32.is_eq(c, k), L.Dict.has(~Unit, ms, k), lives(v, cs, k), live(v, y), Ev.out(j => At(v, cs, ms, j), h, k))

# any call at c, and the mark goes
def table.cut(+v: L.Who, +cs: Calls(), +ms: L.Marks(), +c: U32, +y: L.Call, +h: Table(v, cs, ms)) -> Table(v, Tr.Tree.add(~L.Call, cs, c, y), Tr.Tree.del(~Unit, ms, c)):
  Ev.in(~Tab, ~cut.know, ~cut.goal, ~cut.each, Tab{v, cs, ms, c, y}, h)

def del.know(q: Tab) -> Data:
  match q:
    case Tab{+v, +cs, +ms, +c, _}:
      K.P2(Table(v, cs, ms), So(Tt.so(lives(v, cs, c), False{})))

def del.goal(q: Tab, +k: U32) -> Data:
  match q:
    case Tab{+v, +cs, +ms, +c, _}:
      At(v, Tr.Tree.del(~L.Call, cs, c), ms, k)

def del.each(+q: Tab, +hs: del.know(q), +k: U32) -> del.goal(q, k):
  match q hs:
    case Tab{+v, +cs, +ms, +c, _} Tuple{+h, +g}:
      %Equal.sym(Bool, lives(v, Tr.Tree.del(~L.Call, cs, c), k), Tt.pick(U32.is_eq(c, k), False{}, lives(v, cs, k)), lives.del(v, cs, c, k)) : So(Tt.so(L.Dict.has(~Unit, ms, k), _))
      +a = {Ev.out(j => At(v, cs, ms, j), h, k) : At(v, cs, ms, k)}
      pick.so(U32.is_eq(c, k), L.Dict.has(~Unit, ms, k), lives(v, cs, k), False{}, a, e => moved(v, cs, ms, c, k, False{}, a, g, e))

# a call goes that does not live
def table.del(+v: L.Who, +cs: Calls(), +ms: L.Marks(), +c: U32, +h: Table(v, cs, ms), +g: So(Tt.so(lives(v, cs, c), False{}))) -> Table(v, Tr.Tree.del(~L.Call, cs, c), ms):
  Ev.in(~Tab, ~del.know, ~del.goal, ~del.each, Tab{v, cs, ms, c, L.Call.none()}, Tuple{h, g})

def mark.know(q: Tab) -> Data:
  match q:
    case Tab{+v, +cs, +ms, +c, _}:
      K.P2(Table(v, cs, ms), So(lives(v, cs, c)))

def mark.goal(q: Tab, +k: U32) -> Data:
  match q:
    case Tab{+v, +cs, +ms, +c, _}:
      At(v, cs, L.Marks.add(ms, c), k)

def has.add(+ms: L.Marks(), +c: U32, +k: U32) -> {L.Dict.has(~Unit, L.Marks.add(ms, c), k) == Tt.pick(U32.is_eq(c, k), True{}, L.Dict.has(~Unit, ms, k)) : Bool}:
  %Equal.sym(Maybe<&2, Unit>, Tr.Tree.get(~Unit, Tr.Tree.add(~Unit, ms, c, Unit{}), k), Tb.pick(Unit, U32.is_eq(c, k), Some{Unit{}}, Tr.Tree.get(~Unit, ms, k)), Tb.dict.add(~Unit, ms, c, Unit{}, k)) :
    {Maybe.is_some(&2, Unit, _) == Tt.pick(U32.is_eq(c, k), True{}, L.Dict.has(~Unit, ms, k)) : Bool}
  At.has.pick(Unit, U32.is_eq(c, k), Some{Unit{}}, Tr.Tree.get(~Unit, ms, k), True{}, {==})

def mark.pick(b: Bool, -h: Bool, -x: Bool, a: So(Tt.so(h, x)), g: {b == True{} : Bool} -> So(x)) -> So(Tt.so(Tt.pick(b, True{}, h), x)):
  match b:
    case True{}:
      g({==})
    case False{}:
      a

def mark.each(+q: Tab, +hs: mark.know(q), +k: U32) -> mark.goal(q, k):
  match q hs:
    case Tab{+v, +cs, +ms, +c, _} Tuple{+h, +g}:
      %Equal.sym(Bool, L.Dict.has(~Unit, L.Marks.add(ms, c), k), Tt.pick(U32.is_eq(c, k), True{}, L.Dict.has(~Unit, ms, k)), has.add(ms, c, k)) : So(Tt.so(_, lives(v, cs, k)))
      mark.pick(U32.is_eq(c, k), L.Dict.has(~Unit, ms, k), lives(v, cs, k), Ev.out(j => At(v, cs, ms, j), h, k), e => (%Q.eq.of(c, k, e) : So(lives(v, cs, _)); g))

# a call that lives gets its mark
def table.mark(+v: L.Who, +cs: Calls(), +ms: L.Marks(), +c: U32, +h: Table(v, cs, ms), +g: So(lives(v, cs, c))) -> Table(v, cs, L.Marks.add(ms, c)):
  Ev.in(~Tab, ~mark.know, ~mark.goal, ~mark.each, Tab{v, cs, ms, c, L.Call.none()}, Tuple{h, g})
